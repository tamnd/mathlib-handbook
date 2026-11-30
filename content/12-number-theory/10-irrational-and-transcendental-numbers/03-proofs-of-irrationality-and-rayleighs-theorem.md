---
title: Proofs of irrationality, Niven's theorem and Rayleigh's theorem
kind: theory
modules:
  - Mathlib.NumberTheory.Real.Irrational
  - Mathlib.NumberTheory.Niven
  - Mathlib.NumberTheory.Rayleigh
explains:
  E3: [irrational_sqrt_two, niven, compl_beattySeq, Irrational.beattySeq_symmDiff_beattySeq_pos]
  E2: [beattySeq, beattySeq', beattySeq_symmDiff_beattySeq'_pos]
  E1: auto
lower:
  beattySeq: "the auxiliary definition of the statements compl_beattySeq and Irrational.beattySeq_symmDiff_beattySeq_pos, the floor of k times r"
  "beattySeq'": "the variant of beattySeq with the ceiling minus one, needed only for rational multiples in compl_beattySeq"
  "beattySeq_symmDiff_beattySeq'_pos": "the form of compl_beattySeq for positive indices, the first step of the proof of Irrational.beattySeq_symmDiff_beattySeq_pos"
families: []
requires: [V02.C04, V15.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Proofs of irrationality, Niven's theorem and Rayleigh's theorem

### Overview

Section 1 of this chapter described the library on irrational numbers and gave short proofs. This section gives complete proofs of four of its results, with all the steps on paper.

The first result is the irrationality of $\sqrt2$, the model for all the others. The second is Niven's theorem: if $r$ is rational and $\cos(\pi r)$ is rational, then $\cos(\pi r)$ is one of $0$, $\pm\frac12$ and $\pm1$. Section 1 deduced it from the fact that $2\cos(\pi r)$ is an algebraic integer. Here this fact comes from an explicit monic polynomial, the normalized Chebyshev polynomial $C_n$ with $C_n(2\cos\theta) = 2\cos(n\theta)$, and the rational root theorem.

The third and fourth results are about Beatty sequences. For $r > 1$ and $s$ with $\frac1r + \frac1s = 1$, the integers $\lfloor kr \rfloor$ and $\lceil ks \rceil - 1$, for $k \in \mathbb{Z}$, fill $\mathbb{Z}$ with no overlap. This general form needs no irrationality. When $r$ is irrational, it gives Rayleigh's theorem: the positive terms of $\lfloor kr \rfloor$ and $\lfloor ks \rfloor$ partition the positive integers. The proof here is the one of the module `Mathlib.NumberTheory.Rayleigh`: each integer $j$ corresponds to two intervals of lengths $\frac1r$ and $\frac1s$, and exactly one of them contains an integer.

### Definitions

The predicate `Irrational x` says that $x \in \mathbb{R}$ is not of the form $a/b$ with $a, b \in \mathbb{Z}$, $b \ne 0$. Volume 2, Chapter 4 defined it.

**Definition (Beatty sequences).** For $r \in \mathbb{R}$ and $k \in \mathbb{Z}$, the Beatty sequence of $r$ is $B_r(k) = \lfloor kr \rfloor$, and the second Beatty sequence is $B'_r(k) = \lceil kr \rceil - 1$.

The motivation is a counting question. If $r > 1$, the terms $B_r(k)$ for $k \ge 1$ are the integer parts of the multiples of $r$, and they form an increasing sequence with gaps of size $\lfloor r \rfloor$ or $\lfloor r \rfloor + 1$. The question is which integers are missed. The second sequence is needed because of the multiples $kr$ that are integers: if $kr = j \in \mathbb{Z}$, then $B_r(k) = j$ and $B'_r(k) = j - 1$. For every other $k$ the two sequences agree.

First properties:

1. $B_r(k) = j$ if and only if $j \le kr < j + 1$, and $B'_r(k) = j$ if and only if $j < kr \le j + 1$.
2. For $r > 0$, both sequences are increasing in $k$, and strictly increasing if $r \ge 1$.
3. If $r$ is irrational, then $kr \notin \mathbb{Z}$ for $k \ne 0$, so $B_r(k) = B'_r(k)$ for $k \ne 0$.

::: mathlib
`beattySeq` · `Mathlib.NumberTheory.Rayleigh`

`beattySeq r k = ⌊k * r⌋` and `beattySeq' r k = ⌈k * r⌉ - 1`, both maps `ℤ → ℤ`. Property 3 for the positive terms is `Irrational.beattySeq'_pos_eq`.

<?decl beattySeq?>
:::

**Example.** For $r = 2$, $B_2(k) = 2k$ and $B'_2(k) = 2k - 1$. The two sequences have no common term here, since every multiple $2k$ is an integer.

**Example.** For $r = \sqrt3$, the first terms of $B_r(k)$ for $k = 1, \dots, 8$ are $1, 3, 5, 6, 8, 10, 12, 13$, and they agree with $B'_r(k)$, since $\sqrt3$ is irrational.

The pair $(r, s)$ with $r > 1$ and $\frac1r + \frac1s = 1$ is called conjugate. Then $s = r/(r - 1) > 1$, and the relation is symmetric. In Lean it is `r.HolderConjugate s`, the same condition as for the exponents of Hölder's inequality.

### Theorems and proofs

#### The irrationality of $\sqrt2$

**Theorem.** $\sqrt2$ is irrational.

*Proof.* Suppose that $\sqrt2 = a/b$ with $a, b \in \mathbb{Z}$, $b \ge 1$, and $b$ as small as possible. Then $a^2 = 2b^2$, so $a^2$ is even and $a$ is even, since the square of an odd number is odd. Write $a = 2c$. Then $4c^2 = 2b^2$, so $b^2 = 2c^2$ and $b$ is even. Write $b = 2d$. Then $\sqrt2 = c/d$ with $1 \le d < b$, which contradicts the choice of $b$. $\square$

::: mathlib
`irrational_sqrt_two` · `Mathlib.NumberTheory.Real.Irrational`

The Lean proof is one line: it applies `Nat.Prime.irrational_sqrt` to the prime $2$. That lemma in turn uses `irrational_sqrt_natCast_iff`, which reduces the question to `IsSquare 2` in `ℚ`, and the same parity argument on the numerator and the denominator in reduced form.

<?decl irrational_sqrt_two?>
:::

**Example.** The same proof with $3$ in place of $2$ uses that $3 \mid a^2$ implies $3 \mid a$, since $3$ is prime. It fails for $4$ at this step, and correctly so: $4 \mid a^2$ does not imply $4 \mid a$ (take $a = 2$), and $\sqrt4 = 2$ is rational.

#### Niven's theorem

**Lemma (normalized Chebyshev polynomials).** Define $C_0 = 2$, $C_1 = X$ and $C_{n+1} = XC_n - C_{n-1}$ in $\mathbb{Z}[X]$. For $n \ge 1$, $C_n$ is monic of degree $n$, and for all $\theta \in \mathbb{R}$ and $n \ge 0$,
$$C_n(2\cos\theta) = 2\cos(n\theta).$$

*Proof.* Monic of degree $n$: true for $n = 1$, and for $n = 2$ since $C_2 = X^2 - 2$. If $C_n$ is monic of degree $n$ and $C_{n-1}$ has degree $n - 1$ or is the constant $2$, then $XC_n - C_{n-1}$ is monic of degree $n + 1$. The identity: it holds for $n = 0$ and $n = 1$. The addition formula gives $\cos((n + 1)\theta) + \cos((n - 1)\theta) = 2\cos\theta\cos(n\theta)$. So if the identity holds for $n - 1$ and $n$, then
$$C_{n+1}(2\cos\theta) = 2\cos\theta \cdot 2\cos(n\theta) - 2\cos((n - 1)\theta) = 2\cos((n + 1)\theta). \qquad \square$$

**Lemma (rational roots of monic polynomials).** Let $f \in \mathbb{Z}[X]$ be monic. If $x \in \mathbb{Q}$ and $f(x) = 0$, then $x \in \mathbb{Z}$.

*Proof.* Write $x = a/b$ with $b \ge 1$ and $\gcd(a, b) = 1$, and $f = X^n + c_{n-1}X^{n-1} + \cdots + c_0$. Multiply $f(x) = 0$ by $b^n$:
$$a^n = -b(c_{n-1}a^{n-1} + c_{n-2}a^{n-2}b + \cdots + c_0b^{n-1}).$$
So $b \mid a^n$. A prime factor of $b$ would divide $a$, against $\gcd(a, b) = 1$. So $b = 1$. $\square$

**Theorem (Niven).** Let $\theta = \pi r$ with $r \in \mathbb{Q}$. If $\cos\theta \in \mathbb{Q}$, then $\cos\theta \in \{-1, -\frac12, 0, \frac12, 1\}$.

*Proof.* Write $r = a/n$ with $a \in \mathbb{Z}$ and $n \ge 1$. Then $n\theta = a\pi$, so $2\cos(n\theta) = 2(-1)^a$. Let $x = 2\cos\theta$. By the first lemma, $x$ is a root of $f = C_n - 2(-1)^a$. Since $n \ge 1$, $f$ is monic with integer coefficients. By hypothesis $x$ is rational, so $x$ is an integer by the second lemma. Also $|x| \le 2$. So $x \in \{-2, -1, 0, 1, 2\}$ and $\cos\theta = x/2$ is in the given set. $\square$

::: mathlib
`niven` · `Mathlib.NumberTheory.Niven`

The hypotheses are `∃ r : ℚ, θ = r * π` and `∃ q : ℚ, cos θ = q`, and the conclusion is `cos θ ∈ {-1, -1 / 2, 0, 1 / 2, 1}`. The Lean proof takes the algebraic integer $2\cos\theta$ from `Real.isIntegral_two_mul_cos_rat_mul_pi`, which comes from $e^{i\pi r}$ being a root of unity, in place of the Chebyshev polynomial. The identity of the first lemma is `Polynomial.Chebyshev.C_two_mul_real_cos`, for the polynomial `Polynomial.Chebyshev.C`. The second lemma is `isInteger_of_is_root_of_monic`.

<?decl niven?>
:::

**Example.** For $n = 5$, $C_2 = X^2 - 2$, $C_3 = X^3 - 3X$, $C_4 = X^4 - 4X^2 + 2$ and $C_5 = X^5 - 5X^3 + 5X$. For $\theta = \pi/5$, $2\cos(5\theta) = -2$, so $x = 2\cos\frac\pi5$ is a root of
$$C_5 + 2 = X^5 - 5X^3 + 5X + 2 = (X + 2)(X^2 - X - 1)^2.$$
Since $x > 0$, $x$ is a root of $X^2 - X - 1$, so $x = \varphi$ and $\cos\frac\pi5 = \frac\varphi2$. It is irrational, as Niven's theorem predicts, since $\frac\varphi2$ is not in the list.

**Example.** For $\theta = \pi/3$, $x = 1$ is a root of $C_3 + 2 = X^3 - 3X + 2 = (X - 1)^2(X + 2)$, and $\cos\frac\pi3 = \frac12$ is in the list.

#### Beatty sequences

**Lemma (hit or miss).** Let $\alpha < \beta$ be real numbers with $\beta - \alpha < 1$. Then $[\alpha, \beta)$ contains an integer, or there is an integer $k$ with $k < \alpha$ and $\beta \le k + 1$. In the same way, $(\alpha, \beta]$ contains an integer, or there is an integer $k$ with $k \le \alpha$ and $\beta < k + 1$.

*Proof.* Let $k = \lceil \beta \rceil - 1$, the largest integer less than $\beta$. If $k \ge \alpha$, then $k \in [\alpha, \beta)$. Otherwise $k < \alpha$, and $\beta \le k + 1$ by the choice of $k$. For the second statement take $k = \lfloor \alpha \rfloor$ and argue in the same way with $k + 1$: either $k + 1 \le \beta$, and then $k + 1 \in (\alpha, \beta]$, or $\beta < k + 1$. $\square$

**Theorem (complement of a Beatty sequence).** Let $r > 1$ and $\frac1r + \frac1s = 1$. Then each integer $j$ is of the form $\lfloor kr \rfloor$ or of the form $\lceil ms \rceil - 1$, with $k, m \in \mathbb{Z}$, and not both. In other words, the complement of $\{B_r(k) : k \in \mathbb{Z}\}$ is $\{B'_s(m) : m \in \mathbb{Z}\}$.

*Proof.* By property 1 of the definition, and since $r, s > 0$:
$$j = \lfloor kr \rfloor \iff \frac jr \le k < \frac{j+1}r, \qquad j = \lceil ms \rceil - 1 \iff \frac js < m \le \frac{j+1}s.$$
Note that $\frac jr + \frac js = j$ and $\frac{j+1}r + \frac{j+1}s = j + 1$.

Not both: if $k$ and $m$ satisfy both conditions, add the left inequalities and the right inequalities. This gives $j < k + m < j + 1$, which is false for the integer $k + m$.

At least one: suppose that neither interval contains an integer. Both have length less than $1$, since $r, s > 1$. By the lemma there are integers $k$ and $m$ with
$$k < \frac jr, \quad \frac{j+1}r \le k + 1, \qquad m \le \frac js, \quad \frac{j+1}s < m + 1.$$
Add the first and the third: $k + m < j$. Add the second and the fourth: $j + 1 < k + m + 2$, so $k + m > j - 1$. So $j - 1 < k + m < j$, which is false. $\square$

::: mathlib
`compl_beattySeq` · `Mathlib.NumberTheory.Rayleigh`

The statement is `{beattySeq r k | k}ᶜ = {beattySeq' s k | k}` under `r.HolderConjugate s`. The two parts of the proof are the private lemmas `Beatty.no_collision` and `Beatty.no_anticollision`, and the lemma on intervals is `Beatty.hit_or_miss`. The symmetric form `compl_beattySeq'` exchanges the roles of the two sequences.

<?decl compl_beattySeq?>
:::

**Example.** For $r = \frac32$ and $s = 3$: $\lfloor 3k/2 \rfloor$ is $3i$ for $k = 2i$ and $3i + 1$ for $k = 2i + 1$, so $B_r$ is the set of integers $\equiv 0, 1 \pmod 3$. The second sequence is $B'_3(m) = 3m - 1$, the integers $\equiv 2 \pmod 3$. The theorem holds, with $r$ rational.

**Corollary.** Let $r > 1$ and $\frac1r + \frac1s = 1$. Then each integer $j \ge 1$ is in exactly one of the sets $\{\lfloor kr \rfloor : k \ge 1\}$ and $\{\lceil ms \rceil - 1 : m \ge 1\}$. Here $r$ can be rational.

*Proof.* For $k \le 0$ the term $\lfloor kr \rfloor$ is at most $0$, and for $m \le 0$ the term $\lceil ms \rceil - 1$ is at most $-1$. So a positive integer is a term with a positive index exactly when it is a term at all. The theorem on the complement now gives the claim. $\square$

**Theorem (Rayleigh).** Let $r > 1$ be irrational and $\frac1r + \frac1s = 1$. Then each positive integer is in exactly one of the sets $\{\lfloor kr \rfloor : k \ge 1\}$ and $\{\lfloor ks \rfloor : k \ge 1\}$.

*Proof.* First the positive form of the previous theorem: each $j \ge 1$ is in exactly one of $P = \{B_r(k) : k \ge 1\}$ and $P' = \{B'_s(m) : m \ge 1\}$. For $k \le 0$, $B_r(k) = \lfloor kr \rfloor \le 0$, and for $m \le 0$, $B'_s(m) = \lceil ms \rceil - 1 \le -1$. For $k \ge 1$, $B_r(k) \ge \lfloor r \rfloor \ge 1$, and for $m \ge 1$, $B'_s(m) \ge \lceil s \rceil - 1 \ge 1$, since $s > 1$. So a positive integer is a term of $B_r$ exactly when it is in $P$, and a term of $B'_s$ exactly when it is in $P'$. The previous theorem gives the positive form.

Now $s = r/(r - 1)$ is irrational, since $\frac1s = 1 - \frac1r$ and $\frac1r$ is irrational. By property 3, $B'_s(m) = B_s(m)$ for $m \ge 1$. So $P' = \{\lfloor ms \rfloor : m \ge 1\}$. $\square$

::: mathlib
`Irrational.beattySeq_symmDiff_beattySeq_pos` · `Mathlib.NumberTheory.Rayleigh`

The statement is `{beattySeq r k | k > 0} ∆ {beattySeq s k | k > 0} = {n | 0 < n}`, a symmetric difference: the two sets are disjoint and cover the positive integers. The positive form of the first step is `beattySeq_symmDiff_beattySeq'_pos`, which needs no irrationality.

<?decl Irrational.beattySeq_symmDiff_beattySeq_pos?>
:::

**Example.** For $r = \sqrt3$, $s = \frac{3 + \sqrt3}2 \approx 2.366$. The first terms of $\lfloor ks \rfloor$ are $2, 4, 7, 9, 11, 14$. With the eight terms $1, 3, 5, 6, 8, 10, 12, 13$ of $\lfloor k\sqrt3 \rfloor$, they give each of $1, \dots, 14$ exactly once.

### Examples

**Counterexample.** Rayleigh's theorem needs $r$ irrational. For $r = s = 2$, both sets are the positive even numbers, so the odd numbers are in neither set and the even numbers are in both. The general theorem still holds, with $B'_2(m) = 2m - 1$ in place of $B_2(m)$.

**Counterexample.** Niven's theorem needs the angle to be a rational multiple of $\pi$. Let $\theta \in [0, \pi]$ with $\cos\theta = \frac13$. Then $\cos\theta$ is rational and not in the list. Then $\theta/\pi$ is irrational, by the theorem.

**Example.** The theorem on Beatty sequences gives a way to count. For $r = \sqrt2$ and $s = 2 + \sqrt2$ and an integer $N \ge 1$, the number of $k \ge 1$ with $\lfloor k\sqrt2 \rfloor \le N$ is $\lfloor (N + 1)/\sqrt2 \rfloor$, and the number of $m \ge 1$ with $\lfloor m(2 + \sqrt2) \rfloor \le N$ is $\lfloor (N + 1)/(2 + \sqrt2) \rfloor$. By Rayleigh's theorem the two numbers add up to $N$. For $N = 10$: $\lfloor 11/1.414 \rfloor = 7$ and $\lfloor 11/3.414 \rfloor = 3$.

### The library around it

Section 1 of this chapter lists the closure rules of `Irrational`, the criterion `irrational_nrt_of_notint_nrt` for roots of integers, and the forms `niven_sin`, `niven_angle_eq` and `irrational_cos_rat_mul_pi` of Niven's theorem. The module `Mathlib.NumberTheory.Niven` also proves that $\sin(\pi r)$ and $\tan(\pi r)$ are algebraic for rational $r$. The normalized Chebyshev polynomials `Polynomial.Chebyshev.C` are defined for every commutative ring and for $n \in \mathbb{Z}$, with $C_{-n} = C_n$. The Beatty module has the symmetric variant `beattySeq'_symmDiff_beattySeq_pos`.

- `beattySeq`: the map $k \mapsto \lfloor k r \rfloor$ from $\mathbb{Z}$ to $\mathbb{Z}$, for a real number $r$.
- `beattySeq'`: the map $k \mapsto \lceil k r \rceil - 1$ from $\mathbb{Z}$ to $\mathbb{Z}$, which agrees with `beattySeq` except at the $k$ with $kr \in \mathbb{Z}$.
- `beattySeq_symmDiff_beattySeq'_pos`: under `r.HolderConjugate s`, the symmetric difference of the positive terms of `beattySeq r` and `beattySeq' s` is the set of positive integers. This is the corollary above.

### Exercises

1. (A) Prove that $\sqrt3$ is irrational by the method of the first theorem.
2. (A) Compute $C_6$, and show with $\theta = \pi/6$ that $\sqrt3 = 2\cos\frac\pi6$ is a root of $C_6 + 2$. Factor $C_6 + 2$.
3. (A) Use the second lemma to show that $X^3 - X - 1$ has no rational root.
4. (B) Show that $C_n(X) = X^n - nX^{n-2} + \cdots$ for $n \ge 2$, that is, find the coefficient of $X^{n-2}$.
5. (B) Prove Niven's theorem for the sine: if $r$ is rational and $\sin(\pi r)$ is rational, then $\sin(\pi r) \in \{-1, -\frac12, 0, \frac12, 1\}$. Use $\sin(\pi r) = \cos(\pi(\frac12 - r))$.
6. (B) Show that $\cos\frac{2\pi}9$ is irrational, and find the monic cubic polynomial with integer coefficients that has $2\cos\frac{2\pi}9$ as a root.
7. (B) For $r = \varphi$, show that $s = \varphi^2$, and show that $\lfloor k\varphi^2 \rfloor = \lfloor k\varphi \rfloor + k$.
8. (C) Prove the converse of the theorem on Beatty sequences in this form: if $r, s > 0$ are irrational and the positive terms of $\lfloor kr \rfloor$ and $\lfloor ks \rfloor$ partition the positive integers, then $\frac1r + \frac1s = 1$. Count the terms at most $N$ and divide by $N$.

### Notes and history

The argument with two intervals of lengths $\frac1r$ and $\frac1s$ follows the module docstring of `Mathlib.NumberTheory.Rayleigh`, which gives the Wikipedia article on Beatty sequences as its reference. Lean proves Niven's theorem through roots of unity and integral closure, and the Chebyshev form of this section is a version of the same argument that uses only polynomials with integer coefficients.

### Reference

<?reference?>
