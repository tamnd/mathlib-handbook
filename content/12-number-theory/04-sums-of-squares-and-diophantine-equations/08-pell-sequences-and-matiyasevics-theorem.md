---
title: Pell sequences and the theorem of Matiyasevic
kind: theory
modules:
  - Mathlib.NumberTheory.PellMatiyasevic
explains:
  E3: [Pell.pell, Pell.matiyasevic]
  E2: [Pell.xn, Pell.yn, Pell.pell_eq, Pell.xn_add, Pell.yn_add, Pell.xy_coprime, Pell.strictMono_y, Pell.yn_ge_n, Pell.yn_modEq_a_sub_one, Pell.yn_modEq_two, Pell.xy_modEq_of_modEq, Pell.y_dvd_iff, Pell.xy_modEq_yn, Pell.ysq_dvd_yy, Pell.dvd_of_ysq_dvd, Pell.modEq_of_xn_modEq]
  E1: auto
families: []
requires: [V02.C02, V06.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Pell sequences and the theorem of Matiyasevic

### Overview

Hilbert's tenth problem asks for an algorithm that decides whether a polynomial equation with integer coefficients has a solution in integers. The negative answer rests on one fact: the exponential function $(a, b) \mapsto a^b$ can be defined by a system of polynomial equations. Section 4 of this chapter describes the Diophantine sets of Mathlib and states this fact. Its proof goes through the solutions of the special Pell equation
$$x^2 - (a^2 - 1)y^2 = 1, \qquad a \ge 2.$$
The solutions form two sequences $x_n$, $y_n$ that grow exponentially in $n$. The key result of this section, the theorem of Matiyasevic, says that the relation "$x = x_k$ and $y = y_k$" is equivalent to a finite list of Pell equations and congruences. A list of this kind is Diophantine, so the relation between $k$ and $y_k$ is Diophantine.

The proof uses only elementary facts: the addition formulas, the growth of the sequences, divisibility of $y_n$, and the periodicity of $x_n$ modulo $x_m$.

### Definitions

Fix a natural number $a \ge 2$ and put $d = a^2 - 1$. Then $(a - 1)^2 < d < a^2$, so $d$ is not a square, and $\varepsilon = a + \sqrt d$ is a solution of Pell's equation for $d$: $a^2 - d \cdot 1^2 = 1$.

**Definition (The Pell sequence).** The Pell sequence for $a$ is the sequence of pairs $(x_n, y_n)$ of natural numbers with
$$(x_0, y_0) = (1, 0), \qquad (x_{n+1}, y_{n+1}) = (a x_n + d y_n, \; x_n + a y_n).$$

The motivation is the product in $\mathbb{Z}[\sqrt d]$: $(x_n + y_n\sqrt d)(a + \sqrt d) = (a x_n + d y_n) + (x_n + a y_n)\sqrt d$. So by induction
$$x_n + y_n \sqrt d = \varepsilon^n.$$
First properties: the conjugate gives $x_n - y_n\sqrt d = \bar\varepsilon^n$ with $\bar\varepsilon = a - \sqrt d = \varepsilon^{-1}$, so $x_n^2 - d y_n^2 = (\varepsilon\bar\varepsilon)^n = 1$. Each pair of the sequence is a solution of Pell's equation for $d$. The numbers $x_n \ge 1$ and $y_n \ge 0$ are natural numbers by the recursion, and $x_n \ge a^n$, since $x_{n+1} \ge a x_n$.

::: mathlib
`Pell.pell` · `Mathlib.NumberTheory.PellMatiyasevic`

`Pell.pell a1 n` is the pair, where `a1 : 1 < a` is the hypothesis $a \ge 2$. The coordinates are `Pell.xn a1 n` and `Pell.yn a1 n`, with `Pell.pell_val`. The equation is `Pell.pell_eq`: `xn a1 n * xn a1 n - d a * yn a1 n * yn a1 n = 1` in `ℕ`, where `d a = a * a - 1`. The element $\varepsilon^n$ is `Pell.pellZd a1 n` in `ℤ√(d a)`.

<?decl Pell.pell?>
:::

**Example ($a = 2$).** Here $d = 3$ and the pairs are $(1, 0), (2, 1), (7, 4), (26, 15), (97, 56)$. Check: $97^2 - 3 \cdot 56^2 = 9409 - 9408 = 1$.

**Example ($a = 3$).** Here $d = 8$ and the pairs are $(1, 0), (3, 1), (17, 6), (99, 35), (577, 204)$. The first coordinates $1, 3, 17, 99, 577$ satisfy $x_{n+2} = 6 x_{n+1} - x_n$.

### Theorems and proofs

Write $x_n$, $y_n$ for the sequence of $a$, and $x_n(b)$, $y_n(b)$ when another parameter $b \ge 2$ is used.

**Lemma (All solutions).** If $x, y \in \mathbb{N}$ and $x^2 - d y^2 = 1$, then $(x, y) = (x_n, y_n)$ for some $n$.

*Proof.* By the theorem on the fundamental solution in Section 3 of this chapter, the solutions are $\pm\varepsilon_1^m$ with $m \in \mathbb{Z}$, for the fundamental solution $\varepsilon_1$. Each solution with $y \ge 1$ has $x^2 = 1 + d y^2 \ge 1 + d = a^2$, so $x \ge a$. So $(a, 1)$ has the least $x$ among the solutions with $x > 1$ and $y > 0$, and $\varepsilon_1 = \varepsilon$. Now $\alpha = x + y\sqrt d \ge 1$ as a real number. The elements $-\varepsilon^m$ are negative, and $\varepsilon^m < 1$ for $m < 0$. So $\alpha = \varepsilon^n$ with $n \ge 0$, and $(x, y) = (x_n, y_n)$. $\square$

**Lemma (Addition and recursion).** For all $m, n$:
$$x_{m+n} = x_m x_n + d y_m y_n, \qquad y_{m+n} = x_m y_n + y_m x_n,$$
and $x_{n+2} = 2a x_{n+1} - x_n$, $y_{n+2} = 2a y_{n+1} - y_n$. For $j \le m$ also $x_{m - j} = x_m x_j - d y_m y_j$.

*Proof.* Expand $\varepsilon^{m+n} = \varepsilon^m \varepsilon^n$ and compare the coordinates. For the recursion, $\varepsilon + \bar\varepsilon = 2a$ and $\varepsilon\bar\varepsilon = 1$, so $\varepsilon^2 = 2a\varepsilon - 1$ and $\varepsilon^{n+2} = 2a\varepsilon^{n+1} - \varepsilon^n$. For the last formula expand $\varepsilon^{m - j} = \varepsilon^m \bar\varepsilon^j$. $\square$

**Lemma (Growth and coprimality).** The sequences $(x_n)$ and $(y_n)$ are strictly increasing, $y_n \ge n$, and $\gcd(x_n, y_n) = 1$.

*Proof.* $y_{n+1} = x_n + a y_n > y_n$ since $x_n \ge 1$, and $x_{n+1} = a x_n + d y_n > x_n$. Since $y_0 = 0$ and the sequence of natural numbers $y_n$ is strictly increasing, $y_n \ge n$. A common divisor of $x_n$ and $y_n$ divides $x_n^2 - d y_n^2 = 1$. $\square$

**Lemma (Three congruences).** (1) $y_n \equiv n \pmod{a - 1}$. (2) $y_n \equiv n \pmod 2$. (3) If $b \ge 2$ and $a \equiv b \pmod c$, then $x_n \equiv x_n(b)$ and $y_n \equiv y_n(b) \pmod c$.

*Proof.* Work in $\mathbb{Z}$ with the recursion of the second lemma. For (1), $a \equiv 1$, so $y_{n+2} \equiv 2y_{n+1} - y_n$. With $y_0 = 0$ and $y_1 = 1$, induction gives $y_n \equiv n$, since $2(n+1) - n = n + 2$. For (2), $y_{n+2} \equiv -y_n \equiv y_n \pmod 2$, and $y_0 = 0$, $y_1 = 1$. For (3), the sequences for $a$ and for $b$ satisfy recursions whose coefficients $2a \equiv 2b$ agree modulo $c$, and their first two terms $1, a$ and $1, b$ (and $0, 1$ for $y$) agree modulo $c$. Induction gives the claim. $\square$

**Lemma (Divisibility).** $y_m \mid y_n$ if and only if $m \mid n$.

*Proof.* If $n = mk$, the addition formula $y_{m(k+1)} = x_{mk} y_m + y_{mk} x_m$ and induction on $k$ give $y_m \mid y_{mk}$. Conversely, let $y_m \mid y_n$. If $m = 0$, then $y_n = 0$, so $n = 0$. Let $m > 0$, and write $n = qm + r$ with $0 \le r < m$. Then $y_n = x_{qm} y_r + y_{qm} x_r$. Here $y_m$ divides $y_n$ and $y_{qm}$, so it divides $x_{qm} y_r$. A common divisor of $y_m$ and $x_{qm}$ divides $y_{qm}$ and $x_{qm}$, so it is $1$. So $y_m \mid y_r$. Since $0 \le y_r < y_m$, this gives $y_r = 0$ and $r = 0$. $\square$

**Lemma (Squares).** For all $n, k$, $y_{nk} \equiv k x_n^{k-1} y_n \pmod{y_n^3}$. So $y_n^2 \mid y_{n y_n}$, and $y_n^2 \mid y_t$ implies $y_n \mid t$.

*Proof.* By the binomial theorem,
$$x_{nk} + y_{nk}\sqrt d = (x_n + y_n\sqrt d)^k = \sum_{i=0}^{k} \binom{k}{i} x_n^{k-i} y_n^i (\sqrt d)^i.$$
The coefficient of $\sqrt d$ is the sum over odd $i$, and all its terms with $i \ge 3$ are divisible by $y_n^3$. The term $i = 1$ is $k x_n^{k-1} y_n$. With $k = y_n$ this gives $y_n^2 \mid y_{n y_n}$. Now let $y_n^2 \mid y_t$. If $n = 0$, then $y_t = 0$ and $t = 0$. Let $n > 0$. By the last lemma $n \mid t$; write $t = nk$. The congruence gives $y_n^2 \mid k x_n^{k-1} y_n$, so $y_n \mid k x_n^{k-1}$. Since $\gcd(x_n, y_n) = 1$, $y_n \mid k$, and so $y_n \mid t$. $\square$

**Lemma (Residues of $x$).** Let $n \ge 1$. Then $x_{2n \pm j} \equiv -x_j \pmod{x_n}$ for $j \le 2n$ in the case of the minus sign, and $x_{4n \pm j} \equiv x_j \pmod{x_n}$, again with $j \le 2n$ for the minus sign. If $0 < i \le n$ and $x_j \equiv x_i \pmod{x_n}$, then $j \equiv i$ or $j \equiv -i \pmod{4n}$.

*Proof.* Step 1. By the addition formula, $x_{2n} = x_n^2 + d y_n^2 = 2x_n^2 - 1 \equiv -1$ and $y_{2n} = 2x_n y_n \equiv 0 \pmod{x_n}$. So $x_{2n + j} = x_{2n} x_j + d y_{2n} y_j \equiv -x_j$, and by the subtraction formula $x_{2n - j} = x_{2n} x_j - d y_{2n} y_j \equiv -x_j$. Apply this twice: $x_{4n \pm j} \equiv x_j$.

Step 2: the residues of $x_0, \dots, x_{2n}$. For $0 \le k < n$, $1 \le x_k < x_n$, so the residue of $x_k$ is $x_k$. The residue of $x_n$ is $0$. For $0 \le k < n$, the residue of $x_{2n - k}$ is $x_n - x_k$ by step 1. These $2n + 1$ residues are distinct, with one exception. The numbers $x_k$ are distinct, the numbers $x_n - x_k$ are distinct, and both lie in $[1, x_n - 1]$. A coincidence $x_k = x_n - x_l$ with $k, l < n$ means $x_k + x_l = x_n$. But $x_n = a x_{n-1} + d y_{n-1} \ge 2x_{n-1} \ge x_k + x_l$, with equality only if $a = 2$, $y_{n-1} = 0$ and $k = l = n - 1$, that is $a = 2$, $n = 1$, $k = l = 0$. In this exception the indices $0$ and $2$ have the same residue $1$ modulo $x_1 = 2$.

Step 3. Let $0 < i \le n$ and $x_j \equiv x_i$. Let $j_0 \in [0, 4n)$ with $j_0 \equiv j \pmod{4n}$; then $x_{j_0} \equiv x_j$ by step 1. If $j_0 \le 2n$, put $j_1 = j_0$. Otherwise put $j_1 = 4n - j_0 < 2n$, so that $x_{j_1} \equiv x_{4n - j_1} = x_{j_0}$. In both cases $j_1 \in [0, 2n]$ and $x_{j_1} \equiv x_i$. The index $i$ is in $[1, n]$, so it is not one of the two indices $0, 2$ of the exception. By step 2, $j_1 = i$. So $j \equiv i$ or $j \equiv -i \pmod{4n}$. $\square$

**Theorem (Matiyasevic).** Let $a, k, x, y$ be natural numbers. Then $a > 1$ and $(x, y) = (x_k, y_k)$ if and only if $a > 1$, $k \le y$, and either $x = 1$ and $y = 0$, or there are natural numbers $u, v, s, t, b$ with
$$x^2 - (a^2 - 1) y^2 = 1, \qquad u^2 - (a^2 - 1) v^2 = 1, \qquad s^2 - (b^2 - 1) t^2 = 1,$$
$$b > 1, \quad b \equiv 1 \pmod{4y}, \quad b \equiv a \pmod{u}, \quad v > 0, \quad y^2 \mid v, \quad s \equiv x \pmod u, \quad t \equiv k \pmod{4y}.$$

*Proof.* First let $(x, y) = (x_k, y_k)$. By the growth lemma $k \le y_k = y$. If $k = 0$, then $x = 1$ and $y = 0$. Let $k \ge 1$, so $y \ge 1$. Put $m = 2ky$, $u = x_m$ and $v = y_m$. Then $v > 0$ since $m > 0$. By the lemma on squares $y^2 = y_k^2 \mid y_{ky}$, and $y_{ky} \mid y_{2ky} = v$ by the divisibility lemma. So $y^2 \mid v$. By the second congruence $v \equiv m \equiv 0 \pmod 2$, and $\gcd(u, v) = 1$, so $u$ is odd. Since $y \mid v$, also $\gcd(u, y) = 1$. So $u$ and $4y$ are coprime, and the Chinese remainder theorem (Volume 2, Chapter 2, Section 4) gives $b$ with $b \equiv a \pmod u$ and $b \equiv 1 \pmod{4y}$. Add a multiple of $4uy$ to make $b > 1$. Put $s = x_k(b)$ and $t = y_k(b)$. The three Pell equations hold by the definition. The third congruence lemma with $c = u$ gives $s = x_k(b) \equiv x_k = x \pmod u$. The first congruence lemma for $b$ gives $t \equiv k \pmod{b - 1}$, and $4y \mid b - 1$, so $t \equiv k \pmod{4y}$.

Conversely, let the conditions hold. If $x = 1$ and $y = 0$, then $k \le 0$, so $k = 0$ and $(x, y) = (x_0, y_0)$. In the other case, the lemma on all solutions gives indices with $(x, y) = (x_i, y_i)$, $(u, v) = (x_n, y_n)$ and $(s, t) = (x_j(b), y_j(b))$. It is enough to show $i = k$. If $i = 0$, then $y = 0$ and $k = 0$. Let $i > 0$, so $y_i \ge 1$.

1. $i \le n$: from $y_i^2 \mid y_n$ and $y_n = v > 0$ follows $y_i \le y_n$, and the sequence $y$ is strictly increasing.
2. $4y_i \mid 4n$: the lemma on squares gives $y_i \mid n$.
3. $j \equiv k \pmod{4y_i}$: the first congruence lemma for $b$ gives $t \equiv j \pmod{b - 1}$, and $4y_i \mid b - 1$. Also $t \equiv k$.
4. $j \equiv \pm i \pmod{4y_i}$: the third congruence lemma gives $x_j \equiv x_j(b) = s \equiv x = x_i \pmod{x_n}$. With 1, the lemma on residues gives $j \equiv \pm i \pmod{4n}$, and then modulo $4y_i$ by 2.

So $k \equiv i$ or $k \equiv -i \pmod{4y_i}$. Now $k \le y_i$ and $i \le y_i$, so $0 < k + i \le 2y_i < 4y_i$. The case $k \equiv -i$ would give $4y_i \mid k + i$, which is false. So $k \equiv i \pmod{4y_i}$ with $0 \le k, i < 4y_i$, and $k = i$. $\square$

::: mathlib
`Pell.matiyasevic` · `Mathlib.NumberTheory.PellMatiyasevic`

The theorem, in the form `(∃ a1 : 1 < a, xn a1 k = x ∧ yn a1 k = y) ↔ 1 < a ∧ k ≤ y ∧ (x = 1 ∧ y = 0 ∨ ∃ u v s t b, ...)`. The Pell equations are written in `ℕ` as `x * x - (a * a - 1) * y * y = 1`. The lemmas of this section are `Pell.xn_add`, `Pell.yn_add`, `Pell.xy_coprime`, `Pell.strictMono_y`, `Pell.yn_ge_n`, `Pell.yn_modEq_a_sub_one`, `Pell.yn_modEq_two`, `Pell.xy_modEq_of_modEq`, `Pell.y_dvd_iff`, `Pell.xy_modEq_yn`, `Pell.ysq_dvd_yy`, `Pell.dvd_of_ysq_dvd` and `Pell.modEq_of_xn_modEq`.

<?decl Pell.matiyasevic?>
:::

### Examples

**Example (Divisibility for $a = 2$).** The values $y_n$ for $n = 0, \dots, 6$ are $0, 1, 4, 15, 56, 209, 780$. Here $y_2 = 4$ divides $y_4 = 56$ and $y_6 = 780$, but not $y_3 = 15$ or $y_5 = 209$, as the divisibility lemma says. Also $y_2^2 = 16$ divides $y_{2 \cdot 4} = y_8 = 10864 = 16 \cdot 679$.

**Example (Residues modulo $x_2$ for $a = 2$).** Here $x_2 = 7$, and $x_0, \dots, x_8$ are $1, 2, 7, 26, 97, 362, 1351, 5042, 18817$. Their residues modulo $7$ are $1, 2, 0, 5, 6, 5, 0, 2, 1$, with period $4n = 8$. The residue $2$ of $x_1$ occurs at the indices $1$ and $7 \equiv -1 \pmod 8$ only, as in the lemma on residues.

**Example (The case $k = 1$ of the theorem).** Let $a = 2$, $k = 1$, so $(x, y) = (2, 1)$. The proof takes $m = 2$, $u = x_2 = 7$, $v = y_2 = 4$, and $b$ with $b \equiv 2 \pmod 7$ and $b \equiv 1 \pmod 4$, for example $b = 9$. Then $s = x_1(9) = 9 \equiv 2 = x \pmod 7$ and $t = y_1(9) = 1 \equiv k \pmod 4$.

**Counterexample (The condition $k \le y$ is needed).** Let $a = 2$ and $(x, y) = (2, 1) = (x_1, y_1)$. For $k = 5$ the congruence $t \equiv k \pmod{4y}$ holds with $t = 1$, since $5 \equiv 1 \pmod 4$, and all other conditions hold with the values of the last example. But $(x_5, y_5) \ne (2, 1)$. The bound $k \le y$ rules out this $k$.

### The library around it

The module `Mathlib.NumberTheory.PellMatiyasevic` works with natural numbers, which are the domain of Diophantine sets in Mathlib. The same sequences in `ℤ` are `Pell.xz` and `Pell.yz`, and `Pell.pellZd a1 n` is $\varepsilon^n$ in `ℤ√(d a)`. The module also characterizes $c = a^b$ by Pell equations and congruences. This uses the congruence `Pell.x_sub_y_dvd_pow` modulo $2a'a - a^2 - 1$ for a large auxiliary $a'$. Section 4 of this chapter shows how `Dioph.pell_dioph` and `Dioph.pow_dioph` turn these two characterizations into Diophantine definitions.

Common errors of a learner:

- The subtraction in `x * x - (a * a - 1) * y * y = 1` is truncated subtraction in `ℕ`. It is correct here because the left side is at least $1$ for a solution, but a rewrite with ring identities needs a cast to `ℤ` first.
- Each lemma takes the proof `a1 : 1 < a` as an argument, so `Pell.xn a1 n` and `Pell.xn b1 n` for two parameters need two such proofs.

### Exercises

1. (A) Compute $(x_n, y_n)$ for $a = 4$ and $n \le 3$, and check $x_3^2 - 15y_3^2 = 1$.
2. (A) Show that $x_n^2 + d y_n^2 = x_{2n}$ and $2 x_n y_n = y_{2n}$.
3. (A) Show that $y_n \equiv n \pmod 3$ for $a = 4$ and for $a = 7$.
4. (B) Prove that $\gcd(y_m, y_n) = y_{\gcd(m, n)}$.
5. (B) Show that $a^n \le x_n \le (2a)^n$ and $y_n \le (2a)^n$.
6. (B) Show that $x_n$ is odd for all $n$ if $a$ is odd, and that for even $a$ the number $x_n$ is even if and only if $n$ is odd.
7. (B) For $a = 3$, find the residues of $x_0, \dots, x_{12}$ modulo $x_3 = 99$, and check the lemma on residues.
8. (C) Prove that for $y \ge 1$, $k \ge 1$ and $a > y^k$ the number $y^k$ is the remainder of $x_k - (a - y) y_k$ modulo $2ay - y^2 - 1$. This is the step that leads from the theorem of this section to the exponential function.

### Notes and history

The theorem gives the last step of the negative solution of Hilbert's tenth problem: the relation $y = y_k(a)$ grows exponentially in $k$ and is Diophantine, and a Diophantine relation of exponential growth is enough to define the exponential function. The proof of this section follows the exposition in Davis, *Hilbert's tenth problem is unsolvable*. A standard reference is Matiyasevich, *Hilbert's Tenth Problem*.

### Reference

<?reference?>
