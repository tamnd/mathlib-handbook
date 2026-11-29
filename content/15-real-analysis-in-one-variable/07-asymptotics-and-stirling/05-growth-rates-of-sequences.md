---
title: Growth rates of sequences
kind: theory
modules:
  - Mathlib.Analysis.Asymptotics.LinearGrowth
  - Mathlib.Analysis.Asymptotics.ExpGrowth
  - Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
explains:
  E3: [LinearGrowth.linearGrowthSup, ExpGrowth.expGrowthSup]
  E2: [LinearGrowth.linearGrowthInf, ExpGrowth.expGrowthInf, LinearGrowth.linearGrowthSupBotHom, LinearGrowth.linearGrowthInfTopHom, ExpGrowth.expGrowthSupBotHom, ExpGrowth.expGrowthInfTopHom, Asymptotics.SuperpolynomialDecay.polynomial_mul, Asymptotics.superpolynomialDecay_iff_zpow_tendsto_zero]
  E1: auto
lower:
  LinearGrowth.linearGrowthInf: "the twin of LinearGrowth.linearGrowthSup with liminf in place of limsup"
  ExpGrowth.expGrowthInf: "the twin of ExpGrowth.expGrowthSup with liminf in place of limsup"
  LinearGrowth.linearGrowthSupBotHom: "LinearGrowth.linearGrowthSup bundled as a map that preserves max and the bottom element, from LinearGrowth.linearGrowthSup_sup"
  LinearGrowth.linearGrowthInfTopHom: "LinearGrowth.linearGrowthInf bundled as a map that preserves min and the top element, the twin of LinearGrowth.linearGrowthSupBotHom"
  ExpGrowth.expGrowthSupBotHom: "ExpGrowth.expGrowthSup bundled as a map that preserves max and the bottom element, from ExpGrowth.expGrowthSup_sup"
  ExpGrowth.expGrowthInfTopHom: "ExpGrowth.expGrowthInf bundled as a map that preserves min and the top element, the twin of ExpGrowth.expGrowthSupBotHom"
  Asymptotics.SuperpolynomialDecay.polynomial_mul: "a closure property of Asymptotics.SuperpolynomialDecay that follows from the closure under sums, constant multiples and powers of the parameter"
  Asymptotics.superpolynomialDecay_iff_zpow_tendsto_zero: "an equivalent form of the definition Asymptotics.SuperpolynomialDecay with integer powers, a step toward Asymptotics.superpolynomialDecay_iff_isBigO"
families: []
requires: [V02, V13, V15.C01, V15.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Growth rates of sequences

### Overview

Section 3 of this chapter surveys the Mathlib modules on growth rates and on superpolynomial decay. This section gives the definitions of the growth rates in full, with their first properties and their proofs. The sequence $5n + \sin n$ grows like $5n$, and the sequence $3^n + n^2$ grows like $3^n$. A single number describes each growth: the linear rate $5$ and the exponential rate $\log 3$.

The upper linear growth of a sequence $u$ is $\limsup u_n / n$, and the lower linear growth is $\liminf u_n / n$. The upper exponential growth of a sequence $u$ of nonnegative numbers is $\limsup \frac{1}{n} \log u_n$, and the lower exponential growth is the $\liminf$. So the exponential rates of $u$ are the linear rates of $\log u$. The values are extended reals. Then every sequence has rates, also a sequence that tends to $\infty$ faster than every multiple of $n$, or a sequence with zeros.

The main property of the upper rates is that the rate of a maximum is the maximum of the rates. So the rate of a sum of two nonnegative sequences is the larger rate: the faster sequence wins. Mathlib states this property in the language of lattices: the upper rate is a map that preserves the maximum of two elements and the least element. The lower rates have the twin property for the minimum.

The last part proves two properties of superpolynomial decay from Section 3: a polynomial in the parameter does not change it, and integer powers give an equivalent definition.

### Definitions

The rates take values in the extended reals $\overline{\mathbb{R}} = [-\infty, \infty]$. In $\overline{\mathbb{R}}$ every sequence has a $\limsup$ and a $\liminf$ (Chapter 1, Section 2). Recall their characterization: $\limsup_n x_n \le a$ if and only if for every $b > a$, eventually $x_n < b$, and $a \le \limsup_n x_n$ if and only if for every $b < a$, infinitely often $x_n > b$.

**Definition (Linear growth).** Let $u = (u_n)$ be a sequence in $\overline{\mathbb{R}}$. The *upper linear growth* and the *lower linear growth* of $u$ are
$$\overline{\lambda}(u) = \limsup_{n \to \infty} \frac{u_n}{n}, \qquad \underline{\lambda}(u) = \liminf_{n \to \infty} \frac{u_n}{n}.$$

The upper rate is the smallest number $a$ such that $u_n \le bn$ eventually for each $b > a$. So it answers the question: which lines $bn$ bound $u$ from above for large $n$? The lower rate answers the question for the lines below $u$. If $u_n / n$ has a limit $a$, then both rates are $a$.

The first properties follow from the properties of $\limsup$ and $\liminf$:

1. The rates depend only on the values $u_n$ for large $n$. In particular the value $u_0 / 0$ has no effect.
2. If $u_n \le v_n$ for all large $n$, then $\overline{\lambda}(u) \le \overline{\lambda}(v)$ and $\underline{\lambda}(u) \le \underline{\lambda}(v)$.
3. Always $\underline{\lambda}(u) \le \overline{\lambda}(u)$, since $\liminf x_n \le \limsup x_n$ in $\overline{\mathbb{R}}$.
4. The sequence $u_n = an$ has both rates $a$, since $u_n / n = a$ for $n \ge 1$.
5. The two rates are dual: $\underline{\lambda}(-u) = -\overline{\lambda}(u)$, since $\liminf(-x_n) = -\limsup x_n$.

::: mathlib
`LinearGrowth.linearGrowthSup` · `Mathlib.Analysis.Asymptotics.LinearGrowth`

`linearGrowthSup u = limsup (fun n ↦ u n / n) atTop` for `u : ℕ → R`, with `R` a conditionally complete lattice with a division and a cast from `ℕ`. Nearly all the lemmas take `R = EReal`. For `R = ℝ` the value is a junk value when $u_n / n$ is not bounded. Property 4 is `LinearGrowth.linearGrowthSup_const_mul_self`.

<?decl LinearGrowth.linearGrowthSup?>
:::

::: mathlib
`LinearGrowth.linearGrowthInf` · `Mathlib.Analysis.Asymptotics.LinearGrowth`

The lower rate, `liminf (fun n ↦ u n / n) atTop`. Property 3 is `LinearGrowth.linearGrowthInf_le_linearGrowthSup`, with side conditions of boundedness that `EReal` proves automatically.

<?decl LinearGrowth.linearGrowthInf?>
:::

**Definition (Exponential growth).** Let $u = (u_n)$ be a sequence in $[0, \infty]$. The *upper exponential growth* and the *lower exponential growth* of $u$ are
$$\overline{\varepsilon}(u) = \limsup_{n \to \infty} \frac{\log u_n}{n}, \qquad \underline{\varepsilon}(u) = \liminf_{n \to \infty} \frac{\log u_n}{n},$$
with $\log 0 = -\infty$ and $\log \infty = \infty$.

The motivation is the comparison with the sequences $e^{bn}$. The upper rate is the smallest $a$ such that $u_n \le e^{bn}$ eventually for each $b > a$. For $u_n = 3^n$ both rates are $\log 3$. The rates forget polynomial factors and constant factors: $n^5 3^n$ and $7 \cdot 3^n$ also have both rates $\log 3$, since $\frac{1}{n}\log(n^5) \to 0$ and $\frac{1}{n}\log 7 \to 0$. This is the point of view of the root test for series in Chapter 1: $\limsup u_n^{1/n} = e^{\overline{\varepsilon}(u)}$.

By definition, $\overline{\varepsilon}(u) = \overline{\lambda}(\log \circ u)$ and $\underline{\varepsilon}(u) = \underline{\lambda}(\log \circ u)$. So the five properties of the linear rates give five properties of the exponential rates. Property 2 holds because $\log$ is increasing on $[0, \infty]$. Property 5 becomes $\underline{\varepsilon}(1/u) = -\overline{\varepsilon}(u)$, because $\log(1/x) = -\log x$ on $[0, \infty]$. The zero sequence has both rates $-\infty$, and the constant sequence $\infty$ has both rates $\infty$.

::: mathlib
`ExpGrowth.expGrowthSup` · `Mathlib.Analysis.Asymptotics.ExpGrowth`

`expGrowthSup u = limsup (fun n ↦ log (u n) / n) atTop` for `u : ℕ → ℝ≥0∞`, with values in `EReal` and the logarithm `ENNReal.log`. The lemma `ExpGrowth.expGrowthSup_def` is the reduction to `LinearGrowth.linearGrowthSup (ENNReal.log ∘ u)`.

<?decl ExpGrowth.expGrowthSup?>
:::

::: mathlib
`ExpGrowth.expGrowthInf` · `Mathlib.Analysis.Asymptotics.ExpGrowth`

The lower rate, with the `liminf`. The reduction to the linear rate is `ExpGrowth.expGrowthInf_def`.

<?decl ExpGrowth.expGrowthInf?>
:::

### Theorems and proofs

#### The rate of a maximum

**Lemma (The upper limit of a maximum).** For sequences $(x_n)$ and $(y_n)$ in $\overline{\mathbb{R}}$,
$$\limsup_n \max(x_n, y_n) = \max\bigl(\limsup_n x_n, \limsup_n y_n\bigr).$$

*Proof.* Let $S$ be the left side and $M$ the right side. Since $x_n \le \max(x_n, y_n)$ and $y_n \le \max(x_n, y_n)$, the monotonicity of $\limsup$ gives $\limsup x_n \le S$ and $\limsup y_n \le S$, so $M \le S$. For the converse, let $b > M$. Then $b > \limsup x_n$, so eventually $x_n < b$. In the same way, eventually $y_n < b$. So eventually $\max(x_n, y_n) < b$, and $S \le b$. Since this holds for every $b > M$, $S \le M$. $\square$

**Theorem (Upper linear growth of a maximum).** For sequences $u$ and $v$ in $\overline{\mathbb{R}}$,
$$\overline{\lambda}(\max(u, v)) = \max\bigl(\overline{\lambda}(u), \overline{\lambda}(v)\bigr),$$
and the constant sequence $-\infty$ has upper linear growth $-\infty$.

*Proof.* For $n \ge 1$ the map $x \mapsto x / n$ is increasing on $\overline{\mathbb{R}}$, so it commutes with the maximum: $\max(u_n, v_n) / n = \max(u_n / n, v_n / n)$. The lemma gives the first claim. For the second claim, $(-\infty) / n = -\infty$ for $n \ge 1$, and the $\limsup$ of the constant sequence $-\infty$ is $-\infty$. $\square$

So the upper linear growth is a map from the sequences in $\overline{\mathbb{R}}$ to $\overline{\mathbb{R}}$ that preserves the maximum of two elements and the least element. By induction it preserves the maximum of finitely many sequences.

::: mathlib
`LinearGrowth.linearGrowthSupBotHom` · `Mathlib.Analysis.Asymptotics.LinearGrowth`

The map `linearGrowthSup` as a `SupBotHom (ℕ → EReal) EReal`. Its fields are `LinearGrowth.linearGrowthSup_sup`, the first claim, and `LinearGrowth.linearGrowthSup_bot`, the second claim. The general lemmas on such maps then give `LinearGrowth.linearGrowthSup_biSup` for a finite family.

<?decl LinearGrowth.linearGrowthSupBotHom?>
:::

**Corollary (Lower linear growth of a minimum).** For sequences $u$ and $v$ in $\overline{\mathbb{R}}$, $\underline{\lambda}(\min(u, v)) = \min(\underline{\lambda}(u), \underline{\lambda}(v))$, and the constant sequence $\infty$ has lower linear growth $\infty$.

*Proof.* Apply the theorem to $-u$ and $-v$. Since $\min(u, v) = -\max(-u, -v)$, property 5 of the definition gives $\underline{\lambda}(\min(u, v)) = -\overline{\lambda}(\max(-u, -v)) = -\max(-\underline{\lambda}(u), -\underline{\lambda}(v)) = \min(\underline{\lambda}(u), \underline{\lambda}(v))$. The second claim is the second claim of the theorem for $-u$. $\square$

::: mathlib
`LinearGrowth.linearGrowthInfTopHom` · `Mathlib.Analysis.Asymptotics.LinearGrowth`

The map `linearGrowthInf` as an `InfTopHom (ℕ → EReal) EReal`, with the fields `LinearGrowth.linearGrowthInf_inf` and `LinearGrowth.linearGrowthInf_top`.

<?decl LinearGrowth.linearGrowthInfTopHom?>
:::

**Corollary (Exponential growth of a maximum and a minimum).** For sequences $u$ and $v$ in $[0, \infty]$,
$$\overline{\varepsilon}(\max(u, v)) = \max\bigl(\overline{\varepsilon}(u), \overline{\varepsilon}(v)\bigr), \qquad \underline{\varepsilon}(\min(u, v)) = \min\bigl(\underline{\varepsilon}(u), \underline{\varepsilon}(v)\bigr).$$
The zero sequence has upper exponential growth $-\infty$, and the constant sequence $\infty$ has lower exponential growth $\infty$.

*Proof.* The logarithm is increasing on $[0, \infty]$, so $\log \max(u_n, v_n) = \max(\log u_n, \log v_n)$ and $\log \min(u_n, v_n) = \min(\log u_n, \log v_n)$. Apply the theorem and the first corollary to $\log \circ u$ and $\log \circ v$. The values at the constant sequences follow from $\log 0 = -\infty$ and $\log \infty = \infty$. $\square$

::: mathlib
`ExpGrowth.expGrowthSupBotHom` · `Mathlib.Analysis.Asymptotics.ExpGrowth`

The map `expGrowthSup` as a `SupBotHom (ℕ → ℝ≥0∞) EReal`, with the fields `ExpGrowth.expGrowthSup_sup` and `ExpGrowth.expGrowthSup_zero`. The twin `ExpGrowth.expGrowthInfTopHom` is an `InfTopHom`, with the fields `ExpGrowth.expGrowthInf_inf` and `ExpGrowth.expGrowthInf_top`.

<?decl ExpGrowth.expGrowthSupBotHom?>
:::

The corollary gives the rule "the faster sequence wins" for sums. If $u$ and $v$ are sequences in $[0, \infty]$, then
$$\max(u_n, v_n) \le u_n + v_n \le 2\max(u_n, v_n).$$
The factor $2$ does not change the exponential rates, since $\frac{1}{n}\log 2 \to 0$. So $\overline{\varepsilon}(u + v) = \max(\overline{\varepsilon}(u), \overline{\varepsilon}(v))$. This is `ExpGrowth.expGrowthSup_add` of Section 3.

#### Superpolynomial decay

Recall from Section 3 that $f$ has superpolynomial decay along a filter $l$ with the parameter $k$ if $k(x)^n f(x) \to 0$ along $l$ for each $n \in \mathbb{N}$. The typical case is $k(x) = x$ and $x \to \infty$.

**Proposition (A polynomial factor).** If $f$ has superpolynomial decay along $l$ with the parameter $k$, and $p$ is a polynomial, then $x \mapsto p(k(x))\, f(x)$ has superpolynomial decay along $l$ with the parameter $k$.

*Proof.* Write $p(t) = \sum_{i = 0}^{d} c_i t^i$. For $n \in \mathbb{N}$,
$$k(x)^n\, p(k(x))\, f(x) = \sum_{i = 0}^{d} c_i\, k(x)^{n + i} f(x).$$
Each term tends to $0$ along $l$, by the definition with the exponent $n + i$. A finite sum of terms that tend to $0$ tends to $0$. $\square$

::: mathlib
`Asymptotics.SuperpolynomialDecay.polynomial_mul` · `Mathlib.Analysis.Asymptotics.SuperpolynomialDecay`

The polynomial is `p : β[X]` and the factor is `p.eval (k x)`. The values lie in a commutative semiring `β` with continuous addition and multiplication. The Mathlib proof is an induction on `p` with `Asymptotics.SuperpolynomialDecay.add`, `Asymptotics.SuperpolynomialDecay.const_mul` and `Asymptotics.SuperpolynomialDecay.param_pow_mul`.

<?decl Asymptotics.SuperpolynomialDecay.polynomial_mul?>
:::

**Proposition (Integer powers).** Let $k \to \infty$ along $l$, with values in an ordered field with the order topology, such as $\mathbb{R}$. Then $f$ has superpolynomial decay along $l$ with the parameter $k$ if and only if $k(x)^z f(x) \to 0$ along $l$ for each $z \in \mathbb{Z}$.

*Proof.* The condition for $z = n \ge 0$ is the definition, so the condition implies superpolynomial decay. Conversely, let $f$ have superpolynomial decay and let $z = -m$ with $m > 0$. Since $k \to \infty$, eventually $k(x) \ge 1$, and then $0 < k(x)^{-m} \le 1$. So eventually $|k(x)^{-m} f(x)| \le |f(x)|$. The case $n = 0$ of the definition gives $f(x) \to 0$, so $k(x)^{-m} f(x) \to 0$. $\square$

::: mathlib
`Asymptotics.superpolynomialDecay_iff_zpow_tendsto_zero` · `Mathlib.Analysis.Asymptotics.SuperpolynomialDecay`

The hypothesis is `Tendsto k l atTop`, and the condition is `∀ z : ℤ, Tendsto (fun a ↦ k a ^ z * f a) l (𝓝 0)`. The forms with $O$ and $o$ of Section 3, `Asymptotics.superpolynomialDecay_iff_isBigO` and `Asymptotics.superpolynomialDecay_iff_isLittleO`, use this form.

<?decl Asymptotics.superpolynomialDecay_iff_zpow_tendsto_zero?>
:::

### Examples

**Example (A linear rate with a limit).** Let $u_n = 5n + \sin n$. Then $\frac{u_n}{n} = 5 + \frac{\sin n}{n}$, and $\left|\frac{\sin n}{n}\right| \le \frac{1}{n} \to 0$. So $u_n / n \to 5$, and $\overline{\lambda}(u) = \underline{\lambda}(u) = 5$.

**Example (Two different linear rates).** Let $u_n = (2 + (-1)^n)\, n$. Then $u_n / n$ is $3$ for even $n$ and $1$ for odd $n$. The $\limsup$ is $3$ and the $\liminf$ is $1$, so $\overline{\lambda}(u) = 3$ and $\underline{\lambda}(u) = 1$. The line $3n$ bounds $u$ from above, and no line $bn$ with $b < 3$ does. The line $n$ bounds $u$ from below, and no line $bn$ with $b > 1$ does.

**Example (A linear rate $\infty$).** Let $u_n = n^2$. Then $u_n / n = n \to \infty$, so both linear rates are $\infty$. In $\mathbb{R}$ the $\limsup$ of $n$ does not exist, and this is why the rates take values in $\overline{\mathbb{R}}$.

**Example (The faster sequence wins).** Let $u_n = 3^n + n^2$. The sequence $3^n$ has both exponential rates $\log 3$, since $\frac{1}{n}\log 3^n = \log 3$. The sequence $n^2$ has both rates $0$, since $\frac{2\log n}{n} \to 0$. By the rule for sums, $\overline{\varepsilon}(u) = \max(\log 3, 0) = \log 3$. For the lower rate, $3^n \le u_n$ gives $\underline{\varepsilon}(u) \ge \log 3$, and $\underline{\varepsilon}(u) \le \overline{\varepsilon}(u) = \log 3$. So both rates are $\log 3$.

**Example (A sequence with zeros).** Let $u_n = 2^n$ for even $n$ and $u_n = 0$ for odd $n$. Then $\frac{1}{n}\log u_n$ is $\log 2$ for even $n$ and $-\infty$ for odd $n$. So $\overline{\varepsilon}(u) = \log 2$ and $\underline{\varepsilon}(u) = -\infty$. The value $\log 0 = -\infty$ keeps the definition meaningful for this sequence.

**Example (A polynomial times $e^{-x}$).** The function $e^{-x}$ has superpolynomial decay as $x \to \infty$ with the parameter $x$: for each $n$, $x^n e^{-x} \to 0$ (Section 1). By Proposition (A polynomial factor), $(x^3 - 7x + 2) e^{-x}$ has superpolynomial decay too. By Proposition (Integer powers), also $x^{-2} e^{-x} \to 0$. Here this is clear, since both factors tend to $0$.

### The library around it

The two modules `Mathlib.Analysis.Asymptotics.LinearGrowth` and `Mathlib.Analysis.Asymptotics.ExpGrowth` have the same structure: the definitions, the values on constant and geometric sequences, the order and the lattice operations, the sums and products with their side conditions in `EReal`, and the subsequences. Section 3 of this chapter lists these lemmas with tables. The bundled maps of this section give the lemmas for finite families: `LinearGrowth.linearGrowthSup_biSup` and `ExpGrowth.expGrowthSup_biSup`.

- `LinearGrowth.linearGrowthInf`: the lower linear growth, property 3 and the corollary for the minimum.
- `ExpGrowth.expGrowthInf`: the lower exponential growth.
- `ExpGrowth.expGrowthInfTopHom`: the second part of Corollary (Exponential growth of a maximum and a minimum).
- `ExpGrowth.expGrowthSup_le_iff`: $\overline{\varepsilon}(u) \le a$ if and only if $u_n \le e^{bn}$ eventually for each $b > a$, with `EReal.exp`.
- `LinearGrowth.le_linearGrowthSup_iff`: $a \le \overline{\lambda}(u)$ if and only if $bn \le u_n$ infinitely often for each $b < a$.

Common errors of a learner:

- Expecting the lower rate of a sum to be the maximum of the lower rates. The sequences $2^n$ on even $n$ and $0$ on odd $n$, and the reverse, have lower rates $-\infty$, and their sum $2^n$ has lower rate $\log 2$.
- Using `linearGrowthSup` with `R = ℝ` for an unbounded sequence: the result is a junk value.

### Exercises

1. (A) Compute the linear rates of $u_n = n \cos(\pi n / 2)$ and the exponential rates of $u_n = n!$.
2. (A) Show that $\overline{\varepsilon}(c\, u) = \overline{\varepsilon}(u)$ for each constant $c \in (0, \infty)$.
3. (B) Prove that $\overline{\varepsilon}(u) = \log \limsup_n u_n^{1/n}$ for a sequence $u$ in $[0, \infty)$, and deduce the root test for a series of nonnegative terms from the rates: the series converges if $\overline{\varepsilon}(u) < 0$ and diverges if $\overline{\varepsilon}(u) > 0$.
4. (B) Prove that $\overline{\lambda}(u + v) \le \overline{\lambda}(u) + \overline{\lambda}(v)$ for real sequences with finite rates, and give an example with strict inequality.
5. (B) Prove Lemma (The upper limit of a maximum) for the $\liminf$ and the minimum, without the duality.
6. (B) Show that $f(x) = e^{-x^2}$ has superpolynomial decay as $x \to \infty$, and that $p(x) e^{-x^2}$ has it for each polynomial $p$.
7. (C) Let $u$ be a sequence in $(0, \infty)$ with $u_{m + n} \le u_m u_n$ for all $m, n$. Prove that $\overline{\varepsilon}(u) = \underline{\varepsilon}(u) = \inf_{n \ge 1} \frac{\log u_n}{n}$ (the lemma of Fekete).

### Notes and history

The upper exponential growth is the logarithm of the number $\limsup u_n^{1/n}$ of the root test of Cauchy. For a power series $\sum a_n z^n$ the formula of Cauchy and Hadamard gives the radius of convergence as $e^{-\overline{\varepsilon}(|a_n|)}$. Exponential rates measure the entropy of a dynamical system and the growth of a group. The lemma of Fekete in Exercise 7 is the standard tool to show that such a rate is a limit. Superpolynomial decay describes the Schwartz functions of Fourier analysis, whose derivatives all decay faster than every power of $|x|$.

### Reference

<?reference?>
