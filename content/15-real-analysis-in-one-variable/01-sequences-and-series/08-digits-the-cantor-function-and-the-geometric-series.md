---
title: Digits, the Cantor function and the geometric series
kind: theory
modules:
  - Mathlib.Analysis.Real.OfDigits
  - Mathlib.Analysis.Real.Cardinality
  - Mathlib.Analysis.SpecificLimits.Normed
explains:
  E3: [Real.ofDigits, Real.ofDigits_digits]
  E2: [Real.digits, Cardinal.cantorFunction, Units.oneSub]
  E1: auto
lower:
  Real.digits: "the digit sequence that Real.ofDigits_digits inverts; its properties are steps of the proof of that theorem"
  Cardinal.cantorFunction: "a tool for the cardinality of the real line in Cardinal.mk_real, through Cardinal.cantorFunction_injective"
  Units.oneSub: "the bundled form of the geometric series identities mul_neg_geom_series and geom_series_mul_neg as a unit of a normed ring"
families: []
requires: [V02, V13, V31]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Digits, the Cantor function and the geometric series

### Overview

Section 3 of this chapter sums the geometric series: for $0 \le r < 1$,
$$\sum_{n \ge 0} r^n = \frac{1}{1 - r}.$$
This section gives three applications of this formula that Mathlib states as definitions. The first is the expansion of a real number in a base $b \ge 2$. A sequence of digits $d_0, d_1, d_2, \ldots$ with $0 \le d_i < b$ defines the number $0.d_0 d_1 d_2 \ldots$ in base $b$, and each number of $[0, 1)$ has such an expansion. The second is the Cantor function, which sends a sequence of bits to a sum of powers of a number $c$. For $0 < c < \frac12$ it is injective, and this gives the cardinality of $\mathbb{R}$ in Section 5. The third is the inverse of $1 - t$ in a normed ring, for $\|t\| < 1$, as the sum of the series $\sum_n t^n$.

In each case the geometric series gives the convergence and a bound for the tail. The main theorem of the section is the theorem on digits: for $b > 1$ and $x \in [0, 1)$, the series of the digits of $x$ has the sum $x$. Section 5 lists the library around the first two modules. This section gives the full proofs.

### Definitions

**Definition (Digit series).** Let $b \ge 1$ be a natural number, and let $d = (d_i)_{i \ge 0}$ be a sequence with $d_i \in \{0, 1, \ldots, b - 1\}$. The *value* of $d$ in base $b$ is
$$\operatorname{ofDigits}(d) = \sum_{i \ge 0} \frac{d_i}{b^{i+1}} = 0.d_0 d_1 d_2 \ldots$$

::: mathlib
`Real.ofDigits` · `Mathlib.Analysis.Real.OfDigits`

The digit sequence has the type `ℕ → Fin b`, so each digit is a natural number less than `b`. The term `Real.ofDigitsTerm d i` is `d i * (b ^ (i + 1))⁻¹`, and `Real.ofDigits d` is the sum `∑' i, Real.ofDigitsTerm d i`. The base is implicit, and it is read from the type of `d`.

<?decl Real.ofDigits?>
:::

The series converges. Each term is nonnegative and at most $\frac{b - 1}{b^{i+1}}$ (`Real.ofDigitsTerm_nonneg`, `Real.ofDigitsTerm_le`), and for $b \ge 2$ the geometric series gives
$$\sum_{i \ge 0} \frac{b - 1}{b^{i+1}} = \frac{b - 1}{b} \cdot \frac{1}{1 - 1/b} = 1.$$
So $0 \le \operatorname{ofDigits}(d) \le 1$ (`Real.summable_ofDigitsTerm`, `Real.ofDigits_nonneg`, `Real.ofDigits_le_one`). The value $1$ is taken by the constant sequence $b - 1$ (`Real.ofDigits_const_last_eq_one`). For $b = 1$ all digits are $0$ and the value is $0$.

**Definition (Digits of a real number).** Let $b \ge 1$ and $x \in \mathbb{R}$. The *digits* of $x$ in base $b$ are
$$\operatorname{digits}(x, b)_i = \lfloor x\, b^{i+1} \rfloor \bmod b \qquad (i \ge 0),$$
where the floor of a negative number is replaced by $0$.

- `Real.digits`: `Real.digits x b i = Fin.ofNat b ⌊x * b ^ (i + 1)⌋₊`, a sequence `ℕ → Fin b`. The class `NeZero b` makes `Fin b` nonempty. The floor `⌊·⌋₊` is the natural floor, which is $0$ on negative numbers, and `Fin.ofNat` reduces modulo `b`.

For $x \in [0, 1)$ the number $\lfloor x b^{i+1} \rfloor$ is the integer formed by the first $i + 1$ digits of $x$, and its residue modulo $b$ is the last of them. The definition gives a digit for each real $x$, but only the digits of a number of $[0, 1)$ have the expected meaning.

**Definition (Cantor function).** Let $c \in \mathbb{R}$. For a sequence $f = (f_n)_{n \ge 0}$ of truth values, let $[f_n]$ be $1$ if $f_n$ is true and $0$ if $f_n$ is false. The *Cantor function* with ratio $c$ is
$$\operatorname{cantor}_c(f) = \sum_{n \ge 0} [f_n]\, c^n.$$

- `Cardinal.cantorFunction`: `Cardinal.cantorFunction c f = ∑' n, Cardinal.cantorFunctionAux c f n`, where the term `Cardinal.cantorFunctionAux c f n` is `c ^ n` if `f n` is true and `0` if it is false (`Cardinal.cantorFunctionAux_true`, `Cardinal.cantorFunctionAux_false`).

For $0 \le c < 1$ the terms lie between $0$ and $c^n$, so the series converges by comparison with the geometric series (`Cardinal.summable_cantor_function`), and $0 \le \operatorname{cantor}_c(f) \le \frac{1}{1 - c}$. The first term splits off: $\operatorname{cantor}_c(f) = [f_0] + c \cdot \operatorname{cantor}_c(f_1, f_2, \ldots)$ (`Cardinal.cantorFunction_succ`).

**Definition (The unit $1 - t$).** Let $R$ be a normed ring in which the geometric series $\sum_n t^n$ converges for each $t$ with $\|t\| < 1$. This holds in each complete normed ring, such as $\mathbb{R}$, $\mathbb{C}$ or a ring of square matrices. For $\|t\| < 1$, the element $1 - t$ is a unit of $R$, with the inverse $\sum_{n \ge 0} t^n$.

- `Units.oneSub`: for `t : R` and `h : ‖t‖ < 1`, the unit `Units.oneSub t h : Rˣ` with the value `1 - t` and the inverse `∑' n, t ^ n`. The class `HasSummableGeomSeries R` states the convergence hypothesis. The two products are `mul_neg_geom_series` and `geom_series_mul_neg`.

### Theorems and proofs

**Lemma (Agreement of the first digits).** Let $d$ and $e$ be digit sequences in base $b \ge 1$ with $d_i = e_i$ for $i < n$. Then $|\operatorname{ofDigits}(d) - \operatorname{ofDigits}(e)| \le b^{-n}$.

*Proof.* Split the series after $n$ terms. The terms with $i \ge n$ form the series $b^{-n} \sum_{j \ge 0} d_{n+j} / b^{j+1}$, so
$$\operatorname{ofDigits}(d) = \sum_{i < n} \frac{d_i}{b^{i+1}} + b^{-n} \operatorname{ofDigits}(d_n, d_{n+1}, \ldots).$$
The same holds for $e$, with the same finite sum. The two tails lie in $[0, 1]$, so their difference has absolute value at most $1$, and the difference of the values is at most $b^{-n}$. $\square$

This is `Real.abs_ofDigits_sub_ofDigits_le`, and the splitting is `Real.ofDigits_eq_sum_add_ofDigits`.

**Lemma (Partial sums of the digits).** Let $b \ge 1$, let $x \in [0, 1)$ and let $d = \operatorname{digits}(x, b)$. Then for each $n \in \mathbb{N}$,
$$b^n \sum_{i < n} \frac{d_i}{b^{i+1}} = \lfloor b^n x \rfloor.$$

*Proof.* First, for $y \ge 0$, $\left\lfloor \lfloor b y \rfloor / b \right\rfloor = \lfloor y \rfloor$. Indeed, let $m = \lfloor y \rfloor$. Then $bm \le by < bm + b$, so $bm \le \lfloor by \rfloor \le bm + b - 1$, and the quotient of $\lfloor by \rfloor$ by $b$ is $m$.

Now use induction on $n$. For $n = 0$ the left side is $0$, and $\lfloor x \rfloor = 0$ since $0 \le x < 1$. For the step, put $N = \lfloor b^{n+1} x \rfloor$. Division with remainder gives $N = b \lfloor N / b \rfloor + (N \bmod b)$. By the first part with $y = b^n x$, $\lfloor N / b \rfloor = \lfloor b^n x \rfloor$, and by definition $N \bmod b = d_n$. So
$$b^{n+1} \sum_{i < n+1} \frac{d_i}{b^{i+1}} = b \cdot b^n \sum_{i < n} \frac{d_i}{b^{i+1}} + d_n = b \lfloor b^n x \rfloor + d_n = N,$$
with the induction hypothesis in the second step. $\square$

This is `Real.ofDigits_digits_sum_eq`.

**Theorem (Expansion in base $b$).** Let $b > 1$ and $x \in [0, 1)$. Then $\operatorname{ofDigits}(\operatorname{digits}(x, b)) = x$.

*Proof.* Let $s_n = \sum_{i < n} d_i / b^{i+1}$ be the partial sums of the digit series. By the lemma, $s_n = \lfloor b^n x \rfloor / b^n$. Since $b^n x - 1 < \lfloor b^n x \rfloor \le b^n x$,
$$x - b^{-n} < s_n \le x.$$
Since $b > 1$, $b^{-n} = (1/b)^n \to 0$ (Section 1). By the squeeze theorem $s_n \to x$. The terms of the digit series are nonnegative, so the series converges, and its sum is the limit of the partial sums. So $\operatorname{ofDigits}(\operatorname{digits}(x, b)) = x$. $\square$

::: mathlib
`Real.ofDigits_digits` · `Mathlib.Analysis.Real.OfDigits`

The hypotheses are `1 < b` and `x ∈ Set.Ico 0 1`. The proof in Mathlib is the proof above. The two bounds of the squeeze are `Real.le_sum_ofDigitsTerm_digits` and `Real.sum_ofDigitsTerm_digits_le`, and the limit of the partial sums is `Real.hasSum_ofDigitsTerm_digits`. With the bound $0 \le \operatorname{ofDigits}(d) \le 1$, it shows that each number of $[0, 1]$ is a value (`Real.ofDigits_SurjOn`).

<?decl Real.ofDigits_digits?>
:::

The theorem gives one composition. The other composition fails: $\operatorname{ofDigits}$ is not injective, as the examples below show, and $\operatorname{digits}(\operatorname{ofDigits}(d), b)$ need not be $d$.

**Proposition (Convergence of the Cantor function).** For $0 \le c < 1$ and each sequence $f$ of truth values, the series $\sum_n [f_n] c^n$ converges, and $\operatorname{cantor}_c(f) = [f_0] + c \cdot \operatorname{cantor}_c(f_1, f_2, \ldots)$.

*Proof.* The terms satisfy $0 \le [f_n] c^n \le c^n$, and the geometric series $\sum_n c^n$ converges, so the comparison test of Section 3 applies. The second formula splits off the term with $n = 0$ and takes the factor $c$ out of the other terms. $\square$

Section 5 proves with this formula that $\operatorname{cantor}_c$ is injective for $0 < c < \frac12$ (`Cardinal.cantorFunction_injective`). The reason is that the tail after a first difference is at most $\sum_{k > n} c^k = \frac{c^{n+1}}{1 - c} < c^n$. So the sequences of truth values, a set of cardinality $2^{\aleph_0}$, embed into $\mathbb{R}$.

**Proposition (Inverse of $1 - t$).** Let $R$ be a normed ring in which the geometric series converge, and let $\|t\| < 1$. Then
$$(1 - t) \sum_{n \ge 0} t^n = 1 = \left(\sum_{n \ge 0} t^n\right)(1 - t).$$

*Proof.* For each $N$, $(1 - t) \sum_{n < N} t^n = 1 - t^N = \left(\sum_{n < N} t^n\right)(1 - t)$, since the sum telescopes. The norm is submultiplicative, so $\|t^N\| \le \|t\|^N \to 0$, and $t^N \to 0$. Multiplication is continuous, so the limit $N \to \infty$ gives both identities. $\square$

### Examples

**Example (Values of digit series).** In base $10$, the constant sequence $3, 3, 3, \ldots$ has the value $\sum_i \frac{3}{10^{i+1}} = \frac{3}{10} \cdot \frac{1}{1 - 1/10} = \frac13$. The constant sequence $9, 9, 9, \ldots$ has the value $1$. The sequences $1, 0, 0, \ldots$ and $0, 9, 9, \ldots$ both have the value $\frac{1}{10}$, so $\operatorname{ofDigits}$ is not injective.

**Example (Digits of $\frac13$ in base $2$).** For $x = \frac13$ and $b = 2$, the numbers $\lfloor 2^{i+1}/3 \rfloor$ are $0, 1, 2, 5, 10, 21, \ldots$, and their residues modulo $2$ are $0, 1, 0, 1, 0, 1, \ldots$. The theorem gives
$$\frac13 = \sum_{k \ge 0} \frac{1}{2^{2k+2}} = \frac14 \cdot \frac{1}{1 - 1/4},$$
which agrees with the geometric series. The lemma for $n = 3$ says $2^3 \left(\frac{0}{2} + \frac{1}{4} + \frac{0}{8}\right) = 2 = \lfloor 8/3 \rfloor$.

**Example (The expansion chooses the finite form).** For $x = \frac{1}{10}$ and $b = 10$, the numbers $\lfloor 10^{i+1}/10 \rfloor = 10^i$ give the digits $1, 0, 0, \ldots$. The floor rounds down, so $\operatorname{digits}$ never gives an expansion that ends with a constant tail $b - 1, b - 1, \ldots$. So $\operatorname{digits}(\operatorname{ofDigits}(0, 9, 9, \ldots), 10) = (1, 0, 0, \ldots)$.

**Example (Digits outside $[0, 1)$).** For $x = 1.5$ and $b = 10$, the numbers $\lfloor 1.5 \cdot 10^{i+1} \rfloor$ are $15, 150, 1500, \ldots$, with the residues $5, 0, 0, \ldots$. So $\operatorname{ofDigits}(\operatorname{digits}(1.5, 10)) = 0.5$: for $x \ge 0$ the digits are the digits of the fractional part of $x$. For $x < 0$ the natural floor is $0$, all digits are $0$, and the value is $0$. So the hypothesis $x \in [0, 1)$ of the theorem is necessary.

**Example (The Cantor function).** For $c = \frac13$ and the sequence true, false, true, false, $\ldots$, the value is $\sum_k 9^{-k} = \frac98$. For $c = \frac12$ the function is not injective: the sequence true, false, false, $\ldots$ and the sequence false, true, true, $\ldots$ both have the value $1$. This is the reason for the hypothesis $c < \frac12$ of `Cardinal.cantorFunction_injective`.

**Example (The unit $1 - t$).** In $\mathbb{R}$ with $t = \frac12$, the inverse of $1 - t = \frac12$ is $\sum_n 2^{-n} = 2$. In a ring of square matrices, let $t$ be a matrix with $t^2 = 0$ and $\|t\| < 1$. The series stops after two terms, and the inverse of $1 - t$ is $1 + t$. Indeed $(1 - t)(1 + t) = 1 - t^2 = 1$.

### The library around it

The module `Mathlib.Analysis.Real.OfDigits` defines `Real.ofDigitsTerm`, `Real.ofDigits` and `Real.digits`. It proves the bounds `Real.ofDigitsTerm_nonneg`, `Real.ofDigitsTerm_le`, `Real.ofDigits_nonneg` and `Real.ofDigits_le_one`, the convergence `Real.summable_ofDigitsTerm`, the splitting `Real.ofDigits_eq_sum_add_ofDigits` and the continuity `Real.continuous_ofDigits` for the product topology on the digit sequences. The module `Mathlib.Analysis.Real.Cardinality` builds the Cantor function from `Cardinal.cantorFunctionAux` and proves `Cardinal.cantorFunction_le`, `Cardinal.increasing_cantorFunction`, `Cardinal.cantorFunction_injective` and `Cardinal.mk_real`. The module `Mathlib.Analysis.SpecificLimits.Normed` gives the geometric series in a normed ring: `summable_geometric_of_norm_lt_one`, `geom_series_eq_inverse` and the bound `tsum_geometric_le_of_norm_lt_one`. The module `Mathlib.Analysis.Normed.Ring.Units` uses `Units.oneSub` for `NormedRing.inverse_one_sub` and the perturbation `Units.add` of a unit.

The names of this section at the level of a statement:

- `Real.digits`: `Real.digits x b i = Fin.ofNat b ⌊x * b ^ (i + 1)⌋₊`, as in the Definitions. Its partial sums are `Real.ofDigits_digits_sum_eq`.
- `Cardinal.cantorFunction`: `Cardinal.cantorFunction c f = ∑' n, Cardinal.cantorFunctionAux c f n` for `c : ℝ` and `f : ℕ → Bool`. Its first term splits off by `Cardinal.cantorFunction_succ`.
- `Units.oneSub`: `Units.oneSub t h : Rˣ` with the value `1 - t` and the inverse `∑' n, t ^ n`, for `h : ‖t‖ < 1` in a normed ring with `HasSummableGeomSeries R`. Then `Ring.inverse (1 - t)` is the inverse of this unit (`NormedRing.inverse_one_sub`).

Common errors of a learner:

- Applying `Real.ofDigits_digits` to a number outside `Set.Ico 0 1`. For $x \ge 1$ the composition gives the fractional part of $x$, not $x$.
- Forgetting the class `NeZero b`. The function `Real.digits` needs it for the type `Fin b`, and a goal with a variable base needs an instance such as `NeZero.of_pos`.
- Expecting `Units.oneSub` in a normed ring without the class `HasSummableGeomSeries`. A complete normed ring has it, but an incomplete one may not.

### Exercises

1. (A) Compute the first eight digits of $\frac15$ in base $2$, and check that the digit series has the sum $\frac15$.
2. (A) Show that the constant sequence $b - 1, b - 1, \ldots$ has the value $1$ in base $b \ge 2$.
3. (A) Show that $\operatorname{digits}(x + 1, b) = \operatorname{digits}(x, b)$ for $x \ge 0$ and $b \ge 1$.
4. (B) Show that each $y \in [0, 1]$ is the value of some digit sequence in base $b \ge 2$. Hint: treat $y = 1$ apart.
5. (B) Let $0 \le c < 1$. Show that $f_n \le g_n$ for each $n$ (false $\le$ true) implies $\operatorname{cantor}_c(f) \le \operatorname{cantor}_c(g)$.
6. (B) Let $|t| < 1$ in $\mathbb{R}$. Show that $\left|\frac{1}{1 - t} - \sum_{n < N} t^n\right| \le \frac{|t|^N}{1 - |t|}$.
7. (C) Show that $\operatorname{cantor}_{1/2}(f) = 2 \operatorname{ofDigits}(d)$ in base $2$, where $d_n$ is $1$ if $f_n$ is true and $0$ if it is false. Deduce that the image of $\operatorname{cantor}_{1/2}$ is $[0, 2]$.
8. (C) Let $R$ be a normed ring with summable geometric series, and let $\|t\| < 1$. Show that $\left\|(1 - t)^{-1} - 1 - t\right\| \le \frac{\|t\|^2}{1 - \|t\|}$.

### Notes and history

The decimal expansion is the case $b = 10$, and the binary expansion the case $b = 2$. The example $0.0999\ldots = 0.1000\ldots$ shows the standard fact that a number $k / b^n$ of $(0, 1)$ has two expansions and that each other number of $[0, 1)$ has exactly one. For $c = \frac13$ the image of the Cantor function, scaled by $\frac23$, is the Cantor set: the numbers of $[0, 1]$ with a ternary expansion that has only the digits $0$ and $2$. The series $\sum_n t^n$ for the inverse of $1 - t$ is the Neumann series of operator theory, and Volume 16 uses it to prove that the units of a complete normed ring form an open set.

### Reference

<?reference?>
