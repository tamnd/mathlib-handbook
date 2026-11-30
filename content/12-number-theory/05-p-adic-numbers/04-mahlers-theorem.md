---
title: Mahler's theorem
kind: theory
modules:
  - Mathlib.NumberTheory.Padics.MahlerBasis
  - Mathlib.NumberTheory.Padics.Measure.AmiceTransform
explains:
  E3: [PadicInt.hasSum_mahler, AbstractMeasure.amiceTransformEquiv]
  E2: [PadicInt.fwdDiff_tendsto_zero, PadicInt.fwdDiff_iter_le_of_forall_le, IsUltrametricDist.norm_fwdDiff_iter_apply_le, AbstractMeasure.amiceTransform]
  E1: auto
lower:
  AbstractMeasure.amiceTransform: "the underlying linear map of AbstractMeasure.amiceTransformEquiv, for a general coefficient ring R where only injectivity holds"
families: []
requires: [V13.C03, V13.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Mahler's theorem

### Overview

A continuous function on the real interval $[0, 1]$ is a uniform limit of polynomials, but the polynomials are not unique and the coefficients of a good approximation can be large. On $\mathbb{Z}_p$ the situation is much better. Each continuous function $f : \mathbb{Z}_p \to \mathbb{Q}_p$ has exactly one expansion
$$f(x) = \sum_{n \ge 0} a_n\binom{x}{n},$$
the coefficients $a_n$ tend to $0$, and the series converges uniformly on $\mathbb{Z}_p$. The coefficients are the iterated forward differences $a_n = \Delta^n f(0)$, so they are explicit finite sums of values of $f$ at integers.

Section 3 stated this theorem and described its Lean form. This section gives the full proof. The proof follows the argument of the Mathlib file. It has three steps. The first step is a bound for $\Delta^n f(0)$ from the uniform continuity of $f$ and the divisibility of $\binom{p^t}{j}$ by $p$. The second step shows that a series $\sum a_n\binom{x}{n}$ with $a_n \to 0$ converges uniformly. The third step compares the sum with $f$ on $\mathbb{N}$ by Newton's interpolation formula, and uses that $\mathbb{N}$ is dense in $\mathbb{Z}_p$.

The last part proves the theorem of Amice, which identifies the $p$-adic measures on $\mathbb{Z}_p$ with the power series over $\mathbb{Z}_p$. The section uses compactness and uniform continuity from Volume 13, and the norm on $\mathbb{Z}_p$ from Sections 1 and 2.

### Definitions

In all of this section, $p$ is a prime and $E$ is a complete normed abelian group that is also a $\mathbb{Z}_p$-module, with $\|a v\| \le |a|\,\|v\|$ for $a \in \mathbb{Z}_p$ and $v \in E$, and with the ultrametric inequality $\|v + w\| \le \max(\|v\|, \|w\|)$. The main examples are $E = \mathbb{Z}_p$, $E = \mathbb{Q}_p$ and $E = \mathbb{C}_p$.

For a continuous function $f : \mathbb{Z}_p \to E$, the sup norm is $\|f\| = \sup_{x \in \mathbb{Z}_p}\|f(x)\|$. It is finite because $\mathbb{Z}_p$ is compact. The space $C(\mathbb{Z}_p, E)$ with this norm is complete, and it is ultrametric because $E$ is.

**Definition (forward difference).** For a function $f : \mathbb{Z}_p \to E$, the forward difference is the function $\Delta f(x) = f(x + 1) - f(x)$. Its iterates are $\Delta^0 f = f$ and $\Delta^{n+1} f = \Delta(\Delta^n f)$.

The motivation is the discrete form of the Taylor formula. For a polynomial $f$, the values $\Delta^n f(0)$ play the part of the derivatives $f^{(n)}(0)$, and the functions $\binom{x}{n}$ play the part of $x^n/n!$. The reason is the identity $\Delta\binom{x}{n} = \binom{x}{n-1}$ for $n \ge 1$, which is Pascal's rule, the analogue of $(x^n/n!)' = x^{n-1}/(n-1)!$.

The first properties are as follows. The map $\Delta$ is additive and commutes with each shift $T_h f(x) = f(x + h)$. With the shift $T = T_1$, there is the operator identity $\Delta = T - 1$. The operators $T$ and $1$ commute, so the binomial theorem applies to both $(T - 1)^n$ and $T^m = (1 + \Delta)^m$.

**Theorem (the two difference formulas).** For each function $f : \mathbb{Z}_p \to E$, each $x \in \mathbb{Z}_p$ and $n, m \in \mathbb{N}$,
$$\Delta^n f(x) = \sum_{j=0}^{n}(-1)^{n-j}\binom{n}{j}f(x + j), \qquad f(x + m) = \sum_{k=0}^{m}\binom{m}{k}\Delta^k f(x).$$

*Proof.* The operators $T$ and $1$ commute, so $(T - 1)^n = \sum_j (-1)^{n-j}\binom{n}{j}T^j$. Apply this to $f$ and evaluate at $x$. This gives the first formula. In the same way $T^m = (1 + \Delta)^m = \sum_k \binom{m}{k}\Delta^k$, and evaluation at $x$ gives the second formula. $\square$

::: mathlib
`shift_eq_sum_fwdDiff_iter` · `Mathlib.Algebra.Group.ForwardDiff`

The forward difference is `fwdDiff h f`, written `Δ_[h] f`. The second formula is `shift_eq_sum_fwdDiff_iter`, Newton's formula, and the first is `fwdDiff_iter_eq_sum_shift`.

<?decl shift_eq_sum_fwdDiff_iter?>
:::

**Example.** Let $f(x) = x^2$. Then $\Delta f(x) = 2x + 1$, $\Delta^2 f(x) = 2$, and $\Delta^n f = 0$ for $n \ge 3$. So $\Delta^0 f(0) = 0$, $\Delta f(0) = 1$, $\Delta^2 f(0) = 2$, and Newton's formula at $x = 0$ gives $m^2 = \binom{m}{1} + 2\binom{m}{2}$. This is true: $m + m(m - 1) = m^2$.

**Example.** Let $f(x) = 2^x$ on $\mathbb{N}$. Then $\Delta f(x) = 2^{x+1} - 2^x = 2^x$, so $\Delta^n f(0) = 1$ for all $n$. Newton's formula gives $2^m = \sum_{k=0}^m\binom{m}{k}$, the usual sum of a row of Pascal's triangle. Here the coefficients do not tend to $0$ in $\mathbb{Q}_p$ for any $p$. Mahler's theorem then says that $x \mapsto 2^x$ on $\mathbb{N}$ has no continuous extension to $\mathbb{Z}_p$. For $p = 2$ this is clear directly: $2^{2^t} \to 0$ in $\mathbb{Q}_2$, but $2^t \to 0$ in $\mathbb{Z}_2$ and $2^0 = 1$.

### Theorems and proofs

#### The bound on the differences

**Lemma (a sup bound).** For each continuous $f : \mathbb{Z}_p \to E$, each $x$ and each $n$, $\|\Delta^n f(x)\| \le \|f\|$.

*Proof.* By the first difference formula, $\Delta^n f(x)$ is a sum of terms $c_j f(x + j)$ with integers $c_j$. An integer has $p$-adic norm at most $1$, so $\|c_j f(x + j)\| \le \|f\|$. The ultrametric inequality gives the bound for the sum. $\square$

::: mathlib
`IsUltrametricDist.norm_fwdDiff_iter_apply_le` · `Mathlib.NumberTheory.Padics.MahlerBasis`

This is the lemma for each compact space with an addition, for the step `h` in place of $1$. The proof in Mathlib uses the sum formula, as above.

<?decl IsUltrametricDist.norm_fwdDiff_iter_apply_le?>
:::

The next lemma is the core of the proof. Its idea: the binomial coefficients $\binom{p^t}{j}$ with $0 < j < p^t$ are divisible by $p$, so modulo $p$ the operator $\Delta^{p^t} = (T - 1)^{p^t}$ is equal to $T^{p^t} - 1$, the difference with step $p^t$. If $f$ changes little on steps of size $p^t$, then $\Delta^{p^t}$ makes $f$ small, up to a factor $|p|$.

**Lemma (one step).** Let $f$ be continuous, let $s, t \in \mathbb{N}$, and suppose that $\|f(x) - f(y)\| \le \|f\|/p^s$ for all $x, y$ with $|x - y| \le p^{-t}$. Let $R = p^t$. Then for each $n$,
$$\|\Delta^{n+R}f(0)\| \le \max\left(\max_{1 \le k < R}\frac{\|\Delta^{n+k}f(0)\|}{p}, \frac{\|f\|}{p^s}\right).$$

*Proof.* Apply Newton's formula to the function $g = \Delta^n f$ at $x = 0$ with $m = R$. This gives $g(R) = \sum_{k=0}^R\binom{R}{k}\Delta^{n+k}f(0)$. Separate the terms $k = 0$ and $k = R$:
$$\Delta^{n+R}f(0) = (g(R) - g(0)) - \sum_{k=1}^{R-1}\binom{R}{k}\Delta^{n+k}f(0).$$
For $0 < k < p^t$ the prime $p$ divides $\binom{p^t}{k}$, so $|\binom{R}{k}| \le 1/p$, and each term of the sum has norm at most $\|\Delta^{n+k}f(0)\|/p$. For the first part, the first difference formula gives
$$g(R) - g(0) = \sum_{j=0}^{n}(-1)^{n-j}\binom{n}{j}(f(j + R) - f(j)).$$
Here $|(j + R) - j| = |p^t| = p^{-t}$, so each $\|f(j + R) - f(j)\| \le \|f\|/p^s$, and the integer coefficients have norm at most $1$. The ultrametric inequality, applied to both parts, gives the bound. $\square$

**Lemma (decay).** Under the hypothesis of the last lemma, $\|\Delta^{n + sp^t}f(0)\| \le \|f\|/p^s$ for each $n \in \mathbb{N}$.

*Proof.* Show, by induction on $k \le s$, that $\|\Delta^{n + kp^t}f(0)\| \le \|f\|/p^k$ for all $n$. For $k = 0$ this is the sup bound. Suppose that it is true for $k$, with $k + 1 \le s$. Apply the one-step lemma with $n + kp^t$ in place of $n$. Each $\Delta^{n + kp^t + j}f(0)$ with $1 \le j < p^t$ has the form $\Delta^{n' + kp^t}f(0)$ with $n' = n + j$, so by the induction hypothesis its norm is at most $\|f\|/p^k$. Divided by $p$, this is $\|f\|/p^{k+1}$. The other term is $\|f\|/p^s \le \|f\|/p^{k+1}$, since $k + 1 \le s$. So $\|\Delta^{n + (k+1)p^t}f(0)\| \le \|f\|/p^{k+1}$. $\square$

::: mathlib
`PadicInt.fwdDiff_iter_le_of_forall_le` · `Mathlib.NumberTheory.Padics.MahlerBasis`

This is the decay lemma, with the hypothesis on $f$ in the same form. The one-step lemma is a private lemma of the file, and the divisibility of $\binom{p^t}{k}$ is `Nat.Prime.dvd_choose_pow`.

<?decl PadicInt.fwdDiff_iter_le_of_forall_le?>
:::

**Theorem (the Mahler coefficients tend to zero).** For each continuous $f : \mathbb{Z}_p \to E$, $\Delta^n f(0) \to 0$.

*Proof.* If $f = 0$ there is nothing to prove. Otherwise let $\varepsilon > 0$, and choose $s$ with $\|f\|/p^s < \varepsilon$. The space $\mathbb{Z}_p$ is compact, so $f$ is uniformly continuous. So there is $\delta > 0$ with $\|f(x) - f(y)\| \le \|f\|/p^s$ when $|x - y| < \delta$. Choose $t$ with $p^{-t} < \delta$. Then the decay lemma applies, and $\|\Delta^m f(0)\| \le \|f\|/p^s < \varepsilon$ for each $m \ge sp^t$. $\square$

::: mathlib
`PadicInt.fwdDiff_tendsto_zero` · `Mathlib.NumberTheory.Padics.MahlerBasis`

The statement is `Tendsto (Δ_[1]^[·] f 0) atTop (𝓝 0)`. The proof is the one above, with `PadicInt.exists_pow_neg_lt` for the choice of $t$.

<?decl PadicInt.fwdDiff_tendsto_zero?>
:::

**Example.** Let $p = 2$ and let $f : \mathbb{Z}_2 \to \mathbb{Z}_2$ be the indicator function of $2\mathbb{Z}_2$. It is continuous, since $2\mathbb{Z}_2$ is open and closed. Its values at $0, 1, 2, 3, \dots$ are $1, 0, 1, 0, \dots$. Then $\Delta f(x) = -1$ at even $x$ and $1$ at odd $x$, so $\Delta f = 1 - 2f$, and $\Delta^n f = (-2)^{n-1}(1 - 2f)$ for $n \ge 1$, by induction since $\Delta(1 - 2f) = -2\Delta f$. So $\Delta^n f(0) = (-2)^{n-1}(1 - 2) = -(-2)^{n-1}$, with norm $2^{-(n-1)} \to 0$, as the theorem says.

#### Convergence and the theorem

**Lemma (convergence of Mahler series).** Let $a_n \to 0$ in $E$. Then the series $\sum_n a_n\binom{x}{n}$ converges in $C(\mathbb{Z}_p, E)$.

*Proof.* The function $x \mapsto \binom{x}{n}$ is continuous with values in $\mathbb{Z}_p$ (Section 3), so it has sup norm at most $1$, and the term $x \mapsto a_n\binom{x}{n}$ has sup norm at most $\|a_n\|$. So the terms tend to $0$ in $C(\mathbb{Z}_p, E)$. In an ultrametric space this is enough for the partial sums to be a Cauchy sequence: for $N < M$ the norm of $\sum_{N < n \le M}$ is at most $\max_{N < n \le M}\|a_n\|$. The space $C(\mathbb{Z}_p, E)$ is complete, so the series converges. $\square$

**Theorem (Mahler).** Let $f : \mathbb{Z}_p \to E$ be continuous. Then
$$f = \sum_{n \ge 0}\Delta^n f(0)\binom{x}{n},$$
with convergence in the sup norm.

*Proof.* By the last theorem $\Delta^n f(0) \to 0$, so by the convergence lemma the series converges to a continuous function $F$. Evaluation at a point is continuous for the sup norm, so $F(x) = \sum_n \Delta^n f(0)\binom{x}{n}$ for each $x$. Let $m \in \mathbb{N}$. Then $\binom{m}{n} = 0$ for $n > m$, so the sum at $x = m$ is finite:
$$F(m) = \sum_{n=0}^{m}\binom{m}{n}\Delta^n f(0) = f(0 + m) = f(m),$$
by Newton's formula at $x = 0$. So $F$ and $f$ agree on $\mathbb{N}$. The set $\mathbb{N}$ is dense in $\mathbb{Z}_p$: each $x \in \mathbb{Z}_p$ is congruent modulo $p^k$ to an integer in $\{0, \dots, p^k - 1\}$, at distance at most $p^{-k}$ from $x$ (Section 2). Two continuous functions that agree on a dense set agree everywhere, because $E$ is Hausdorff. So $F = f$. $\square$

::: mathlib
`PadicInt.hasSum_mahler` · `Mathlib.NumberTheory.Padics.MahlerBasis`

The statement is `HasSum (fun n ↦ mahlerTerm (Δ_[1]^[n] f 0) n) f` in `C(ℤ_[p], E)`. The Lean proof is the one above: `PadicInt.hasSum_mahlerSeries` for convergence, `PadicInt.mahlerSeries_apply_nat` and `shift_eq_sum_fwdDiff_iter` on $\mathbb{N}$, and `PadicInt.denseRange_natCast` for density.

<?decl PadicInt.hasSum_mahler?>
:::

**Example.** For $f(x) = x^2$, the first example gives $x^2 = \binom{x}{1} + 2\binom{x}{2}$ on $\mathbb{Z}_p$. Both sides are polynomials, so here the identity also follows from the fact that two polynomials which agree on $\mathbb{N}$ are equal.

#### Measures and the Amice transform

Mahler's theorem has a dual form. A function is a series in the $\binom{x}{n}$, so a continuous linear functional on functions is determined by its values on the $\binom{x}{n}$. These values form a power series.

**Definition (Amice transform).** Let $R$ be a commutative topological ring that is a $\mathbb{Z}_p$-algebra. A *measure* on $\mathbb{Z}_p$ with values in $R$ is a continuous $R$-linear map $\mu : C(\mathbb{Z}_p, R) \to R$. Its *Amice transform* is the power series
$$\mathcal{A}_\mu(X) = \sum_{n \ge 0}\mu\!\left(\binom{x}{n}\right)X^n \in R[[X]].$$

Formally $\mathcal{A}_\mu(X) = \int (1 + X)^x\,d\mu(x)$, since $(1 + X)^x = \sum_n\binom{x}{n}X^n$. The transform is $R$-linear in $\mu$, because each coefficient is.

**Theorem (Amice).** The Amice transform is a $\mathbb{Z}_p$-linear bijection from the measures on $\mathbb{Z}_p$ with values in $\mathbb{Z}_p$ to the power series ring $\mathbb{Z}_p[[X]]$.

*Proof.* Write $a_n(f) = \Delta^n f(0)$ for $f \in C(\mathbb{Z}_p, \mathbb{Z}_p)$. First a computation: $\Delta\binom{x}{n} = \binom{x+1}{n} - \binom{x}{n} = \binom{x}{n-1}$ for $n \ge 1$ by Pascal's rule, and $\Delta\binom{x}{0} = 0$. So $\Delta^m\binom{x}{n} = \binom{x}{n - m}$ for $m \le n$ and $0$ for $m > n$, and at $x = 0$ this gives $a_m\big(\binom{x}{n}\big) = 1$ if $m = n$ and $0$ otherwise.

Injectivity. Let $\mathcal{A}_\mu = 0$, so $\mu\big(\binom{x}{n}\big) = 0$ for all $n$. Let $f$ be continuous. By Mahler's theorem, $f = \sum_n a_n(f)\binom{x}{n}$ with convergence in the sup norm. The map $\mu$ is linear and continuous, so $\mu(f) = \sum_n a_n(f)\,\mu\big(\binom{x}{n}\big) = 0$. So $\mu = 0$.

Surjectivity. Let $F = \sum_n b_nX^n$ with $b_n \in \mathbb{Z}_p$. Put $\mu(f) = \sum_n a_n(f)\,b_n$. The terms have $|a_n(f)b_n| \le |a_n(f)|$, which tends to $0$ by the theorem on the Mahler coefficients, so the series converges in the complete ultrametric ring $\mathbb{Z}_p$. Each $a_n$ is linear in $f$, so $\mu$ is linear. The sup bound gives $|a_n(f)| \le \|f\|$, so $|\mu(f)| \le \|f\|$, and $\mu$ is continuous. Finally $\mu\big(\binom{x}{n}\big) = \sum_m a_m\big(\binom{x}{n}\big)b_m = b_n$ by the computation, so $\mathcal{A}_\mu = F$. $\square$

The inverse sends $X^n$ to the measure $f \mapsto \Delta^n f(0)$. The bound $|\mu(f)| \le \|f\|$ uses that the $b_n$ lie in $\mathbb{Z}_p$. For a general $R$ the transform is still injective, by the same argument, but its image is the set of bounded power series, which the library does not define yet.

::: mathlib
`AbstractMeasure.amiceTransformEquiv` · `Mathlib.NumberTheory.Padics.Measure.AmiceTransform`

The theorem is the linear equivalence `AbstractMeasure ℤ_[p] ℤ_[p] ℤ_[p] ≃ₗ[ℤ_[p]] PowerSeries ℤ_[p]`. Its inverse is `AbstractMeasure.invTransform`, with the formula of the proof in `AbstractMeasure.invTransform_apply`, and `AbstractMeasure.amiceTransform_invTransform` is the computation of the last step. Injectivity for a general normed $R$ is `AbstractMeasure.injective_amiceTransform`, which uses `AbstractMeasure.ext_mahler`. The coefficients are `AbstractMeasure.coeff_amiceTransformEquiv`.

<?decl AbstractMeasure.amiceTransformEquiv?>
:::

### Examples

**Example.** Let $u \in \mathbb{Z}_p$ with $|u| < 1$, and let $f(x) = (1 + u)^x$, the continuous character of Section 3. On $\mathbb{N}$, $\Delta f(x) = (1 + u)^{x+1} - (1 + u)^x = u(1 + u)^x$, so $\Delta^n f(0) = u^n$. Mahler's theorem gives
$$(1 + u)^x = \sum_{n \ge 0}u^n\binom{x}{n},$$
the binomial series. The coefficients $u^n$ tend to $0$ because $|u| < 1$. This explains the condition $r^n \to 0$ in the description of the continuous additive characters in Section 3.

**Counterexample.** Continuity on $\mathbb{Z}_p$ is a real condition, and smallness of the values is not enough. The function $f(n) = n!$ on $\mathbb{N}$ has $|n!| \to 0$ as $n \to \infty$ in the usual order. But it is not continuous for the $p$-adic distance on $\mathbb{N}$: $|(1 + p^t) - 1| = p^{-t}$ is small, while $|1!| = 1$ and $|(1 + p^t)!| \le p^{-1}$. So $f$ has no continuous extension to $\mathbb{Z}_p$, and by Exercise 8 its coefficients $\Delta^n f(0)$ do not tend to $0$.

**Example (Dirac measures).** Let $a \in \mathbb{Z}_p$ and let $\delta_a(f) = f(a)$. Then $\mathcal{A}_{\delta_a} = \sum_n\binom{a}{n}X^n$, the binomial series $(1 + X)^a$. For $a = 2$ this is $1 + 2X + X^2$. For $a = -1$, $\binom{-1}{n} = (-1)^n$, so $\mathcal{A}_{\delta_{-1}} = \sum_n(-1)^nX^n = (1 + X)^{-1}$ in $\mathbb{Z}_p[[X]]$.

**Example (A difference measure).** Let $\mu(f) = \Delta^2 f(0) = f(2) - 2f(1) + f(0)$, so $\mu = \delta_2 - 2\delta_1 + \delta_0$. By linearity and the last example, $\mathcal{A}_\mu = (1 + X)^2 - 2(1 + X) + 1 = X^2$. This agrees with the formula for the inverse: $X^2$ corresponds to $f \mapsto \Delta^2 f(0)$.

### The library around it

Section 3 describes the converse direction and the isometry. The Amice transform without the inverse is `AbstractMeasure.amiceTransform`: the $R$-linear map `AbstractMeasure ℤ_[p] R R →ₗ[R] PowerSeries R` for any commutative topological $\mathbb{Z}_p$-algebra $R$, with the coefficient formula `AbstractMeasure.coeff_amiceTransform`. The convergence lemma above is `PadicInt.hasSum_mahlerSeries`, and its values on $\mathbb{N}$ are `PadicInt.mahlerSeries_apply_nat`. The coefficients of a Mahler series are recovered by `PadicInt.fwdDiff_mahlerSeries`, which gives uniqueness. With `PadicInt.hasSum_mahler` this makes `PadicInt.mahlerEquiv E` a linear isometry from `C(ℤ_[p], E)` to the sequences that tend to $0$. The norm of a term is `PadicInt.norm_mahlerTerm`.

The finite difference calculus is in `Mathlib.Algebra.Group.ForwardDiff`. Besides the two formulas, it has `fwdDiff_iter_eq_factorial`, which says that $\Delta^n x^n = n!$, and the results on the differences of products and of polynomials.

### Exercises

1. (A) Compute $\Delta^n f(0)$ for $n \le 3$ when $f(x) = x^3$, and check that $x^3 = \binom{x}{1} + 6\binom{x}{2} + 6\binom{x}{3}$.
2. (A) Show that $\Delta\binom{x}{n} = \binom{x}{n-1}$ for $n \ge 1$, and deduce that $\Delta^k\binom{x}{n}$ at $x = 0$ is $1$ if $k = n$ and $0$ otherwise.
3. (B) Use Exercise 2 to show that the Mahler coefficients of a continuous function are unique: if $\sum_n a_n\binom{x}{n} = 0$ for all $x$ with $a_n \to 0$, then all $a_n = 0$.
4. (B) Show that $p$ divides $\binom{p^t}{k}$ for $0 < k < p^t$. Use the formula $k\binom{p^t}{k} = p^t\binom{p^t - 1}{k - 1}$ and compare the $p$-adic valuations of $k$ and $p^t$.
5. (B) Let $f$ be locally constant with period $p^t$, that is $f(x + p^t) = f(x)$ for all $x$. Use the one-step lemma with $s$ large to show that $\|\Delta^{n + kp^t}f(0)\| \le \|f\|/p^k$ for all $n, k$.
6. (B) Show that $\|f\| = \max_n\|\Delta^n f(0)\|$ for each continuous $f$. Use the sup bound for one inequality and the convergence lemma for the other.
7. (C) Let $f : \mathbb{Z}_p \to \mathbb{Z}_p$ be continuous. Show that $f$ is a uniform limit of polynomials with coefficients in $\mathbb{Q}_p$, and that in general the coefficients cannot be chosen in $\mathbb{Z}_p$. Take $f(x) = \binom{x}{p}$.
8. (C) Show that a function $f : \mathbb{N} \to \mathbb{Z}_p$ extends to a continuous function on $\mathbb{Z}_p$ if and only if $\Delta^n f(0) \to 0$.
9. (A) Find the measure whose Amice transform is $1 + X + X^2$, as a combination of Dirac measures. Hint: write the series in powers of $1 + X$.

### Notes and history

The proof in this section is the proof of the Mathlib file. It avoids the use of a basis of locally constant functions and works directly with the coefficients. The same argument gives an explicit rate: if $f$ satisfies the hypothesis of the decay lemma for $s$ and $t$, then all coefficients after the index $sp^t$ are at most $\|f\|/p^s$.

Mahler's theorem is the start of $p$-adic functional analysis. It shows that the functions $\binom{x}{n}$ form an orthonormal basis of the Banach space $C(\mathbb{Z}_p, \mathbb{Q}_p)$. The dual statement identifies the $p$-adic measures on $\mathbb{Z}_p$ with power series, the theorem of Amice at the end of the section. The algebra structure of this identification, with the convolution of measures, is in Section 3.

### Reference

<?reference?>
