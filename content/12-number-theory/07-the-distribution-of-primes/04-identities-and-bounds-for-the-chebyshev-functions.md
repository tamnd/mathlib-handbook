---
title: Identities and bounds for the Chebyshev functions
kind: theory
modules:
  - Mathlib.NumberTheory.PrimeCounting
  - Mathlib.NumberTheory.Chebyshev
  - Mathlib.NumberTheory.LSeries.WienerIkehara
  - Mathlib.NumberTheory.LSeries.WeakPNT
explains:
  E3: []
  E2: [Nat.primesBelow, Nat.monotone_primeCounting, Nat.monotone_primeCounting', Nat.primeCounting'_add_le, Chebyshev.psi_eq_sum_theta, Chebyshev.psi_eq_theta_add_sum_theta, Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi, Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi, Chebyshev.psi_sub_theta_le_mul_sqrt, Chebyshev.psi_le_const_mul_self, Chebyshev.theta_ge, Chebyshev.primeCounting_eq_theta_div_log_add_integral, Chebyshev.eventually_primeCounting_le, Chebyshev.tendsto_psi_div_atTop, Nat.isEquivalent_log_lcmUpto_id, Nat.isEquivalent_log_primorial_id, Nat.eventually_exists_prime_mem_Ioc_sub, WienerIkehara.tendsto_sum_range_div, WienerIkehara.tendsto_sum_div_smooth, WienerIkehara.tendsto_sum_div_smooth_real]
  E1: auto
lower:
  Nat.primesBelow: "the finite set of primes p < n behind Nat.primeCounting', which is its card"
  Nat.monotone_primeCounting: "the API of the definition Nat.primeCounting: it is monotone"
  Nat.monotone_primeCounting': "the API of the definition Nat.primeCounting': it is monotone"
  Nat.primeCounting'_add_le: "an elementary upper bound for the primes in an interval, a variant of Nat.primeCounting_add_le for primes p < n"
  Chebyshev.psi_eq_sum_theta: "a technical identity behind the bounds on psi - theta, such as Chebyshev.psi_sub_theta_le_mul_sqrt"
  Chebyshev.psi_eq_theta_add_sum_theta: "the form of Chebyshev.psi_eq_sum_theta with the term theta(x) split off, for x >= 2"
  Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi: "an explicit upper bound for psi - theta, a sharper form of Chebyshev.psi_sub_theta_le"
  Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi: "the lower bound that goes with Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi"
  Chebyshev.psi_sub_theta_le_mul_sqrt: "a corollary of Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi and Chebyshev.psi_le_const_mul_self"
  Chebyshev.psi_le_const_mul_self: "the upper Chebyshev bound for psi, a consequence of Chebyshev.theta_le_log4_mul_x and Chebyshev.psi_sub_theta_le"
  Chebyshev.theta_ge: "the lower Chebyshev bound for theta, a consequence of Chebyshev.psi_ge and Chebyshev.psi_sub_theta_le"
  Chebyshev.primeCounting_eq_theta_div_log_add_integral: "the partial summation formula that turns bounds on theta into bounds on Nat.primeCounting"
  Chebyshev.eventually_primeCounting_le: "an asymptotic form of the upper bound Chebyshev.pi_le_log4_mul_div"
  Chebyshev.tendsto_psi_div_atTop: "the form of Chebyshev.isEquivalent_psi_id as a limit of a quotient"
  Nat.isEquivalent_log_lcmUpto_id: "the form of Chebyshev.isEquivalent_psi_id on natural numbers, through Chebyshev.psi_eq_log_lcmUpto"
  Nat.isEquivalent_log_primorial_id: "the form of Chebyshev.isEquivalent_theta_id on natural numbers, through Chebyshev.theta_eq_log_primorial"
  Nat.eventually_exists_prime_mem_Ioc_sub: "the variant of Nat.eventually_exists_prime_mem_Ioc with the interval to the left of x"
  WienerIkehara.tendsto_sum_range_div: "the variant of WienerIkehara.tendsto_sum_div with the sum over n < N for natural N"
  WienerIkehara.tendsto_sum_div_smooth: "the smooth form of WienerIkehara.tendsto_sum_div, a step of its proof"
  WienerIkehara.tendsto_sum_div_smooth_real: "the form of WienerIkehara.tendsto_sum_div_smooth for a real cutoff function"
requires: [V12.C01, V12.C02, V12.C06, V15.C05, V15.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Identities and bounds for the Chebyshev functions

### Overview

Section 2 proved the theorem of Chebyshev and the prime number theorem. This section collects the supporting results around them. They fall into five groups.

The first group is about the counting functions $\pi$ and $\pi'$: they are monotone, and an elementary sieve bounds the number of primes in an interval. The second group expresses $\psi$ through $\theta$. The identity $\psi(x) = \sum_{k \ge 1}\theta(x^{1/k})$ is the source of all bounds on the difference $\psi - \theta$, and the inequalities of Costa Pereira give a sharp form of these bounds. The third group gives the Chebyshev bounds for $\psi$ and $\theta$ in both directions, and the partial summation formula that turns a bound on $\theta$ into a bound on $\pi$. The fourth group restates the prime number theorem for $\psi$, for the least common multiple $L(n)$, for the primorial, and for primes in intervals to the left of $x$. The fifth group is the theorem of Wiener and Ikehara in its other forms. The smooth form is the core of the Fourier analytic proof, and the form with indicator functions follows from it.

The proofs are short, since each result is a step or a variant of a theorem of Section 2.

### Definitions

**Definition (Primes below $n$).** For $n \in \mathbb{N}$, $P(n)$ is the finite set of the primes $p < n$. So $\pi'(n) = \# P(n)$, and the set of primes $p \le n$ is $P(n + 1)$.

The set $P(n)$ is the index set of finite products and sums over primes. For example, the primorial is a product over $P(n + 1)$, and $\theta(n)$ is a sum over the same set.

::: mathlib
`Nat.primesBelow` · `Mathlib.NumberTheory.PrimeCounting`

`Nat.primesBelow n = {p ∈ Finset.range n | p.Prime}`, a `Finset ℕ`. The set of primes `p ≤ n` is `Nat.primesLE n = primesBelow (n + 1)`. The link with the counting function is `Nat.primesBelow_card_eq_primeCounting'`, and `Nat.primesBelow_succ` adds the element $n$ when $n$ is prime.

<?decl Nat.primesBelow?>
:::

### Theorems and proofs

**Proposition (Monotonicity).** The functions $\pi$ and $\pi'$ are monotone on $\mathbb{N}$.

*Proof.* For $m \le n$, each prime $p < m$ also satisfies $p < n$, so $P(m) \subseteq P(n)$ and $\pi'(m) \le \pi'(n)$. Since $\pi(n) = \pi'(n + 1)$, the function $\pi$ is monotone too. $\square$

::: mathlib
`Nat.monotone_primeCounting`, `Nat.monotone_primeCounting'` · `Mathlib.NumberTheory.PrimeCounting`

Both are statements `Monotone Nat.primeCounting` and `Monotone Nat.primeCounting'`. Mathlib defines `Nat.primeCounting'` as `Nat.count Nat.Prime`, so the second is an instance of `Nat.count_monotone`.

<?decl Nat.monotone_primeCounting?>
<?decl Nat.monotone_primeCounting'?>
:::

**Proposition (Primes in an interval).** Let $0 < a < k$ and $n \in \mathbb{N}$. Then
$$\pi'(k + n) \le \pi'(k) + \varphi(a)\left(\left\lfloor\frac na\right\rfloor + 1\right).$$

*Proof.* The difference $\pi'(k + n) - \pi'(k)$ counts the primes $p$ with $k \le p < k + n$. Such a prime is coprime to $a$: a prime factor common to $p$ and $a$ is $p$ itself, and then $p \mid a$ gives $p \le a < k$. Cut the interval $[k, k + n)$ into $\lfloor n/a\rfloor + 1$ blocks of at most $a$ consecutive integers. Each block contains at most $\varphi(a)$ integers coprime to $a$, one for each unit residue class mod $a$. $\square$

::: mathlib
`Nat.primeCounting'_add_le` · `Mathlib.NumberTheory.PrimeCounting`

`a ≠ 0 → a < k → ∀ n, π' (k + n) ≤ π' k + a.totient * (n / a + 1)`, with the division `n / a` in `ℕ`. The form for `π` is `Nat.primeCounting_add_le`, with the hypothesis `a ≤ k`. With $a$ a primorial, the bound shows $\pi(x) = o(x)$, since $\varphi(a)/a = \prod_{p \mid a}(1 - 1/p)$ tends to $0$.

<?decl Nat.primeCounting'_add_le?>
:::

**Proposition (ψ through θ).** For real $x \ge 0$, let $K = \lfloor\log x/\log 2\rfloor$. Then
$$\psi(x) = \sum_{k = 1}^{K}\theta(x^{1/k}).$$
For $x \ge 2$ this is $\psi(x) = \theta(x) + \sum_{k = 2}^{K}\theta(x^{1/k})$.

*Proof.* By definition, $\psi(x)$ is the sum of $\log p$ over the pairs $(p, k)$ with $p$ prime, $k \ge 1$ and $p^k \le x$. Group the pairs by $k$. The condition $p^k \le x$ is $p \le x^{1/k}$, so the pairs with a fixed $k$ give $\theta(x^{1/k})$. A prime power $p^k \le x$ has $2^k \le p^k \le x$, so $k \le K$. For $x \ge 2$, $K \ge 1$ and the term $k = 1$ is $\theta(x)$. $\square$

::: mathlib
`Chebyshev.psi_eq_sum_theta`, `Chebyshev.psi_eq_theta_add_sum_theta` · `Mathlib.NumberTheory.Chebyshev`

`0 ≤ x → ψ x = ∑ n ∈ Icc 1 ⌊log x / log 2⌋₊, θ (x ^ (1 / n))`, and the form with `θ x + ∑ n ∈ Icc 2 ⌊log x / log 2⌋₊, ...` for `2 ≤ x`. The variant `Chebyshev.psi_eq_sum_theta'` allows any upper bound $N \ge K$ of the sum, since the extra terms are $0$.

<?decl Chebyshev.psi_eq_sum_theta?>
<?decl Chebyshev.psi_eq_theta_add_sum_theta?>
:::

**Theorem (Costa Pereira inequalities).** For real $x \ge 0$,
$$\psi(x^{1/2}) + \psi(x^{1/3}) + \psi(x^{1/7}) \le \psi(x) - \theta(x) \le \psi(x^{1/2}) + \psi(x^{1/3}) + \psi(x^{1/5}).$$

*Proof.* Write $b(n) = \theta(x^{1/n})$ for $n \ge 1$. Since $\theta$ is monotone, $b$ is decreasing, and $b(n) = 0$ for large $n$. By the proposition, $\psi(x^{1/m}) = \sum_{j \ge 1}b(mj)$ for each $m \ge 1$, and $\psi(x) - \theta(x) = \sum_{n \ge 2}b(n)$. Sort the indices $n \ge 2$ by their residue mod $6$. The multiples of $2$ or $3$ give $\sum_j b(2j) + \sum_j b(3j) - \sum_j b(6j)$, by inclusion and exclusion. The other indices are $6j \pm 1$ with $j \ge 1$. So
$$\psi(x) - \theta(x) = \psi(x^{1/2}) + \psi(x^{1/3}) + \sum_{j \ge 1}c(j), \qquad c(j) = b(6j - 1) - b(6j) + b(6j + 1).$$
Since $b$ is decreasing, $b(6j + 1) \le b(6j)$, so $c(j) \le b(6j - 1) \le b(5j)$. Also $b(6j) \le b(6j - 1)$, so $c(j) \ge b(6j + 1) \ge b(7j)$. Sum over $j$: $\psi(x^{1/7}) \le \sum_j c(j) \le \psi(x^{1/5})$. $\square$

::: mathlib
`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`, `Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi` · `Mathlib.NumberTheory.Chebyshev`

The upper bound holds for all real `x`: for `x ≤ 0` the left side is $0$ and the right side is a sum of values of `ψ`, which are nonnegative. The lower bound has the hypothesis `0 ≤ x`. Mathlib writes the roots as `x ^ (2 : ℝ)⁻¹`.

<?decl Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi?>
<?decl Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi?>
:::

**Proposition (Linear Chebyshev bound for ψ).** For real $x \ge 0$, $\psi(x) \le (\log 4 + 4)\,x$.

*Proof.* For $x < 1$, $\psi(x) = 0$. For $x \ge 1$, Section 2 gives $\theta(x) \le x\log 4$ and $\psi(x) - \theta(x) \le 2\sqrt x\log x$. The inequality $\log y \le y - 1$ with $y = \sqrt x$ gives $\log x = 2\log\sqrt x \le 2\sqrt x$. So $2\sqrt x\log x \le 4x$, and $\psi(x) \le x\log 4 + 4x$. $\square$

::: mathlib
`Chebyshev.psi_le_const_mul_self` · `Mathlib.NumberTheory.Chebyshev`

`0 ≤ x → ψ x ≤ (log 4 + 4) * x`. The sharper `Chebyshev.psi_le` keeps the main term: `1 ≤ x → ψ x ≤ log 4 * x + 2 * √x * log x`. The form for the sums of `Λ` over `range N` is `Chebyshev.sum_range_vonMangoldt_le`, the bound that the theorem of Wiener and Ikehara needs.

<?decl Chebyshev.psi_le_const_mul_self?>
:::

**Corollary (Size of $\psi - \theta$).** There is a constant $C$ with $\psi(x) - \theta(x) \le C\sqrt x$ for all real $x$.

*Proof.* For $x \le 1$ both functions are $0$. For $x > 1$, apply the upper Costa Pereira inequality and the linear bound to each of $x^{1/2}$, $x^{1/3}$ and $x^{1/5}$. Each of these roots is at most $\sqrt x$, so $\psi(x) - \theta(x) \le 3(\log 4 + 4)\sqrt x$. $\square$

::: mathlib
`Chebyshev.psi_sub_theta_le_mul_sqrt` · `Mathlib.NumberTheory.Chebyshev`

`∃ C, ∀ x, ψ x - θ x ≤ C * √x`. The proof takes `C = (log 4 + 4) * 3`. The asymptotic forms are `Chebyshev.isBigO_psi_sub_theta_sqrt` and `Chebyshev.isLittleO_psi_sub_theta_id`. The bound removes the factor $\log x$ of `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`.

<?decl Chebyshev.psi_sub_theta_le_mul_sqrt?>
:::

**Proposition (Lower Chebyshev bound for θ).** For $n \in \mathbb{N}$, $\theta(n) \ge n\log 2 - \log(n + 1) - 2\sqrt n\log n$.

*Proof.* For $n = 0$ both sides are $0$. For $n \ge 1$, Section 2 gives $\psi(n) \ge n\log 2 - \log(n + 1)$ and $\psi(n) - \theta(n) \le 2\sqrt n\log n$. Subtract the second inequality from the first. $\square$

::: mathlib
`Chebyshev.theta_ge` · `Mathlib.NumberTheory.Chebyshev`

`n * log 2 - log (n + 1) - 2 * √n * log n ≤ θ n` for `n : ℕ`. The form for real `x ≥ 1` is `Chebyshev.theta_ge'`, with `(x - 1) * log 2 - log (x + 2)` as the main term.

<?decl Chebyshev.theta_ge?>
:::

**Proposition (π through θ).** For real $x \ge 2$,
$$\pi(x) = \frac{\theta(x)}{\log x} + \int_2^x\frac{\theta(t)}{t\log^2 t}\,dt.$$

*Proof.* The derivative of $-1/\log t$ is $1/(t\log^2 t)$. So for a prime $p \le x$,
$$\frac{1}{\log p} = \frac{1}{\log x} + \int_p^x\frac{dt}{t\log^2 t}.$$
Multiply by $\log p$ and add over the primes $p \le x$. The left side gives $\pi(x)$, and the first term on the right gives $\theta(x)/\log x$. In the second term, exchange the finite sum and the integral: for $t \in [2, x]$, the primes with $p \le t$ contribute $\sum_{p \le t}\log p = \theta(t)$. $\square$

::: mathlib
`Chebyshev.primeCounting_eq_theta_div_log_add_integral` · `Mathlib.NumberTheory.Chebyshev`

`2 ≤ x → π ⌊x⌋₊ = θ x / log x + ∫ t in 2..x, θ t / (t * log t ^ 2)`. The proof in Mathlib uses Abel summation from `Mathlib.NumberTheory.AbelSummation`. The inverse formula is `Chebyshev.theta_eq_primeCounting_mul_log_sub_integral` of Section 2.

<?decl Chebyshev.primeCounting_eq_theta_div_log_add_integral?>
:::

**Corollary (Asymptotic upper bound for π).** For each $\varepsilon > 0$ and all large $x$, $\pi(x) \le (\log 4 + \varepsilon)\,x/\log x$.

*Proof.* By the proposition and $\theta(t) \le t\log 4$, $\pi(x) \le x\log 4/\log x + \log 4\int_2^x dt/\log^2 t$. Split the integral at $\sqrt x$. On $[2, \sqrt x]$ the integrand is at most $1/\log^2 2$, so this part is at most $\sqrt x/\log^2 2$. On $[\sqrt x, x]$ the integrand is at most $1/\log^2\sqrt x = 4/\log^2 x$, so this part is at most $4x/\log^2 x$. Both parts are $o(x/\log x)$. $\square$

::: mathlib
`Chebyshev.eventually_primeCounting_le` · `Mathlib.NumberTheory.Chebyshev`

`0 < ε → ∀ᶠ x in atTop, π ⌊x⌋₊ ≤ (log 4 + ε) * x / log x`. The estimate of the integral is `Chebyshev.integral_theta_div_log_sq_isLittleO`, and the full error term is `Chebyshev.primeCounting_sub_theta_div_log_isBigO`, of order $x/\log^2 x$.

<?decl Chebyshev.eventually_primeCounting_le?>
:::

**Corollary (Other forms of the prime number theorem).** As $x \to \infty$ and $n \to \infty$:

1. $\psi(x)/x \to 1$;
2. $\log L(n) \sim n$, with $L(n) = \operatorname{lcm}(1, \dots, n)$;
3. $\log(n\#) \sim n$;
4. for each $\varepsilon > 0$ and all large $x$, there is a prime in $((1 - \varepsilon)x, x]$.

*Proof.* (1) Section 2 proves $\psi(x) \sim x$. Since $x \ne 0$ for large $x$, this is the limit $\psi(x)/x \to 1$. It is also the case $q = 1$ of the theorem for $\Lambda$ in a progression of Section 3, since every $n$ satisfies $n \equiv 0 \pmod 1$ and $\varphi(1) = 1$.

(2) By Section 2, $\log L(n) = \psi(n)$. Restrict (1) to the natural numbers.

(3) By Section 2, $\log(n\#) = \theta(n)$. Restrict $\theta(x) \sim x$ to the natural numbers.

(4) For $\varepsilon \ge 1$ and $x \ge 2$, the prime $2$ is in the interval. For $0 < \varepsilon < 1$, $\theta(x) - \theta((1 - \varepsilon)x) = x - (1 - \varepsilon)x + o(x) = \varepsilon x + o(x)$, which is positive for large $x$. A positive difference $\theta(x) - \theta(y)$ needs a prime in $(y, x]$. $\square$

::: mathlib
`Chebyshev.tendsto_psi_div_atTop`, `Nat.isEquivalent_log_lcmUpto_id`, `Nat.isEquivalent_log_primorial_id`, `Nat.eventually_exists_prime_mem_Ioc_sub` · `Mathlib.NumberTheory.LSeries.WeakPNT`

The four statements are `Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1)`, `(fun n ↦ log (lcmUpto n)) ~[atTop] (↑·)`, `(fun n ↦ log (primorial n)) ~[atTop] (↑·)` and `0 < ε → ∀ᶠ x in atTop, ∃ p, p.Prime ∧ (p : ℝ) ∈ Set.Ioc ((1 - ε) * x) x`. The forms with limits of quotients are `Nat.tendsto_log_lcmUpto_div_atTop` and `Nat.tendsto_log_primorial_div_atTop`. The step from $\theta$ to a prime is `Chebyshev.exists_prime_of_theta_lt`.

<?decl Chebyshev.tendsto_psi_div_atTop?>
<?decl Nat.isEquivalent_log_lcmUpto_id?>
<?decl Nat.isEquivalent_log_primorial_id?>
<?decl Nat.eventually_exists_prime_mem_Ioc_sub?>
:::

**Theorem (Wiener and Ikehara, other forms).** Let $f$, $C$, $A$ and $G$ satisfy the hypotheses of the theorem of Wiener and Ikehara of Section 2. Then:

1. $\frac1N\sum_{n < N}f(n) \to A$ as $N \to \infty$ through the natural numbers;
2. for each smooth function $\phi : \mathbb{R} \to \mathbb{C}$ with compact support in $(0, \infty)$,
$$\frac1x\sum_{n \ge 1}f(n)\,\phi\!\left(\frac nx\right) \to A\int_0^\infty\phi(y)\,dy \qquad (x \to \infty);$$
3. the same limit holds for each smooth real function $\phi$ with compact support in $(0, \infty)$.

*Proof idea.* Form (2) is the core of the proof. Write $\phi$ through its Fourier transform. The sum over $n$ becomes an integral of the L-series of $f$ on the line $\operatorname{Re}s = \sigma > 1$, and the main term $A\int\phi$ comes from the pole $A/(s - 1)$. What remains is an integral of $G$ against a Fourier transform. Let $\sigma \to 1$: the continuity of $G$ on $\operatorname{Re}s \ge 1$ allows the limit, and the lemma of Riemann and Lebesgue shows that the integral tends to $0$ as $x \to \infty$. Form (3) is form (2) for the real valued $\phi$, after taking real parts. For the indicator of an interval, choose smooth functions $\phi_- \le \mathbf{1}_{[b, c]}$ and $\mathbf{1}_{[b, c]} \le \phi_+$ with integrals close to $c - b$. Since $f \ge 0$, the sums for $\phi_-$ and $\phi_+$ bound the sum for the indicator from below and from above. This gives the theorem of Section 2. Form (1) follows from it with $x = N - 1$, since $(N - 1)/N \to 1$. A reference for the full argument is Korevaar, *Tauberian Theory*, Chapter III. $\square$

::: mathlib
`WienerIkehara.tendsto_sum_range_div`, `WienerIkehara.tendsto_sum_div_smooth`, `WienerIkehara.tendsto_sum_div_smooth_real` · `Mathlib.NumberTheory.LSeries.WienerIkehara`

The three have the hypotheses of `WienerIkehara.tendsto_sum_div`. The conclusions are `Tendsto (fun N ↦ (∑ i ∈ range N, f i) / N) atTop (𝓝 A)` and `Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, ψ y))`, with `ContDiff ℝ ∞ ψ`, `HasCompactSupport ψ` and `tsupport ψ ⊆ Ioi 0`. In the real form the cutoff is `Ψ : ℝ → ℝ`. Mathlib proves the indicator forms with the bounds of form (2) and a smooth form of the lemma of Urysohn. The classical theorem needs only the convergence of the L-series for $\operatorname{Re}s > 1$, and not the bound $\sum_{n<N}f(n) \le CN$. Mathlib assumes the bound because it makes the proof simpler.

<?decl WienerIkehara.tendsto_sum_range_div?>
<?decl WienerIkehara.tendsto_sum_div_smooth?>
:::

### Examples

**Example (ψ(100) through θ).** For $x = 100$, $K = \lfloor\log 100/\log 2\rfloor = \lfloor 6.64\rfloor = 6$. The roots are $100^{1/2} = 10$, $100^{1/3} = 4.64$, $100^{1/4} = 3.16$, $100^{1/5} = 2.51$ and $100^{1/6} = 2.15$. So
$$\psi(100) - \theta(100) = \log 210 + \log 6 + \log 6 + \log 2 + \log 2 = 5.347 + 1.792 + 1.792 + 0.693 + 0.693 = 10.317,$$
which agrees with the value $94.0 - 83.7$ of Section 2.

**Example (Costa Pereira at $x = 100$).** The values are $\psi(10) = \log 2520 = 7.832$, $\psi(4.64) = \psi(4) = \log 12 = 2.485$, $\psi(2.51) = \log 2 = 0.693$ and $\psi(100^{1/7}) = \psi(1.93) = 0$. The upper bound is $7.832 + 2.485 + 0.693 = 11.010$, and the lower bound is $7.832 + 2.485 + 0 = 10.317$. The true value $10.317$ is equal to the lower bound here. In the proof, $c(1) = b(5) - b(6) + b(7) = \log 2 - \log 2 + 0 = 0$, and $c(j) = 0$ for $j \ge 2$.

**Example (The partial summation formula at $x = 10$).** The function $\theta$ is constant between primes: it is $\log 2$ on $[2, 3)$, $\log 6$ on $[3, 5)$, $\log 30$ on $[5, 7)$ and $\log 210$ on $[7, 10]$. On an interval $[a, b]$ where $\theta = c$, the integral is $c\,(1/\log a - 1/\log b)$. The four pieces are $0.369$, $0.518$, $0.365$ and $0.426$, with sum $1.678$. Also $\theta(10)/\log 10 = 5.347/2.303 = 2.322$. The total is $4.000$, and indeed $\pi(10) = 4$.

**Example (Primes in an interval).** Take $a = 6$, $k = 7$ and $n = 30$. The bound gives $\pi'(37) \le \pi'(7) + \varphi(6)(5 + 1) = 3 + 12 = 15$. The true value is $\pi'(37) = 11$, from the primes $2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31$. The bound counts the numbers $6j \pm 1$ in $[7, 37)$, and $25$ and $35$ are among them.

**Example (The lcm of $1, \dots, n$).** $L(10) = 2520$ and $\log L(10)/10 = 0.78$. $\log L(100)/100 = 0.94$. The ratio tends to $1$ by the corollary, so $L(n) = e^{n + o(n)}$.

### The library around it

The file `Mathlib.NumberTheory.Chebyshev` also has `Chebyshev.sum_PrimePow_eq_sum_sum`, the general form of the identity for $\psi$ through $\theta$ for any function on prime powers. The monotonicity of $\theta$ and $\psi$ is `Chebyshev.theta_mono` and `Chebyshev.psi_mono`.

Common errors of a learner:

- In `Chebyshev.psi_eq_sum_theta` the exponent is `1 / n` with `n` cast to `ℝ`. With `n : ℕ`, `1 / n` is `0` for `n ≥ 2`.
- `Nat.primesBelow n` excludes `n`. For the primes `≤ n`, use `Nat.primesLE n`.
- The smooth forms of the theorem of Wiener and Ikehara use `tsum`, not a finite sum. The sum is finite in effect, since the cutoff has compact support.

### Exercises

1. (A) Check the bound on primes in an interval for $a = 2$, $k = 3$ and $n = 20$.
2. (A) Compute $\psi(64) - \theta(64)$ with the identity for $\psi$ through $\theta$, and compare it with the Costa Pereira bounds.
3. (A) Show that $\theta(n) \ge n/2$ for all large $n$, from the lower Chebyshev bound for $\theta$.
4. (B) Prove the weaker inequality $\psi(x) - \theta(x) \ge \psi(\sqrt x)$ for $x \ge 0$ directly from the identity for $\psi$ through $\theta$.
5. (B) Deduce from the bound on primes in an interval that $\pi(x) = o(x)$, using the divergence of $\sum_p 1/p$ of Section 1.
6. (B) Show that $\pi(x) \le 1.39\,x/\log x$ for all large $x$.
7. (B) Show from the corollary on other forms that $L(n) \ge 2.7^n$ for all large $n$.
8. (C) Let $f \ge 0$ with $\frac1x\sum_{n \le x}f(n) \to A$. Show that $\frac1x\sum_n f(n)\phi(n/x) \to A\int_0^\infty\phi$ for each continuous $\phi$ with compact support in $(0, \infty)$. This is the converse of the last step of the proof of Wiener and Ikehara.

### Notes and history

The inequalities for $\psi - \theta$ with the exponents $2, 3, 5$ and $2, 3, 7$ carry the name of Costa Pereira. They are used in explicit estimates of the distribution of primes. The theorem of Wiener and Ikehara is the model of a Tauberian theorem: an analytic property of a generating function gives the asymptotic behaviour of the coefficients, under a sign condition. Korevaar, *Tauberian Theory*, Chapter III, gives the proof by Fourier analysis, and Apostol, *Introduction to Analytic Number Theory*, Chapter 4, gives the elementary identities of this section.

### Reference

<?reference?>
