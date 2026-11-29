---
title: Morera's theorem and Abel's limit theorem
kind: theory
modules:
  - Mathlib.Analysis.Complex.HasPrimitives
  - Mathlib.Analysis.Complex.AbelLimit
explains:
  E3: [Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn, Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzCone, Real.tendsto_tsum_powerSeries_nhdsWithin_lt]
families: []
requires: [V19.C01, V15.C05, V17.C07, V18.C08]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Morera's theorem and Abel's limit theorem

### Overview

This section proves two theorems that complete Sections 2 and 3. The first is Morera's theorem, the converse of the Cauchy-Goursat theorem. A continuous function on an open set whose integrals over the boundaries of all rectangles in the set vanish is holomorphic. With Goursat's theorem, this characterizes the holomorphic functions on an open set by their rectangle integrals. The proof combines the primitives of Section 2 with the analyticity of Section 3.

The second is Abel's limit theorem. A power series $\sum a_n z^n$ of radius at least $1$ need not converge at $z = 1$. If it converges there, with sum $l$, then $\sum a_n z^n \to l$ as $z \to 1$ inside a cone with vertex $1$. On the real line this says $\sum a_n x^n \to l$ as $x \to 1$ from below. The standard application evaluates sums such as $1 - 1/2 + 1/3 - \cdots = \log 2$.

The section uses Sections 2 and 3, the power series of $\log(1 + z)$ of Chapter 1, Section 5, and the real logarithm of Volume 15, Chapter 5.

### Definitions

Recall from Section 2 that $\eta(f; z, w)$ is the integral of $f$ over the boundary of the rectangle with opposite corners $z$ and $w$.

**Definition (Conservative function).** A function $f$ is *conservative* on a set $U \subseteq \mathbb{C}$ if $\eta(f; z, w) = 0$ for all $z, w$ such that the rectangle with corners $z$ and $w$ lies in $U$.

Goursat's theorem of Section 2 says that a holomorphic function on an open set is conservative there. The definition does not ask for continuity, so Morera's theorem asks for it separately. Two first properties are clear. A conservative function on $U$ is conservative on each subset of $U$. A linear combination of conservative functions is conservative, since $\eta$ is linear in $f$.

**Definition (Stolz set and Stolz cone).** For $M \in \mathbb{R}$, the *Stolz set* is
$$S_M = \{z \in \mathbb{C} : |z| < 1 \text{ and } |1 - z| < M(1 - |z|)\}.$$
For $s > 0$, the *Stolz cone* is
$$K_s = \{z \in \mathbb{C} : |\operatorname{Im} z| < s(1 - \operatorname{Re} z)\}.$$

The cone $K_s$ is the open sector with vertex $1$ that opens to the left, with half angle $\arctan s$. The Stolz set is the part of the unit disc where the distance to $1$ is comparable with the distance to the unit circle. Near $1$, it looks like a sector with vertex $1$, and it excludes the paths that approach $1$ tangent to the circle. For $M \le 1$, $S_M$ is empty, since $|1 - z| \ge 1 - |z|$. The open interval $(0, 1)$ lies in $S_M$ for every $M > 1$, since there $|1 - x| = 1 - |x|$.

### Theorems and proofs

**Theorem (Morera).** Let $U \subseteq \mathbb{C}$ be open and $f : U \to \mathbb{C}$. Then $f$ is holomorphic on $U$ if and only if $f$ is continuous on $U$ and conservative on $U$.

*Proof.* Let $f$ be holomorphic on $U$. Then $f$ is continuous on $U$. Let the rectangle $Q$ with corners $z$ and $w$ lie in $U$. Then $f$ is complex differentiable at every point of $Q$ and continuous on $Q$, so Goursat's theorem (Section 2) gives $\eta(f; z, w) = 0$.

Conversely, let $f$ be continuous and conservative on $U$, and let $c \in U$. Choose $r > 0$ with $D(c, r) \subseteq U$. The proof of the theorem on primitives on a disc in Section 2 uses only two facts: $\eta(f; \cdot, \cdot) = 0$ for rectangles in $D(c, r)$, and the continuity of $f$ at each point. Both hold here. So $F(w) = W(c, w; f)$ is a primitive of $f$ on $D(c, r)$: $F$ is holomorphic and $F' = f$. By the corollary of Section 3, the derivative of a holomorphic function on an open set is holomorphic. So $f = F'$ is holomorphic on $D(c, r)$, in particular at $c$. $\square$

::: mathlib
`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn` · `Mathlib.Analysis.Complex.HasPrimitives`

For `f : ℂ → E` with `E` a complex Banach space and `IsOpen U`, the statement is `IsConservativeOn f U ∧ ContinuousOn f U ↔ DifferentiableOn ℂ f U`. Mathlib defines `IsConservativeOn f U` with the wedge integrals of Section 2: `wedgeIntegral z w f = - wedgeIntegral w z f` whenever `Complex.Rectangle z w ⊆ U`. The step to a primitive is `Complex.IsConservativeOn.isExactOn_ball`, and `Complex.IsExactOn.differentiableOn` says that a function with local primitives is holomorphic.

<?decl Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn?>
:::

The proof of Abel's theorem has two lemmas. The first lemma compares the cone and the Stolz set near $1$.

**Lemma A (The cone near $1$).** Let $s > 0$, put $\varepsilon = 1/(1 + s^2)$ and $M = 2\sqrt{1 + s^2}$. If $z \in K_s$ and $|z - 1| < \varepsilon$, then $z \in S_M$.

*Proof.* Put $x = 1 - \operatorname{Re} z$ and $y = \operatorname{Im} z$. Then $0 \le |y| < sx$, so $x > 0$. Also $x \le |1 - z| < \varepsilon$. First,
$$|1 - z|^2 = x^2 + y^2 < (1 + s^2) x^2, \qquad \text{so} \qquad |1 - z| < \sqrt{1 + s^2}\, x.$$
Second, $|z|^2 = (1 - x)^2 + y^2 < 1 - 2x + (1 + s^2) x^2$. Since $x < \varepsilon$, $(1 + s^2) x^2 < x$, so $|z|^2 < 1 - x$. Now $(1 - x/2)^2 = 1 - x + x^2/4 \ge 1 - x$, and $1 - x/2 > 0$, so $|z| < 1 - x/2$. Hence $|z| < 1$ and $x < 2(1 - |z|)$. Together,
$$|1 - z| < \sqrt{1 + s^2}\, x < 2\sqrt{1 + s^2}\,(1 - |z|) = M(1 - |z|). \qquad \square$$

Let $(a_n)_{n \ge 0}$ be complex numbers with partial sums $s_n = a_0 + \cdots + a_{n-1}$, and let $s_n \to l$. The terms $a_n = s_{n+1} - s_n$ tend to $0$, so they are bounded, and the series $f(z) = \sum_n a_n z^n$ has radius at least $1$ (Volume 17, Chapter 7).

**Lemma B (Abel on a Stolz set).** Let $M \in \mathbb{R}$. Then $f(z) \to l$ as $z \to 1$ with $z \in S_M$.

*Proof.* If $M \le 1$, the set $S_M$ is empty and there is nothing to prove. Let $M > 1$ and $|z| < 1$. The sequence $(s_n)$ is bounded, so the series $\sum s_{n+1} z^n$ converges absolutely. Since $s_0 = 0$,
$$f(z) = \sum_{n \ge 0} (s_{n+1} - s_n) z^n = \sum_{n \ge 0} s_{n+1} z^n - z\sum_{n \ge 0} s_{n+1} z^n = (1 - z)\sum_{n \ge 0} s_{n+1} z^n.$$
Also $l = (1 - z)\sum_n l z^n$. Put $r_n = l - s_{n+1}$, so $r_n \to 0$ and
$$l - f(z) = (1 - z) \sum_{n \ge 0} r_n z^n.$$
Let $\varepsilon > 0$. Choose $N$ with $|r_n| \le \varepsilon/(2M)$ for $n \ge N$, and put $C = \sum_{n < N} |r_n|$. For $z \in S_M$,
$$|l - f(z)| \le |1 - z|\, C + |1 - z| \frac{\varepsilon}{2M} \sum_{n \ge N} |z|^n \le |1 - z|\, C + M(1 - |z|)\frac{\varepsilon}{2M} \cdot \frac{1}{1 - |z|} = |1 - z|\, C + \frac{\varepsilon}{2}.$$
If also $|1 - z| < \varepsilon/(2C + 1)$, then $|l - f(z)| < \varepsilon$. $\square$

**Theorem (Abel's limit theorem, cone form).** Let $\sum_n a_n$ converge to $l$, and let $s > 0$. Then $\sum_n a_n z^n \to l$ as $z \to 1$ with $z \in K_s$.

*Proof.* Let $\varepsilon > 0$, and let $M$ and $\varepsilon_0 = 1/(1 + s^2)$ be as in Lemma A. Lemma B gives $\delta > 0$ such that $|f(z) - l| < \varepsilon$ for $z \in S_M$ with $|z - 1| < \delta$. Let $z \in K_s$ with $|z - 1| < \min(\delta, \varepsilon_0)$. By Lemma A, $z \in S_M$, so $|f(z) - l| < \varepsilon$. $\square$

::: mathlib
`Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzCone` · `Mathlib.Analysis.Complex.AbelLimit`

For `f : ℕ → ℂ`, the hypothesis is `Tendsto (fun n ↦ ∑ i ∈ range n, f i) atTop (𝓝 l)`, the convergence of the partial sums $s_n$ as above. For `0 < s`, the conclusion is `Tendsto (fun z ↦ ∑' n, f n * z ^ n) (𝓝[stolzCone s] 1) (𝓝 l)`. Lemma B is `Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzSet`, and Lemma A is `Complex.nhdsWithin_stolzCone_le_nhdsWithin_stolzSet`, an inequality of filters. Mathlib takes the constant $M = 2\sqrt{1 + s^2} + 1$.

<?decl Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzCone?>
:::

**Theorem (Abel's limit theorem, real form).** Let $(a_n)$ be real numbers and let $\sum_n a_n$ converge to $l$. Then $\sum_n a_n x^n \to l$ as $x \to 1$ with $x < 1$.

*Proof.* Regard $a_n$ as complex numbers. For $0 < x < 1$, the point $x$ lies in $S_2$, as noted after the definition. Lemma B with $M = 2$ gives $\delta > 0$ with $|\sum a_n x^n - l| < \varepsilon$ for $x \in (0, 1)$ with $1 - x < \delta$. The series has real terms, so its complex sum is the real sum. For $x < 1$ close to $1$ also $x > 0$. $\square$

::: mathlib
`Real.tendsto_tsum_powerSeries_nhdsWithin_lt` · `Mathlib.Analysis.Complex.AbelLimit`

For `f : ℕ → ℝ`, the conclusion is `Tendsto (fun x ↦ ∑' n, f n * x ^ n) (𝓝[<] 1) (𝓝 l)`, where `𝓝[<] 1` is `nhdsWithin 1 (Set.Iio 1)`. Mathlib proves it from the complex theorem by the cast `ℝ → ℂ` and the real part.

<?decl Real.tendsto_tsum_powerSeries_nhdsWithin_lt?>
:::

### Examples

**Example.** Let $f_n$ be holomorphic on an open set $U$, and let $f_n \to f$ uniformly on each compact subset of $U$. Then $f$ is holomorphic on $U$. Indeed $f$ is continuous, as a locally uniform limit of continuous functions. For a rectangle $Q \subseteq U$, the boundary $\partial Q$ is compact, so $\eta(f_n; Q) \to \eta(f; Q)$, and each $\eta(f_n; Q)$ is $0$ by Goursat. So $f$ is conservative on $U$, and Morera's theorem applies. Chapter 3 returns to this theorem of Weierstrass.

**Counterexample.** The function $f(z) = \bar z$ is continuous on $\mathbb{C}$, but it is not conservative: Section 2 computed $\eta(\bar z; 0, 1 + i) = 2i$. By Morera it is not holomorphic, in agreement with the Cauchy-Riemann equations of Section 1.

**Example.** The series $\sum_{n \ge 1} (-1)^{n+1}/n$ converges: the partial sums of even length increase, those of odd length decrease, and two consecutive partial sums differ by a term that tends to $0$. Its sum is $\log 2$. For $0 < x < 1$, Chapter 1, Section 5 gives $\sum_{n \ge 1} (-1)^{n+1} x^n/n = \log(1 + x)$, and the principal logarithm of the real number $1 + x > 0$ is its real logarithm. By the real form of Abel's theorem, the left side tends to the sum of the series as $x \to 1$ from below. The real logarithm is continuous at $2$ (Volume 15, Chapter 5), so the right side tends to $\log 2$.

**Example.** Let $\sum a_n = A$, $\sum b_n = B$, and let $c_n = \sum_{k=0}^n a_k b_{n-k}$. If $\sum c_n$ converges to $C$, then $C = AB$. Indeed, for $0 < x < 1$ the series $\sum a_n x^n$ and $\sum b_n x^n$ converge absolutely, so their Cauchy product is $\sum c_n x^n$. Let $x \to 1$ from below, and apply the real or complex form of Abel's theorem to each of the three series.

**Counterexample.** The converse of Abel's theorem is false. Let $a_n = (-1)^n$. The partial sums are $1, 0, 1, 0, \dots$, so $\sum a_n$ diverges. But $\sum (-1)^n x^n = 1/(1 + x) \to 1/2$ as $x \to 1$ from below. So the limit of the power series can exist when the series does not converge.

### The library around it

The module `Mathlib.Analysis.Complex.HasPrimitives` builds primitives from wedge integrals. `Complex.wedgeIntegral z w f` integrates along the horizontal segment from `z` and then the vertical segment to `w`. `Complex.IsConservativeOn f U` asks that the wedge integrals in both directions cancel on each rectangle in `U`, and `Complex.IsExactOn f U` asks for a primitive: some `g` with `HasDerivAt g (f z) z` for every `z ∈ U`. The chain of Section 2 and of this section is `DifferentiableOn.isConservativeOn`, then `Complex.IsConservativeOn.isExactOn_ball`, then `Complex.IsExactOn.differentiableOn`.

The module `Mathlib.Analysis.Complex.AbelLimit` defines `Complex.stolzSet M = {z | ‖z‖ < 1 ∧ ‖1 - z‖ < M * (1 - ‖z‖)}` and `Complex.stolzCone s = {z | |z.im| < s * (1 - z.re)}`. All three forms of the theorem state the convergence of the series by the partial sums over `Finset.range n`, not by `HasSum`. For a summable family, `HasSum.tendsto_sum_nat` gives this form.

A common error is to use `𝓝[<] 1` for a complex variable. The real form needs `f : ℕ → ℝ`; for complex coefficients on the real segment, use the cone form, since $(0, 1) \subseteq K_s$ for every $s > 0$.

### Exercises

1. (A) Show that $(0, 1) \subseteq K_s$ for every $s > 0$, and that $(0, 1) \subseteq S_M$ for every $M > 1$.
2. (A) Given that $\arctan x = \sum_{n \ge 0} (-1)^n x^{2n+1}/(2n+1)$ for $|x| < 1$, show that $1 - 1/3 + 1/5 - 1/7 + \cdots = \pi/4$.
3. (B) Show that $\sum_{n \ge 0} (-1)^n (n + 1)$ diverges, and that $\sum_{n \ge 0} (-1)^n (n+1) x^n \to 1/4$ as $x \to 1$ from below.
4. (B) Let $U$ be open, $L \subseteq \mathbb{C}$ a horizontal line, and $f$ continuous on $U$ and holomorphic on $U \setminus L$. Show that $f$ is conservative on $U$, and deduce from Morera's theorem that $f$ is holomorphic on $U$. Hint: cut a rectangle that meets $L$ along $L$, and shrink the parts toward $L$.
5. (B) Let $g$ be continuous on $[0, 1]$. Show that $F(z) = \int_0^1 g(t) e^{tz}\,dt$ is entire. Hint: show that $F$ is continuous, and use Fubini's theorem (Volume 18, Chapter 6) to show that $F$ is conservative on $\mathbb{C}$.
6. (B) Show that $\sum_{n \ge 1} (-1)^{n+1} z^n/n \to \log 2$ as $z \to 1$ inside $K_1$.
7. (C) Let $a_n = o(1/n)$, and let $\sum a_n x^n \to l$ as $x \to 1$ from below. Show that $\sum a_n$ converges to $l$. Hint: compare $s_{N+1}$ with $\sum a_n x^n$ at $x = 1 - 1/N$.

### Notes and history

Morera's theorem carries the name of Giacinto Morera. Abel's limit theorem carries the name of Niels Henrik Abel, and the Stolz sets the name of Otto Stolz. Exercise 7 is the first theorem of Tauber, and theorems that give the converse of Abel's theorem under an extra hypothesis are called Tauberian theorems.

### Reference

<?reference?>
