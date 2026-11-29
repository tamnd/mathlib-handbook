---
title: Taylor's formula along a segment
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Taylor
  - Mathlib.Analysis.Calculus.TaylorIntegral
explains:
  E3: [taylorWithinEval, map_add_eq_sum_add_integral_iteratedFDeriv, taylor_mean_remainder_lagrange, taylor_mean_remainder_cauchy, taylor_integral_remainder_of_absolutelyContinuous]
  E2: [taylor_mean_remainder_bound, taylor_integral_remainder, ContDiffAt.deriv_fderiv_add_smul, DifferentiableAt.deriv_comp_add_smul, taylor_isLittleO_univ, taylor_within_apply, exists_taylor_mean_remainder_bound]
  E1: auto
lower:
  exists_taylor_mean_remainder_bound: "the form of taylor_mean_remainder_bound with an unknown constant, from the bound on the compact interval"
  taylor_integral_remainder: "the one-variable form of map_add_eq_sum_add_integral_iteratedFDeriv, by the fundamental theorem of calculus"
families: []
requires: [V17.C03, V17.C04, V15.C03, V15.C04, V18]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Taylor's formula along a segment

### Overview

Volume 15, Chapter 4 proved Taylor's theorem for a function of one real variable. This section proves it for a map $f : U \to F$ on an open set $U$ of a normed space $E$. The Taylor polynomial of degree $n$ at $x$ is
$$T_n(h) = \sum_{k=0}^{n} \frac{1}{k!} D^k f(x)(h, \dots, h),$$
with the iterated derivatives of Chapter 4. The method is a reduction to one variable: on the segment from $x$ to $x + h$, the curve $g(t) = f(x + th)$ has the derivatives $g^{(k)}(t) = D^k f(x + th)(h, \dots, h)$.

The values of $f$ lie in a normed space, so the mean value theorem with an intermediate point fails (Chapter 3). The section replaces it by a comparison inequality and proves three forms of the remainder: a bound with $(n+1)!$, an integral, and the Peano form $o(\|h\|^n)$. For real values it adds the remainders of Lagrange and Cauchy with an intermediate point, and the integral form for a function whose $n$-th derivative is only absolutely continuous.

### Definitions

Write $h^k$ for the $k$-tuple $(h, \dots, h)$, so that $D^k f(x)h^k$ is the value of $D^k f(x)$ on the diagonal. By the definition of the norm of a multilinear map, $\|D^k f(x)h^k\| \le \|D^k f(x)\|\,\|h\|^k$.

**Definition (Taylor polynomial).** Let $f$ be $n$ times differentiable at $x$. The *Taylor polynomial of degree $n$ of $f$ at $x$* is $T_n(h) = \sum_{k=0}^n \frac{1}{k!} D^k f(x)h^k$, and the *remainder* is $R_n(h) = f(x + h) - T_n(h)$.

Each term $h \mapsto D^k f(x)h^k$ is a homogeneous polynomial of degree $k$ in $h$. For $E = \mathbb{R}^d$ it is $\sum_{i_1, \dots, i_k} \partial_{i_1} \cdots \partial_{i_k} f(x)\, h_{i_1} \cdots h_{i_k}$. For $E = \mathbb{R}$ it is $f^{(k)}(x)h^k$, and $T_n$ is the Taylor polynomial of Volume 15.

::: mathlib
`taylorWithinEval` · `Mathlib.Analysis.Calculus.Taylor`

Mathlib has the Taylor polynomial only in one variable, but with values in any real normed space: for `f : ℝ → E`, `taylorWithinEval f n s x₀ x` is the Taylor polynomial of degree `n` at `x₀`, built from the derivatives within the set `s`, evaluated at `x`. The lemma `taylor_within_apply` unfolds it to `∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDerivWithin k f s x₀`. The set `s` is often `Set.Icc a b`, so that the theorem applies to a function that is smooth only on a closed interval.

<?decl taylorWithinEval?>
<?decl taylor_within_apply?>
:::

### Theorems and proofs

**Lemma (Derivatives along a segment).** Let $f$ be $C^m$ on $U$, let $x \in U$, $h \in E$, and let $g(t) = f(x + th)$ on the open set $I = \{t \in \mathbb{R} : x + th \in U\}$. Then $g$ is $C^m$ on $I$ and $g^{(k)}(t) = D^k f(x + th)h^k$ for $k \le m$.

*Proof.* Induction on $k$. For $k = 0$ this is the definition of $g$. Assume it for $k < m$. Let $\mathrm{ev}_h : L^k(E; F) \to F$ be the evaluation $A \mapsto A h^k$. It is continuous linear. So $g^{(k)} = \mathrm{ev}_h \circ D^k f \circ \gamma$ with $\gamma(t) = x + th$. Since $D^k f$ is differentiable, the chain rule gives
$$g^{(k+1)}(t) = \mathrm{ev}_h\big(D(D^k f)(x + th)\,h\big) = \big(D(D^k f)(x + th)\,h\big)(h, \dots, h) = D^{k+1} f(x + th)h^{k+1},$$
by the definition of $D^{k+1} f$ in Chapter 4. Continuity of $g^{(k)}$ follows from that of $D^k f$. $\square$

**Lemma (Comparison).** Let $G : [0, 1] \to F$ and $\varphi : [0, 1] \to \mathbb{R}$ be continuous, differentiable on $(0, 1)$, with $\|G'(t)\| \le \varphi'(t)$ for $0 < t < 1$. Then $\|G(1) - G(0)\| \le \varphi(1) - \varphi(0)$.

*Proof.* View $F$ as a real normed space. By the Hahn-Banach theorem (Volume 16) there is a continuous linear $\ell : F \to \mathbb{R}$ with $\|\ell\| \le 1$ and $\ell(G(1) - G(0)) = \|G(1) - G(0)\|$. Let $u(t) = \ell(G(t)) - \varphi(t)$. It is continuous on $[0, 1]$, differentiable on $(0, 1)$, and
$$u'(t) = \ell(G'(t)) - \varphi'(t) \le \|G'(t)\| - \varphi'(t) \le 0.$$
By the mean value theorem of Volume 15, Chapter 3, $u(1) \le u(0)$, that is, $\|G(1) - G(0)\| - \varphi(1) + \varphi(0) \le 0$. $\square$

With $\varphi(t) = Ct$ this is the mean value inequality of Chapter 3.

**Theorem (Taylor's formula with a bound on the remainder).** Let $f$ be $C^{n+1}$ on $U$ and let the segment $[x, x + h]$ lie in $U$. Put $M = \sup_{0 \le t \le 1} \|D^{n+1} f(x + th)h^{n+1}\|$. Then
$$\Big\|f(x + h) - \sum_{k=0}^{n} \frac{1}{k!} D^k f(x)h^k\Big\| \le \frac{M}{(n+1)!} \le \frac{\|h\|^{n+1}}{(n+1)!}\sup_{y \in [x, x+h]} \|D^{n+1} f(y)\|.$$

*Proof.* The set $I$ of the first lemma is open and contains $[0, 1]$, and $g$ is $C^{n+1}$ on $I$. Let
$$G(t) = \sum_{k=0}^{n} \frac{(1 - t)^k}{k!}\, g^{(k)}(t).$$
Then $G(1) = g(1) = f(x + h)$ and $G(0) = \sum_k g^{(k)}(0)/k! = T_n(h)$. Differentiate each term with the product rule:
$$\frac{d}{dt}\Big(\frac{(1 - t)^k}{k!}g^{(k)}(t)\Big) = \frac{(1 - t)^k}{k!}g^{(k+1)}(t) - \frac{(1 - t)^{k-1}}{(k-1)!}g^{(k)}(t),$$
where the second term is absent for $k = 0$. The sum over $k = 0, \dots, n$ telescopes:
$$G'(t) = \frac{(1 - t)^n}{n!}\, g^{(n+1)}(t).$$
So $\|G'(t)\| \le M(1 - t)^n/n! = \varphi'(t)$ with $\varphi(t) = -M(1 - t)^{n+1}/(n+1)!$. The comparison lemma gives $\|G(1) - G(0)\| \le \varphi(1) - \varphi(0) = M/(n+1)!$. The second inequality is $\|D^{n+1}f(y)h^{n+1}\| \le \|D^{n+1} f(y)\|\,\|h\|^{n+1}$. $\square$

The same function $G$ gives the integral form. It needs the integral of a continuous curve in a Banach space and the fundamental theorem of calculus $G(1) - G(0) = \int_0^1 G'(t)\,dt$ for a $C^1$ curve, which Volume 18 proves.

**Theorem (Integral remainder).** Let $F$ be a Banach space, $f$ of class $C^{n+1}$ on $U$ and $[x, x + h] \subseteq U$. Then
$$f(x + h) = \sum_{k=0}^{n} \frac{1}{k!} D^k f(x)h^k + \frac{1}{n!}\int_0^1 (1 - t)^n\, D^{n+1} f(x + th)h^{n+1}\,dt.$$

*Proof.* Apply the fundamental theorem of calculus to $G$ and insert the formula for $G'$ and the first lemma. $\square$

**Theorem (Peano form).** Let $n \ge 1$ and let $f$ be $C^n$ on a ball $B(x, r) \subseteq U$. Then
$$f(x + h) = \sum_{k=0}^{n} \frac{1}{k!} D^k f(x)h^k + o(\|h\|^n) \quad (h \to 0).$$

*Proof.* Let $\|h\| < r$ and $g(t) = f(x + th)$. Let $G_{n-1}(t) = \sum_{k=0}^{n-1} \frac{(1-t)^k}{k!}g^{(k)}(t)$ be the function of the proof above for $n - 1$, so $G_{n-1}'(t) = \frac{(1-t)^{n-1}}{(n-1)!}g^{(n)}(t)$, and let $K(t) = -\frac{(1-t)^n}{n!}D^n f(x)h^n$, so $K'(t) = \frac{(1-t)^{n-1}}{(n-1)!}D^n f(x)h^n$ and $K(1) - K(0) = \frac{1}{n!}D^n f(x)h^n$. Then
$$R_n(h) = \big(G_{n-1}(1) - G_{n-1}(0)\big) - \big(K(1) - K(0)\big),$$
and
$$\big\|(G_{n-1} - K)'(t)\big\| = \frac{(1-t)^{n-1}}{(n-1)!}\big\|\big(D^n f(x + th) - D^n f(x)\big)h^n\big\| \le \frac{(1-t)^{n-1}}{(n-1)!}\,\varepsilon(h)\,\|h\|^n,$$
where $\varepsilon(h) = \sup_{\|y - x\| \le \|h\|}\|D^n f(y) - D^n f(x)\|$. The comparison lemma with $\varphi(t) = -(1-t)^n\varepsilon(h)\|h\|^n/n!$ gives $\|R_n(h)\| \le \varepsilon(h)\|h\|^n/n!$. Since $D^n f$ is continuous at $x$, $\varepsilon(h) \to 0$ as $h \to 0$. $\square$

::: mathlib
`map_add_eq_sum_add_integral_iteratedFDeriv` · `Mathlib.Analysis.Calculus.TaylorIntegral`

This is the integral remainder in normed spaces. With `[CompleteSpace F]` and the hypothesis `∀ t ∈ Set.Icc 0 1, ContDiffAt ℝ (n + 1) f (x + t • y)`, it states `f (x + y) = ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y) + (n ! : ℝ)⁻¹ • ∫ t in 0..1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ ↦ y)`. The diagonal $h^k$ is `fun _ ↦ y`. The first lemma of the section is `ContDiffAt.deriv_fderiv_add_smul`, with the case $k = 0$ `DifferentiableAt.deriv_comp_add_smul : deriv (fun s ↦ f (x + s • y)) t = fderiv 𝕜 f (x + t • y) y`.

<?decl map_add_eq_sum_add_integral_iteratedFDeriv?>
<?decl ContDiffAt.deriv_fderiv_add_smul?>
:::

::: mathlib
`taylor_mean_remainder_bound` · `Mathlib.Analysis.Calculus.Taylor`

For `f : ℝ → E` of class $C^{n+1}$ on `Icc a b` and a bound `C` on `iteratedDerivWithin (n + 1) f (Icc a b)`, it gives `‖f x - taylorWithinEval f n (Icc a b) a x‖ ≤ C * (x - a) ^ (n + 1) / n !`. The constant is $1/n!$, weaker than the $1/(n+1)!$ above. The existence form is `exists_taylor_mean_remainder_bound`. The integral form in one variable is `taylor_integral_remainder`, and the Peano form `taylor_isLittleO_univ` for `ContDiff ℝ n f`.

<?decl taylor_mean_remainder_bound?>
<?decl taylor_integral_remainder?>
<?decl taylor_isLittleO_univ?>
:::

**Corollary (Bound with an unknown constant).** Let $f : \mathbb{R} \to E$ be of class $C^{n+1}$ on $[a, b]$, with the derivatives within $[a, b]$. Then there is $C$ with $\|f(x) - T_n(x)\| \le C(x - a)^{n+1}$ for all $x \in [a, b]$, where $T_n$ has the center $a$.

*Proof.* The derivative $f^{(n+1)}$ is continuous on the compact interval $[a, b]$, so it has a bound $C'$. The bound of `taylor_mean_remainder_bound` gives the claim with $C = C'/n!$. $\square$

**Proposition (Integral remainder in one variable).** Let $F$ be a Banach space, $I$ the closed interval between $x_0$ and $x$, and $f : \mathbb{R} \to F$ of class $C^{n+1}$ on $I$. Then $f(x) - T_n(x) = \int_{x_0}^{x} \frac{(x - t)^n}{n!} f^{(n+1)}(t)\,dt$, with the derivatives within $I$ and the center $x_0$.

*Proof.* Let $G(t) = \sum_{k \le n}\frac{(x - t)^k}{k!}f^{(k)}(t)$. Then $G(x) - G(x_0)$ is the left side, and the same telescoping sum as above gives $G'(t) = \frac{(x - t)^n}{n!}f^{(n+1)}(t)$, a continuous function on $I$. The fundamental theorem of calculus of Volume 18 gives the formula. $\square$

Section 3 proves the Peano form for curves on a convex set, `taylor_isLittleO`, without an intermediate point.

The index of this edition has no declaration for the bound with $(n+1)!$ in several variables, and none for the Peano form for maps on a normed space $E$.

For real values the remainder has the forms with an intermediate point of Volume 15, and for an absolutely continuous derivative it has the integral form under a weaker hypothesis. Mathlib states these forms in one variable.

**Theorem (Lagrange remainder).** Let $x_0 \ne x$ be real, $I$ the closed interval between them and $I^\circ$ its interior. Let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^n$ on $I$, with $f^{(n)}$ differentiable on $I^\circ$, where the derivatives are taken within $I$. Then there is $\xi \in I^\circ$ with
$$f(x) - \sum_{k=0}^{n}\frac{f^{(k)}(x_0)}{k!}(x - x_0)^k = \frac{f^{(n+1)}(\xi)}{(n+1)!}(x - x_0)^{n+1}.$$

::: mathlib
`taylor_mean_remainder_lagrange` · `Mathlib.Analysis.Calculus.Taylor`

The hypotheses are `x₀ ≠ x`, `ContDiffOn ℝ n f (Set.uIcc x₀ x)` and `DifferentiableOn ℝ (iteratedDerivWithin n f (Set.uIcc x₀ x)) (Set.uIoo x₀ x)`. The conclusion is `∃ x' ∈ Set.uIoo x₀ x, f x - taylorWithinEval f n (Set.uIcc x₀ x) x₀ x = iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) x' * (x - x₀) ^ (n + 1) / (n + 1)!`. The general form with an auxiliary function $g$ is `taylor_mean_remainder`.

<?decl taylor_mean_remainder_lagrange?>
:::

*Proof.* Volume 15, Chapter 4, Section 1 proves the general form: for $g$ continuous on $I$ and differentiable on $I^\circ$ with $g' \ne 0$ there, some $\xi \in I^\circ$ satisfies $R = \frac{f^{(n+1)}(\xi)}{n!}(x - \xi)^n\,\frac{g(x) - g(x_0)}{g'(\xi)}$, where $R$ is the left side. Its proof applies the Cauchy mean value theorem to $g$ and to $F(t) = \sum_{k \le n}\frac{f^{(k)}(t)}{k!}(x - t)^k$, with $F' (t)= \frac{f^{(n+1)}(t)}{n!}(x - t)^n$. Take $g(t) = (x - t)^{n+1}$. Then $g'(\xi) = -(n+1)(x - \xi)^n \ne 0$ and $g(x) - g(x_0) = -(x - x_0)^{n+1}$, so $R = \frac{f^{(n+1)}(\xi)}{(n+1)!}(x - x_0)^{n+1}$. $\square$

**Theorem (Cauchy remainder).** Under the same hypotheses there is $\xi \in I^\circ$ with
$$f(x) - \sum_{k=0}^{n}\frac{f^{(k)}(x_0)}{k!}(x - x_0)^k = \frac{f^{(n+1)}(\xi)}{n!}(x - \xi)^n(x - x_0).$$

::: mathlib
`taylor_mean_remainder_cauchy` · `Mathlib.Analysis.Calculus.Taylor`

The hypotheses are those of `taylor_mean_remainder_lagrange`. The right side is `iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) x' * (x - x') ^ n / n ! * (x - x₀)`.

<?decl taylor_mean_remainder_cauchy?>
:::

*Proof.* Take $g(t) = t$ in the general form. Then $g' = 1$ and $g(x) - g(x_0) = x - x_0$. $\square$

**Corollary (Intermediate point on a segment).** Let $f : U \to \mathbb{R}$ be of class $C^{n+1}$ and $[x, x + h] \subseteq U$. Then there is $\theta \in (0, 1)$ with
$$f(x + h) = \sum_{k=0}^{n}\frac{1}{k!}D^k f(x)h^k + \frac{1}{(n+1)!}D^{n+1}f(x + \theta h)h^{n+1}.$$

*Proof.* Apply the Lagrange remainder to $g(t) = f(x + th)$ with $x_0 = 0$ and $x = 1$. By the first lemma, $g$ is $C^{n+1}$ near $[0, 1]$ and $g^{(k)}(t) = D^k f(x + th)h^k$. $\square$

**Theorem (Integral remainder with an absolutely continuous derivative).** Let $f : \mathbb{R} \to \mathbb{R}$ be of class $C^n$ on $I$, with $f^{(n)}$ absolutely continuous on $I$. Then
$$f(x) - \sum_{k=0}^{n}\frac{f^{(k)}(x_0)}{k!}(x - x_0)^k = \int_{x_0}^{x}\frac{(x - t)^n}{n!}f^{(n+1)}(t)\,dt.$$

::: mathlib
`taylor_integral_remainder_of_absolutelyContinuous` · `Mathlib.Analysis.Calculus.Taylor`

The hypotheses are `ContDiffOn ℝ n f (Set.uIcc x₀ x)` and `AbsolutelyContinuousOnInterval (iteratedDerivWithin n f (Set.uIcc x₀ x)) x₀ x`. The integrand is `(x - t) ^ n / n ! * iteratedDerivWithin (n + 1) f (Set.uIcc x₀ x) t`, an interval integral. The version `taylor_integral_remainder` asks for $C^{n+1}$ and allows values in a Banach space.

<?decl taylor_integral_remainder_of_absolutelyContinuous?>
:::

*Proof.* For $x = x_0$ both sides are $0$. Let $x \ne x_0$ and $F(t) = \sum_{k \le n}\frac{f^{(k)}(t)}{k!}(x - t)^k$ on $I$, so that the left side is $F(x) - F(x_0)$. For $k < n$, $f^{(k)}$ is $C^1$ on the compact interval $I$, so it is Lipschitz and absolutely continuous. The function $f^{(n)}$ is absolutely continuous by hypothesis, and each $(x - t)^k$ is Lipschitz. Sums and products of absolutely continuous functions on a compact interval are absolutely continuous, so $F$ is. An absolutely continuous function has bounded variation, so it is differentiable almost everywhere by the theorem of Lebesgue (Volume 15, Chapter 3, Section 5). At each $t \in I^\circ$ where $f^{(n)}$ is differentiable, the product rule and the telescoping sum of the general form give $F'(t) = \frac{(x - t)^n}{n!}f^{(n+1)}(t)$. So this formula holds for almost every $t$. The fundamental theorem of calculus for absolutely continuous functions, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` of Volume 18, Chapter 8, Section 3, gives $F(x) - F(x_0) = \int_{x_0}^{x}F'(t)\,dt$. $\square$

**Example (The number $e$).** Let $f = \exp$, $x_0 = 0$, $x = 1$. The Lagrange remainder gives $\xi \in (0, 1)$ with $e - \sum_{k \le n}\frac{1}{k!} = \frac{e^\xi}{(n+1)!}$, which lies in $\big(\frac{1}{(n+1)!}, \frac{3}{(n+1)!}\big)$. For $n = 9$ the error is below $10^{-6}$.

**Example (The logarithm on $(-1, 0)$).** Let $f(t) = \log(1 + t)$, $x_0 = 0$ and $-1 < x < 0$. Then $f^{(n+1)}(t) = (-1)^n n!/(1 + t)^{n+1}$. The Lagrange form gives only $|R_n| \le \frac{|x|^{n+1}}{(n+1)(1 + x)^{n+1}}$, which does not tend to $0$ for $x < -\frac12$. The Cauchy form gives $\xi \in (x, 0)$ with $|R_n| = \frac{|x|}{1 + \xi}\Big(\frac{\xi - x}{1 + \xi}\Big)^n$. Since $\xi - x \le |x|(1 + \xi)$, this is at most $\frac{|x|^{n+1}}{1 + x}$, which tends to $0$. So the series of $\log(1 + x)$ converges to it on $(-1, 0)$.

**Example (A derivative with a corner).** Let $f(t) = \frac12 t|t|$, $n = 1$, $x_0 = -1$, $x = 1$. Then $f'(t) = |t|$ is absolutely continuous, $f'' = \operatorname{sign}$ almost everywhere, and $f$ is not $C^2$. The left side is $f(1) - f(-1) - 2f'(-1) = -1$. The right side is $\int_{-1}^{1}(1 - t)\operatorname{sign}(t)\,dt = \frac12 - \frac32 = -1$.

### Examples

**Example ($e^x \cos y$ at $0$).** Let $f(x, y) = e^x\cos y$. Its derivatives at $0$ up to order $2$ are $f = 1$, $\partial_x f = 1$, $\partial_y f = 0$, $\partial_x^2 f = 1$, $\partial_x\partial_y f = 0$, $\partial_y^2 f = -1$. So $T_2(h) = 1 + h_1 + \frac12(h_1^2 - h_2^2)$. Since $f = \operatorname{Re} e^{x + iy}$, $D^3 f(p)h^3 = \operatorname{Re}\big(e^{p_1 + ip_2}(h_1 + ih_2)^3\big)$, so $|D^3 f(p)h^3| \le e^{p_1}|h|^3$ with the Euclidean norm. For $h = (0.1, 0.1)$ the theorem gives $|R_2(h)| \le e^{0.1}(0.02)^{3/2}/6 \approx 0.00052$. The true values are $f(h) = 1.0996497$ and $T_2(h) = 1.1$, so $R_2(h) \approx -0.00035$.

**Example (A cube in a Banach algebra).** Let $f(a) = a^3$ in a Banach algebra $\mathbb{A}$. Expanding the product,
$$(a + h)^3 = a^3 + (a^2h + aha + ha^2) + (ah^2 + hah + h^2a) + h^3.$$
The terms of degree $k$ in $h$ are $\frac{1}{k!}D^k f(a)h^k$, so the Taylor formula of degree $3$ is exact, and $R_2(h) = h^3$. The order of the factors stays: $D f(a)h = a^2h + aha + ha^2$ is $3a^2h$ only when $a$ and $h$ commute.

**Example (Inversion at $1$).** In a Banach algebra let $\iota(a) = a^{-1}$, which is $C^\infty$ near $1$ by Chapter 4. For $\|h\| < 1$ the Neumann series gives $(1 + h)^{-1} = \sum_{k \ge 0}(-h)^k$. Comparing with Taylor's formula (Exercise 4), $\frac{1}{k!}D^k\iota(1)h^k = (-h)^k$, and $R_n(h) = \sum_{k > n}(-h)^k$, with $\|R_n(h)\| \le \|h\|^{n+1}/(1 - \|h\|)$.

### The library around it

The file `Mathlib.Analysis.Calculus.Taylor` works with one real variable and values in a normed space. It lists the generalization to higher dimensions as future work. The file `Mathlib.Analysis.Calculus.TaylorIntegral` provides the reduction to the segment and the integral formula in several variables. To get a bound in several variables from it, estimate the integral with the norm of the integrand.

Common errors of a learner:

- Writing $D^k f(x)h^k$ as $(Df(x)h)^k$. For $k \ge 2$ these are different objects, and the second is not defined for $F$ a general space.
- Forgetting the factor $(n !)^{-1}$ in front of the integral, or using $(n+1)!$ there.
- Expecting an intermediate point $\xi$ with $R_n(h) = \frac{1}{(n+1)!}D^{n+1}f(\xi)h^{n+1}$ for vector values. It exists when $F = \mathbb{R}$, by Volume 15 applied to $g$, and fails in general: $e^{it}$ on $[0, 2\pi]$.

### Exercises

1. (A) Compute $T_2$ at $0$ for $f(x, y) = e^{xy} + \cos x$.
2. (A) Let $U$ be convex and open, and let $D^{n+1} f = 0$ on $U$. Show that $f(x + h) = T_n(h)$ for $x, x + h \in U$.
3. (B) Let $f$ be $C^3$ on a convex open set $U$ with $\|D^3 f\| \le M$. Show that $\|Df(x + h) - Df(x) - D^2f(x)h\| \le \frac{M}{2}\|h\|^2$. Hint: apply the theorem to $Df$.
4. (B) Show that $D^k\iota(1)h^k = (-1)^k k!\,h^k$ for the inversion $\iota$ of a Banach algebra. Hint: compare the Peano form with the Neumann series, and use that a homogeneous polynomial of degree $k$ that is $o(\|h\|^k)$ is $0$.
5. (B) Let $H$ be a real Hilbert space and $f(x) = \|x\|^4$. Expand $\|x + h\|^4 = (\|x\|^2 + 2\langle x, h\rangle + \|h\|^2)^2$ and read off $D^k f(x)h^k$ for $k = 1, \dots, 4$.
6. (C) Let $f$ be $C^2$ on a real Hilbert space $H$, with $f \ge 0$ and $\|D^2 f\| \le M$, $M > 0$. Show that $\|\nabla f(x)\|^2 \le 2M f(x)$. Hint: apply the theorem with $n = 1$ and $h = -\nabla f(x)/M$.
7. (A) Use the Lagrange remainder to show that $|\cos x - 1 + x^2/2| \le x^4/24$ for real $x$.
8. (B) Let $f(t) = t^{5/2}$ on $[0, 1]$ and $n = 2$. Show that $f''$ is absolutely continuous on $[0, 1]$, that $f$ is not $C^3$ there, and check the integral remainder at $x_0 = 0$, $x = 1$.
9. (B) Let $-1 < x < 0$. Show that $\sum_{k=1}^{n}(-1)^{k+1}x^k/k \to \log(1 + x)$ with the Cauchy remainder, and give the bound on the error.
10. (C) Show that the corollary on a segment fails for $f : \mathbb{R} \to \mathbb{R}^2$, $f(t) = (\cos t, \sin t)$, $x = 0$, $h = 2\pi$, $n = 0$.

### Notes and history

Brook Taylor published the series that has his name in 1715, and Lagrange gave the remainder with an intermediate point. The form with the multilinear maps $D^k f(x)$ and the integral remainder is the one of the books on calculus in Banach spaces, for example Dieudonné, *Foundations of Modern Analysis*, Chapter VIII. The comparison lemma with a general $\varphi$ is also there, as a form of the mean value theorem.

### Reference

<?reference?>
