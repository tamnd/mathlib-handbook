---
title: Operator monotonicity of real powers
kind: theory
modules:
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
  - Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
explains:
  E3: [CFC.rpow, CFC.monotone_rpow]
  E2: [CFC.nnrpow, CFC.sqrt, CFC.log, CFC.exp_eq_normedSpace_exp, Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁, Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂, CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁, CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂, CFC.monotone_nnrpow, CFC.monotone_sqrt, CFC.concaveOn_rpow, CFC.concaveOn_nnrpow, CFC.concaveOn_sqrt]
  E1: auto
lower:
  CFC.nnrpow: "the non-unital variant of CFC.rpow with an exponent in NNReal, equal to it for a positive exponent"
  CFC.sqrt: "the case of exponent one half of CFC.nnrpow, named for use in the absolute value"
  CFC.log: "the functional calculus applied to Real.log, a definition of one line whose theory is in Section 5 of this chapter"
  CFC.exp_eq_normedSpace_exp: "a compatibility lemma between the functional calculus and the power series exponential"
  Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁: "the real integral formula for x to the p with the constant absorbed into a measure, a step to CFC.monotone_rpow"
  Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂: "the version of the real integral formula for exponents between 1 and 2, reduced to the case between 0 and 1"
  CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁: "the real integral formula moved under the functional calculus, a step to CFC.monotone_rpow"
  CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂: "the version for exponents between 1 and 2 of the algebra integral formula, with no order result built on it yet"
  CFC.monotone_nnrpow: "the form of CFC.monotone_rpow for the non-unital power CFC.nnrpow"
  CFC.monotone_sqrt: "the case of exponent one half of CFC.monotone_nnrpow"
  CFC.concaveOn_rpow: "the concave companion of CFC.monotone_rpow, with the same proof and convexity of the inverse in place of its order"
  CFC.concaveOn_nnrpow: "the form of CFC.concaveOn_rpow for the non-unital power CFC.nnrpow"
  CFC.concaveOn_sqrt: "the case of exponent one half of CFC.concaveOn_nnrpow"
families: []
requires: [V02, V13, V15.C05, V15.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Operator monotonicity of real powers

### Overview

Let $A$ be a C*-algebra, such as the algebra of $n \times n$ complex matrices. An element $a$ is nonnegative, $0 \le a$, if it is self-adjoint with spectrum in $[0, \infty)$. For matrices this is a positive semidefinite matrix. The order $a \le b$ means $0 \le b - a$. The continuous functional calculus of Volume 16 applies a continuous function $f$ on the spectrum to $a$ and gives an element $f(a)$. For a diagonal matrix, $f$ acts on the diagonal entries.

A function $f : [0, \infty) \to \mathbb{R}$ is operator monotone if $0 \le a \le b$ implies $f(a) \le f(b)$ in every C*-algebra. An increasing function need not be operator monotone, because $a \le b$ does not compare the eigenvalues of $a$ and $b$ one by one when $a$ and $b$ do not commute. The function $x \mapsto x^2$ is the standard example: it is increasing on $[0, \infty)$ but not operator monotone. The main theorem of this section, the theorem of Löwner and Heinz, says that $x \mapsto x^p$ is operator monotone for $0 \le p \le 1$.

The proof has three steps. First, the inverse is operator antitone: $0 < a \le b$ gives $b^{-1} \le a^{-1}$. So for each $t > 0$ the function $f_p(t, x) = t^p\bigl(t^{-1} - (t + x)^{-1}\bigr)$ is operator monotone in $x$. Second, a piece of real analysis on $(0, \infty)$: for $0 < p < 1$ there is a positive measure $\mu$ with $x^p = \int_0^\infty f_p(t, x)\,d\mu(t)$ for every $x \ge 0$. Third, the functional calculus commutes with the integral, and an integral of operator monotone functions against a positive measure is operator monotone. Section 6 of this chapter surveys the library around these steps. This section gives the definitions and the proofs.

### Definitions

**Definition (Real power of a nonnegative element).** Let $A$ be a unital C*-algebra, let $0 \le a$ in $A$ and let $y \in \mathbb{R}$. The real power $a^y$ is $f(a)$ for the function $f(x) = x^y$ on $[0, \infty)$. For an element $a$ that is not nonnegative, $a^y = 0$.

The real power extends the integer powers to all real exponents, and it gives the square root $a^{1/2}$ that the absolute value $|a| = (a^* a)^{1/2}$ of Section 5 needs. The first properties come from the functional calculus. The power is nonnegative, since $x^y \ge 0$ on $[0, \infty)$. The exponent $0$ gives $a^0 = 1$, the exponent $1$ gives $a^1 = a$, and a natural exponent $n$ gives the product $a \cdots a$ of $n$ factors, because the functional calculus is an algebra homomorphism. The spectrum of $a^y$ is the image of the spectrum of $a$ under $x \mapsto x^y$. For $y < 0$ the function $x^y$ has the value $0^y = 0$ at $0$ by the convention for real powers of Chapter 5, so $a^y$ is defined for every $0 \le a$, but it is an inverse only for a unit.

::: mathlib
`CFC.rpow` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`

`CFC.rpow a y` is `cfc (fun x : ℝ≥0 => x ^ y) a`, with the notation `a ^ y` (`CFC.rpow_def`). It uses the functional calculus over `ℝ≥0`, whose predicate is `0 ≤ a`, so the junk value is $0$ for other elements, and `CFC.rpow_nonneg` holds with no hypothesis. The values are `CFC.rpow_zero` and `CFC.rpow_one`, each with the side condition `0 ≤ a`, and `CFC.spectrum_rpow` gives the spectrum.

<?decl CFC.rpow?>
:::

**Definition (Power with a nonnegative exponent, square root).** Let $A$ be a C*-algebra, possibly without a unit, let $0 \le a$ and let $y \ge 0$. The power `CFC.nnrpow` $a$ $y$ is $f(a)$ for $f(x) = x^y$, with the functional calculus for functions with $f(0) = 0$. The square root is $\sqrt{a} = g(a)$ for $g(x) = \sqrt{x}$.

The non-unital functional calculus accepts only functions with value $0$ at $0$. So for $y = 0$ it does not use $x^0 = 1$: `CFC.nnrpow_zero` gives $a^0 = 0$. For $y > 0$ the two powers agree, by `CFC.nnrpow_eq_rpow`, and $\sqrt{a} = a^{1/2}$ by `CFC.sqrt_eq_rpow`. These are definitions of one line, and Section 6 of this chapter lists their laws.

**Definition (Logarithm of an element).** For a self-adjoint element $a$ of a unital C*-algebra over $\mathbb{R}$, $\log a$ is $f(a)$ for $f = \log$. It is useful for a strictly positive $a$, one with spectrum in $(0, \infty)$, where $\log$ is continuous.

Section 5 of this chapter proves $\exp(\log a) = a$ for strictly positive $a$ and $\log(\exp a) = a$ for self-adjoint $a$. These laws need the next lemma: the exponential of the functional calculus is the exponential of the power series.

**Lemma (Two exponentials).** Let $a$ be an element to which the functional calculus applies, over $\mathbb{R}$ or $\mathbb{C}$. Then $f(a) = \sum_{n \ge 0} a^n/n!$ for $f = \exp$.

*Proof idea.* The partial sums $s_N(x) = \sum_{n \le N} x^n/n!$ are polynomials, and the functional calculus maps a polynomial $s_N$ to $s_N(a)$. On the compact spectrum the partial sums converge to $\exp$ uniformly. The functional calculus is continuous for the uniform norm, so $s_N(a) \to \exp(a)$. The left side is the limit of $s_N(a)$, which is the power series. $\square$

::: mathlib
`CFC.exp_eq_normedSpace_exp` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic`

`cfc NormedSpace.exp a = NormedSpace.exp a` for any `RCLike` field and any predicate of the functional calculus. The real form is `CFC.real_exp_eq_normedSpace_exp`, and the logarithm is `CFC.log a = cfc Real.log a`.

<?decl CFC.exp_eq_normedSpace_exp?>
:::

### Theorems and proofs

The proofs use three facts about a C*-algebra $A$ from Volume 16. (i) An element is nonnegative if and only if it has the form $d^* d$. (ii) For a self-adjoint $u$ and a real $s$, $u \le s$ holds if and only if the spectrum of $u$ lies in $(-\infty, s]$, and $s \le u$ holds if and only if it lies in $[s, \infty)$. (iii) The set of nonnegative elements is a closed convex cone.

**Lemma (The inverse is operator antitone).** Let $a$ and $b$ be units of $A$ with $0 \le a \le b$. Then $b^{-1} \le a^{-1}$.

*Proof.* First, conjugation keeps the order: if $x \le y$ and $c$ is self-adjoint, then $c x c \le c y c$. Indeed $y - x = d^* d$ by (i), and $c(y - x)c = (dc)^*(dc)$ is nonnegative. The element $b$ is a nonnegative unit, so its spectrum is a compact subset of $(0, \infty)$, and $c = b^{-1/2}$ is a self-adjoint unit with $c b c = 1$ and $c^2 = b^{-1}$. Put $u = c a c$. Conjugation gives $0 \le u \le c b c = 1$, and $u$ is a unit as a product of units. By (ii) the spectrum of $u$ lies in $(0, 1]$. So the spectrum of $u^{-1}$ lies in $[1, \infty)$, and $1 \le u^{-1}$ by (ii). Now $u^{-1} = c^{-1} a^{-1} c^{-1}$. Conjugate the inequality $1 \le u^{-1}$ with $c$: $c^2 \le a^{-1}$, that is, $b^{-1} \le a^{-1}$. $\square$

**Lemma (The integrands).** Let $0 < p < 1$ and $t > 0$, and put $f_p(t, x) = t^p\bigl(t^{-1} - (t + x)^{-1}\bigr)$ for $x \ge 0$. The map $a \mapsto f_p(t, a)$ is monotone and concave on the nonnegative elements of $A$.

*Proof.* The functional calculus is an algebra homomorphism, so $f_p(t, a) = t^p\bigl(t^{-1} - (t + a)^{-1}\bigr)$, where $t$ stands for $t \cdot 1$. Let $0 \le a \le b$. Then $t \le t + a \le t + b$, so $t + a$ and $t + b$ have spectra in $[t, \infty)$ by (ii), and they are units. The previous lemma gives $(t + b)^{-1} \le (t + a)^{-1}$. Multiply by $-t^p < 0$ and add $t^{p-1}$: $f_p(t, a) \le f_p(t, b)$. For concavity, Section 6 of this chapter cites `CStarAlgebra.convexOn_ringInverse_algebraMap_add`: the map $x \mapsto (t + x)^{-1}$ is convex on the nonnegative elements. A negative multiple of a convex map plus a constant is concave. $\square$

**Proposition (Integral representation on $(0, \infty)$).** For $0 < p < 1$ there is a positive measure $\mu$ on $(0, \infty)$ such that, for every $x \ge 0$, the function $t \mapsto f_p(t, x)$ is $\mu$-integrable and
$$x^p = \int_0^\infty f_p(t, x)\,d\mu(t).$$
For $1 < p < 2$ the same holds with $g_p(t, x) = t^{p-1}\bigl(t^{-1} x + t(t + x)^{-1} - 1\bigr)$ in place of $f_p$.

*Proof.* Section 6 of this chapter proves $f_p(t, x) = t^{p-1} x/(t + x)$, the integrability of $f_p(\cdot, x)$ for Lebesgue measure on $(0, \infty)$, and the scaling law $\int_0^\infty f_p(t, x)\,dt = x^p C_p$ with $C_p = \int_0^\infty f_p(t, 1)\,dt > 0$. Let $\mu$ be $C_p^{-1}$ times Lebesgue measure on $(0, \infty)$. Then $\int f_p(t, x)\,d\mu(t) = C_p^{-1} x^p C_p = x^p$. For $1 < p < 2$, the algebra $t^{-1}x + t(t + x)^{-1} - 1 = x\bigl(t^{-1} - (t + x)^{-1}\bigr)$ gives $g_p(t, x) = x f_{p-1}(t, x)$, with $0 < p - 1 < 1$. So $\int_0^\infty g_p(t, x)\,dt = x \cdot x^{p-1} C_{p-1} = x^p C_{p-1}$, and $\mu = C_{p-1}^{-1}$ times Lebesgue measure works. $\square$

::: mathlib
`Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation`

For `p ∈ Set.Ioo 0 1` there is a measure `μ` on `ℝ` with `IntegrableOn (fun t ↦ p.rpowIntegrand₀₁ t x) (Set.Ioi 0) μ` and `x ^ p = ∫ t in Set.Ioi 0, p.rpowIntegrand₀₁ t x ∂μ` for each `x ∈ Set.Ici 0`. The second case is `Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂`, with `Real.rpowIntegrand₁₂` and the identity `Real.rpowIntegrand₁₂_eq_mul_rpowIntegrand₀₁`.

<?decl Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁?>
:::

**Proposition (Integral representation in the algebra).** Let $0 < p < 1$ and let $\mu$ be the measure of the previous proposition. For every $0 \le a$ in $A$, $a^p = \int_0^\infty f_p(t, a)\,d\mu(t)$, as a Bochner integral in $A$.

*Proof idea.* Let $\sigma \subseteq [0, \infty)$ be the spectrum of $a$, a compact set. The map $t \mapsto f_p(t, \cdot)$ is continuous from $(0, \infty)$ to the continuous functions on $\sigma$ with the uniform norm, and the bounds of Section 6 give $\sup_{x \in \sigma} f_p(t, x) \le \max(t^{p-1}, t^{p-2} \|a\|)$, a $\mu$-integrable bound. So the integral $\int f_p(t, \cdot)\,d\mu(t)$ exists in the continuous functions on $\sigma$, and it is $x \mapsto x^p$ by the previous proposition. The functional calculus is a continuous linear map on these functions, and a continuous linear map commutes with the Bochner integral. This step is a general fact about the Bochner integral of Volume 18. $\square$

::: mathlib
`CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation`

For `p ∈ Set.Ioo 0 1` (as an element of `ℝ≥0`) there is one measure `μ` that serves for every `a ∈ Set.Ici 0`, with `a ^ p = ∫ t in Set.Ioi 0, cfcₙ (p.rpowIntegrand₀₁ t) a ∂μ`. The commutation with the integral is `cfcₙ_setIntegral`. The case $1 < p < 2$ is `CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂`; Mathlib builds no order result on it yet.

<?decl CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁?>
:::

**Theorem (Löwner and Heinz).** Let $A$ be a unital C*-algebra and let $0 \le p \le 1$. If $a \le b$ in $A$, then $a^p \le b^p$. In particular $x \mapsto x^p$ is operator monotone on $[0, \infty)$.

*Proof.* If $a$ is not nonnegative, then $a^p = 0$ by the definition, and $0 \le b^p$ because every real power is nonnegative. So let $0 \le a$. Then $0 \le a \le b$ gives $0 \le b$. For $p = 0$, $a^0 = 1 = b^0$. For $p = 1$, $a^1 = a \le b = b^1$. Let $0 < p < 1$, and let $\mu$ be the measure of the integral representation. By the proposition in the algebra,
$$b^p - a^p = \int_0^\infty \bigl(f_p(t, b) - f_p(t, a)\bigr)\,d\mu(t).$$
By the lemma on the integrands, each value $f_p(t, b) - f_p(t, a)$ is nonnegative. The Bochner integral is a limit of integrals of simple functions, and such an integral is a sum $\sum_i \mu(E_i) v_i$ with $\mu(E_i) \ge 0$ and nonnegative $v_i$. By (iii), each such sum is nonnegative, and so is the limit. So $0 \le b^p - a^p$. $\square$

The proof shows where the bound $p \le 1$ is needed. For $0 < p < 1$ the integral $\int_0^\infty f_p(t, 1)\,dt$ is finite, because $f_p(t, 1) \le t^{p-1}$ near $0$ and $f_p(t, 1) \le t^{p-2}$ near $\infty$. For $p \ge 1$ the bound $t^{p-2}$ is not integrable at $\infty$, and $f_p(t, 1) = t^{p-1}/(t + 1) \ge \frac12 t^{p-2}$ for $t \ge 1$, so the integral is infinite and the representation fails. The theorem itself fails for $p = 2$, by the counterexample below.

::: mathlib
`CFC.monotone_rpow` · `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order`

`p ∈ Set.Icc 0 1 → Monotone fun a : A ↦ a ^ p` in a `CStarAlgebra` with `StarOrderedRing A`. The statement is about all of `A`, not only the nonnegative elements, thanks to the junk value $0$. The pointwise form is `CFC.rpow_le_rpow`, and the proof in Mathlib follows the same three cases.

<?decl CFC.monotone_rpow?>
:::

**Corollary (Other powers and the square root).** Let $A$ be a C*-algebra, possibly without a unit. For $0 \le p \le 1$, $a \le b$ implies `CFC.nnrpow` $a$ $p \le$ `CFC.nnrpow` $b$ $p$, and $\sqrt{a} \le \sqrt{b}$.

*Proof.* For $p = 0$ both powers are $0$. For $0 < p \le 1$, the proof of the theorem works with the non-unital calculus, since $f_p(t, 0) = 0$, and the case $p = 1$ is $a \le b$. The square root is the power $p = \frac12$. $\square$

These are `CFC.monotone_nnrpow` and `CFC.monotone_sqrt`.

**Corollary (Operator concavity).** For $0 \le p \le 1$, the map $a \mapsto a^p$ is concave on the nonnegative elements: $\bigl((1 - s)a + sb\bigr)^p \ge (1 - s)a^p + s b^p$ for $0 \le a, b$ and $0 \le s \le 1$.

*Proof idea.* For $p = 0$ the map is constant, and for $p = 1$ it is linear. For $0 < p < 1$, write both sides with the integral representation. The lemma on the integrands gives the inequality for each $f_p(t, \cdot)$, and integration against $\mu$ keeps it by (iii). $\square$

These are `CFC.concaveOn_rpow`, `CFC.concaveOn_nnrpow` and `CFC.concaveOn_sqrt`. Section 5 of this chapter deduces that $\log$ is operator monotone and operator concave (`CFC.log_le_log` and `CFC.concaveOn_log`), from the limit $\log x = \lim_{p \to 0^+}(x^p - 1)/p$.

### Examples

**Example (A diagonal matrix).** In the algebra of $2 \times 2$ complex matrices let $a = \mathrm{diag}(1, 4)$ and $b = \mathrm{diag}(4, 9)$. The spectrum of $a$ is $\{1, 4\}$, and the functional calculus acts on the diagonal: $a^{1/2} = \mathrm{diag}(1, 2)$, $a^{-1/2} = \mathrm{diag}(1, \frac12)$ and $a^0 = \mathrm{diag}(1, 1) = 1$. Here $b - a = \mathrm{diag}(3, 5) \ge 0$, and $b^{1/2} - a^{1/2} = \mathrm{diag}(1, 1) \ge 0$, as the theorem says. For diagonal matrices the theorem reduces to the monotonicity of $x \mapsto x^p$ on each entry.

**Example (A matrix that is not diagonal).** Let $a = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. Its eigenvalues are $3$ and $1$, with the orthogonal projections $P = \frac12\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $Q = \frac12\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ onto the eigenspaces, so $a = 3P + Q$ with $P + Q = 1$ and $PQ = 0$. The functional calculus gives $a^y = 3^y P + Q$, that is,
$$a^y = \frac12 \begin{pmatrix} 3^y + 1 & 3^y - 1 \\ 3^y - 1 & 3^y + 1 \end{pmatrix}.$$
For $y = 1$ this is $a$, and for $y = 0$ it is $1$. For $y = -1$ it is $\frac13\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$, and the product with $a$ is $1$, so $a^{-1}$ is the inverse matrix.

**Example (A projection and the junk values).** Let $p = P$ from the previous example. Then $p = p^* = p^2$ and the spectrum of $p$ is $\{0, 1\}$. On $\{0, 1\}$ the function $x^y$ agrees with $x$ for each $y > 0$, so $p^y = p$. With the unital power, $p^0 = 1$. With the non-unital power `CFC.nnrpow`, the exponent $0$ gives $0$. For $y = -1$ the convention $0^{-1} = 0$ gives $x^{-1} = x$ on $\{0, 1\}$, so $p^{-1} = p$ in the sense of real powers, although $p$ has no inverse.

**Counterexample (Squares are not operator monotone).** Let $a = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $b = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. The eigenvalues of $a$ are $0$ and $2$, so $0 \le a$, and $b - a = \mathrm{diag}(1, 0) \ge 0$. But
$$b^2 - a^2 = \begin{pmatrix} 5 & 3 \\ 3 & 2 \end{pmatrix} - \begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix} = \begin{pmatrix} 3 & 1 \\ 1 & 0 \end{pmatrix},$$
and its determinant is $-1 < 0$. So $b^2 - a^2$ has a negative eigenvalue, and $a^2 \not\le b^2$. The matrices $a$ and $b$ do not commute, and this is the source of the failure. So the theorem of Löwner and Heinz cannot extend to $p = 2$.

### The library around it

The definitions are in `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic`, and Section 6 of this chapter lists their laws: the laws of exponents, the square root, the norms and the inverse. The integral representation is in `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation`, and the order results are in `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order`. The pointwise forms are `CFC.rpow_le_rpow`, `CFC.nnrpow_le_nnrpow` and `CFC.sqrt_le_sqrt`. The order of the inverse is `CStarAlgebra.inv_le_inv`, stated for units of `A`. The step under the integral uses `cfcₙ_setIntegral` and `cfc_setIntegral`. The module docstring of the order file lists two results as future work: the operator antitonicity of $a \mapsto a^p$ for $-1 \le p \le 0$, and its operator convexity for $1 \le p \le 2$.

The logarithm `CFC.log` and the exponential live in `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic`, and Section 5 of this chapter treats them, with `CFC.exp_log` and `CFC.log_exp`.

### Exercises

1. (A) Compute $a^{1/2}$ for $a = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ with the method of the second example, and check that its square is $a$.
2. (A) Let $p$ be a projection, $p = p^* = p^2$. Prove $p^y = p$ for every $y > 0$. Compute $p^0$ with `CFC.rpow` and with `CFC.nnrpow`.
3. (B) Let $a$ and $b$ be units with $0 \le a \le b$, and let $0 \le p \le 1$. Prove $b^{-p} \le a^{-p}$. Hint: $a^{-p}$ is the inverse of $a^p$; combine the theorem with the lemma on the inverse.
4. (B) Let $0 \le a \le b$ with $ab = ba$. Prove $a^2 \le b^2$. Hint: $b^2 - a^2 = (b - a)(b + a)$, and a product of two commuting nonnegative elements is nonnegative.
5. (C) Let $a$ and $b$ be strictly positive with $a \le b$. Prove $\log a \le \log b$. Use the theorem for $(a^p - 1)/p$ and $(b^p - 1)/p$, the limit $(x^p - 1)/p \to \log x$ uniformly on compact subsets of $(0, \infty)$ as $p \to 0^+$, and fact (iii).

### Notes and history

The theorem is named after Karl Löwner and Erhard Heinz in the textbooks of matrix analysis. The proof by an integral representation is the standard one in courses on matrix inequalities, and Mathlib follows Lemma 2.8 of the lecture notes of Carlen on trace inequalities, which its module docstring cites. These functions are basic tools for inequalities of quantum entropy.

### Reference

<?reference?>
