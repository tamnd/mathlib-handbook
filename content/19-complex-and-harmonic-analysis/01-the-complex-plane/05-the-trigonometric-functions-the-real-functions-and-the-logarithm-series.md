---
title: The trigonometric functions, the real functions and the logarithm series
kind: theory
modules:
  - Mathlib.Analysis.Complex.Trigonometric
  - Mathlib.Analysis.Complex.Exponential
  - Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
explains:
  E3: [Complex.cos, Complex.sin, Real.exp, Real.sin, Real.sinh, Complex.cos_add_sin_mul_I_pow, Complex.hasSum_taylorSeries_log]
families: []
requires: [V15.C02, V15.C05, V15.C06, V17.C03, V17.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The trigonometric functions, the real functions and the logarithm series

### Overview

Section 2 defined the exponential by its power series and derived the cosine and the sine from it. This section studies these functions in the form that Mathlib uses. Mathlib defines the complex functions first. It then defines the real exponential, the real sine and the real hyperbolic sine as the real parts of the complex functions at a real point. So the real functions of Volume 15 come out of the complex ones. The section proves that nothing is lost: the complex values at a real point are real, the real functions have the expected power series, and the real exponential is positive and increasing. The section also proves the formula of de Moivre and the power series of $\log(1 + z)$ on the unit disc.

It uses Section 2, the real logarithm of Volume 15, Chapter 5, and power series from Volume 17, Chapter 7.

### Definitions

**Definition (Complex cosine).** For $z \in \mathbb{C}$,
$$\cos z = \frac{e^{iz} + e^{-iz}}{2}.$$

::: mathlib
`Complex.cos` · `Mathlib.Analysis.Complex.Trigonometric`

Mathlib writes `Complex.cos z = (exp (z * I) + exp (-z * I)) / 2`, with the factor `I` on the right, and `Complex.two_cos` restates this. The function is defined on all of `ℂ` with no hypothesis. The real cosine `Real.cos` is its real part at a real point, in the same way as the real sine below.

<?decl Complex.cos?>
:::

The cosine is the even part of $w \mapsto e^{iw}$: it averages the values at $z$ and at $-z$. For real $y$ it gives the first coordinate of the point $e^{iy}$ of the unit circle, by Euler's formula of Section 2. The first properties are $\cos 0 = 1$, $\cos(-z) = \cos z$, $\cos \bar z = \overline{\cos z}$ and $\cos(iz) = \cosh z$. The first two follow from the definition and $e^0 = 1$. For the third, Section 2 gives $\overline{e^w} = e^{\bar w}$, so $\overline{e^{iz}} = e^{-i\bar z}$ and $\overline{e^{-iz}} = e^{i \bar z}$. The fourth is in Section 2.

**Definition (Complex sine).** For $z \in \mathbb{C}$,
$$\sin z = \frac{e^{iz} - e^{-iz}}{2i}.$$

::: mathlib
`Complex.sin` · `Mathlib.Analysis.Complex.Trigonometric`

Mathlib writes `Complex.sin z = (exp (-z * I) - exp (z * I)) * I / 2`. This is the same number, since $1/(2i) = -i/2$. The form with a factor `2` on the left is `Complex.two_sin`, and the link with the hyperbolic sine is `Complex.sin_mul_I : sin (x * I) = sinh x * I`.

<?decl Complex.sin?>
:::

The sine is the odd part of $w \mapsto e^{iw}$, divided by $i$. The first properties are $\sin 0 = 0$, $\sin(-z) = -\sin z$, $\sin \bar z = \overline{\sin z}$ and $\sin(iz) = i \sinh z$. The last one is the computation $\sin(iz) = (e^{-z} - e^{z})/(2i) = i (e^z - e^{-z})/2$. With the cosine, the sine gives Euler's formula $e^{iz} = \cos z + i \sin z$ of Section 2.

**Definition (Real exponential).** For $x \in \mathbb{R}$, put $\exp x = \operatorname{Re} e^{x}$, where $e^x$ is the complex exponential at the real point $x$.

::: mathlib
`Real.exp` · `Mathlib.Analysis.Complex.Exponential`

The definition is `Real.exp x = (Complex.exp ↑x).re`, where `↑x : ℂ` is the cast. The lemma `Complex.ofReal_exp : ↑(Real.exp x) = Complex.exp ↑x` says that the real part is the whole number, as the next part proves. The lemma `Real.exp_eq_exp_ℝ` identifies `Real.exp` with the exponential `NormedSpace.exp` of a Banach algebra.

<?decl Real.exp?>
:::

With this definition Mathlib builds one exponential, and each real identity follows from a complex identity. The first properties are $\exp 0 = 1$ and, by the theorem on the real functions below, $\exp x = \sum x^n/n!$.

**Definition (Real sine).** For $x \in \mathbb{R}$, put $\sin x = \operatorname{Re}(\sin x)$, the real part of the complex sine at the real point $x$.

::: mathlib
`Real.sin` · `Mathlib.Analysis.Complex.Trigonometric`

The definition is `Real.sin x = (Complex.sin ↑x).re`, and `Complex.ofReal_sin : ↑(Real.sin x) = Complex.sin ↑x` removes the real part. The real cosine `Real.cos` has the same form, with `Complex.ofReal_cos`.

<?decl Real.sin?>
:::

The same notation $\sin$ serves for the real and the complex function, since the theorem below shows that they agree on $\mathbb{R}$. The first properties of the real sine come from the complex ones: $\sin 0 = 0$ and $\sin(-x) = -\sin x$.

**Definition (Real hyperbolic sine).** Recall from Section 2 that $\sinh z = (e^z - e^{-z})/2$ for $z \in \mathbb{C}$. For $x \in \mathbb{R}$, put $\sinh x = \operatorname{Re}(\sinh x)$.

::: mathlib
`Real.sinh` · `Mathlib.Analysis.Complex.Trigonometric`

The definition is `Real.sinh x = (Complex.sinh ↑x).re`. The formula with the real exponential is `Real.sinh_eq : sinh x = (exp x - exp (-x)) / 2`, and `Complex.ofReal_sinh` removes the real part. The real hyperbolic cosine `Real.cosh` has the same form, with `Real.cosh_eq`.

<?decl Real.sinh?>
:::

The hyperbolic sine is the odd part of the real exponential. The first properties are $\sinh 0 = 0$ and $\sinh(-x) = -\sinh x$, and the theorem below proves that $\sinh$ is a bijection of $\mathbb{R}$.

### Theorems and proofs

**Theorem (Addition formulas).** For $z, w \in \mathbb{C}$,
$$\cos(z + w) = \cos z \cos w - \sin z \sin w, \qquad \sin(z + w) = \sin z \cos w + \cos z \sin w,$$
and $\cos^2 z + \sin^2 z = 1$.

*Proof.* Put $E = e^{iz}$ and $F = e^{iw}$. By the addition formula of Section 2, $e^{-iz} = E^{-1}$ and $e^{i(z + w)} = EF$. Then
$$\cos z \cos w - \sin z \sin w = \frac{(E + E^{-1})(F + F^{-1})}{4} + \frac{(E - E^{-1})(F - F^{-1})}{4},$$
since $(2i)^2 = -4$. Expand the two products. The terms $EF^{-1}$ and $E^{-1}F$ cancel, and the rest is $(2EF + 2E^{-1}F^{-1})/4 = \cos(z + w)$. In the same way,
$$\sin z \cos w + \cos z \sin w = \frac{(E - E^{-1})(F + F^{-1}) + (E + E^{-1})(F - F^{-1})}{4i} = \frac{2EF - 2E^{-1}F^{-1}}{4i} = \sin(z + w).$$
For the last claim, put $w = -z$ in the first formula and use that $\cos$ is even and $\sin$ is odd: $1 = \cos 0 = \cos^2 z + \sin^2 z$. $\square$

**Theorem (Power series).** For $z \in \mathbb{C}$,
$$\cos z = \sum_{n=0}^{\infty} \frac{(-1)^n z^{2n}}{(2n)!}, \qquad \sin z = \sum_{n=0}^{\infty} \frac{(-1)^n z^{2n+1}}{(2n+1)!}, \qquad \sinh z = \sum_{n=0}^{\infty} \frac{z^{2n+1}}{(2n+1)!}.$$

*Proof.* The series $e^{iz} = \sum_m i^m z^m/m!$ and $e^{-iz} = \sum_m (-i)^m z^m/m!$ converge absolutely, so they can be added term by term. The coefficient $i^m + (-i)^m = (1 + (-1)^m)\, i^m$ is $0$ for odd $m$, and it is $2i^{2n} = 2(-1)^n$ for $m = 2n$. Divide by $2$ to get the series of $\cos z$. The coefficient $i^m - (-i)^m = (1 - (-1)^m)\, i^m$ is $0$ for even $m$, and it is $2i^{2n+1} = 2i(-1)^n$ for $m = 2n + 1$. Divide by $2i$ to get the series of $\sin z$. In the same way, $e^z - e^{-z} = \sum_m (1 - (-1)^m) z^m/m!$, and only the odd terms remain. $\square$

**Theorem (The real functions).** For $x \in \mathbb{R}$, the complex numbers $e^x$, $\cos x$, $\sin x$ and $\sinh x$ are real. So they are equal to the real numbers $\exp x$, $\cos x$, $\sin x$ and $\sinh x$, and
$$\exp x = \sum_{n=0}^{\infty} \frac{x^n}{n!}, \qquad \sin x = \sum_{n=0}^{\infty} \frac{(-1)^n x^{2n+1}}{(2n+1)!}, \qquad \sinh x = \frac{\exp x - \exp(-x)}{2} = \sum_{n=0}^{\infty} \frac{x^{2n+1}}{(2n+1)!}.$$

*Proof.* A complex number $u$ is real if and only if $\bar u = u$. For real $x$, $\bar x = x$. Section 2 gives $\overline{e^x} = e^{\bar x} = e^x$, so $e^x$ is real. The definitions give $\overline{\cos x} = \cos \bar x = \cos x$ and $\overline{\sin x} = \sin \bar x = \sin x$. Also $\overline{\sinh x} = (e^{x} - e^{-x})/2 = \sinh x$, since $e^x$ and $e^{-x}$ are real. A real number is equal to its real part, so each complex value is the cast of the real value.

For the series, the partial sums of $\sum x^n/n!$ are real. The map $\operatorname{Re}$ is continuous, so the real part of the limit is the limit of the real parts. This gives $\exp x = \sum x^n/n!$ as a series of real numbers. The same argument and the previous theorem give the series of $\sin x$ and of $\sinh x$. Finally $\sinh x = \operatorname{Re}\big((e^x - e^{-x})/2\big) = (\exp x - \exp(-x))/2$. $\square$

**Theorem (The real exponential).** For $x, y \in \mathbb{R}$, $\exp(x + y) = \exp x \exp y$, $\exp 0 = 1$ and $\exp x > 0$. For $x \ge 0$, $\exp x \ge 1 + x$. The function $\exp$ is strictly increasing on $\mathbb{R}$.

*Proof.* The cast $\mathbb{R} \to \mathbb{C}$ is a ring homomorphism, and $e^{x + y} = e^x e^y$ in $\mathbb{C}$ by Section 2. By the previous theorem, the three numbers are the casts of $\exp(x + y)$, $\exp x$ and $\exp y$, so the real identity holds. Next $e^0 = 1$. Then $\exp x = \exp(x/2)^2 \ge 0$, and $\exp x \ne 0$ because $e^x \ne 0$ by Section 2. So $\exp x > 0$. For $x \ge 0$, the series $\exp x = 1 + x + \sum_{n \ge 2} x^n/n!$ has nonnegative terms, so $\exp x \ge 1 + x$. Let $x < y$ and put $h = y - x > 0$. Then $\exp h \ge 1 + h > 1$ and $\exp x > 0$, so $\exp y = \exp x \exp h > \exp x$. $\square$

**Theorem (The real sine and the real hyperbolic sine).** For $x \in \mathbb{R}$, $|\sin x| \le 1$. The function $\sinh$ is odd and strictly increasing, and it is a bijection $\mathbb{R} \to \mathbb{R}$ with inverse $x \mapsto \log\big(x + \sqrt{x^2 + 1}\big)$.

*Proof.* By the addition formulas, $\cos^2 x + \sin^2 x = 1$, and both numbers are real. So $\sin^2 x \le 1$, and $|\sin x| \le 1$. The formula $\sinh x = (\exp x - \exp(-x))/2$ shows that $\sinh$ is odd. The function $x \mapsto \exp x$ is strictly increasing, and $x \mapsto -\exp(-x)$ is strictly increasing too, so $\sinh$ is strictly increasing and hence injective.

For the inverse, let $x \in \mathbb{R}$ and put $t = x + \sqrt{x^2 + 1}$. Then $t > 0$, since $\sqrt{x^2 + 1} > |x|$. Also $(\sqrt{x^2 + 1} + x)(\sqrt{x^2 + 1} - x) = 1$, so $1/t = \sqrt{x^2 + 1} - x$. Put $y = \log t$, so $\exp y = t$ by Volume 15, Chapter 5. Then $\exp(-y) = 1/t$ and
$$\sinh y = \frac{t - 1/t}{2} = \frac{2x}{2} = x.$$
So $\sinh$ is onto, and $y$ is the inverse image of $x$. $\square$

**Theorem (de Moivre).** For $n \in \mathbb{N}$ and $z \in \mathbb{C}$,
$$(\cos z + i \sin z)^n = \cos(nz) + i \sin(nz).$$

*Proof.* Euler's formula of Section 2 gives $\cos w + i \sin w = e^{iw}$ for every $w \in \mathbb{C}$. Next $(e^{iz})^n = e^{inz}$, by induction on $n$. For $n = 0$ both sides are $1$. If the claim holds for $n$, then $(e^{iz})^{n+1} = e^{inz} e^{iz} = e^{i(n+1)z}$ by the addition formula of Section 2. Apply Euler's formula with $w = z$ on the left and with $w = nz$ on the right. $\square$

For complex $z$ the numbers $\cos z$ and $\sin z$ are not the real and imaginary parts of $e^{iz}$, so the formula does not split into real and imaginary parts. An example below shows what to do instead.

::: mathlib
`Complex.cos_add_sin_mul_I_pow` · `Mathlib.Analysis.Complex.Trigonometric`

The statement is `(cos z + sin z * I) ^ n = cos (↑n * z) + sin (↑n * z) * I` for `n : ℕ` and `z : ℂ`, with the factor `I` on the right and the cast of `n` to `ℂ`. The step $(e^{iz})^n = e^{inz}$ is `Complex.exp_nat_mul : exp (↑n * x) = exp x ^ n`. The cases $n = 2$ and $n = 3$ are also stated directly, as `Complex.cos_two_mul`, `Complex.sin_two_mul`, `Complex.cos_three_mul` and `Complex.sin_three_mul`.

<?decl Complex.cos_add_sin_mul_I_pow?>
:::

The principal logarithm of $w \ne 0$ is $\log w = \log|w| + i \arg w$, where $\log|w|$ is the real logarithm and $\arg w \in (-\pi, \pi]$ is the argument of Section 2. Section 3 studies this function. Mathlib also puts $\log 0 = 0$.

**Lemma (A characterization of the logarithm).** Let $w \ne 0$, and let $a \in \mathbb{C}$ satisfy $e^a = w$ and $-\pi < \operatorname{Im} a \le \pi$. Then $a = \log w$.

*Proof.* First $e^{\log w} = w$. Indeed $e^{\log w} = e^{\log|w|} e^{i \arg w}$ by the addition formula. The first factor is $|w|$, by Volume 15, Chapter 5 and the theorem on the real functions. The definition of the argument gives $w = |w| e^{i \arg w}$. So $e^a = e^{\log w}$. By the theorem on periodicity of Section 2, $a - \log w = 2\pi i k$ for some $k \in \mathbb{Z}$. The imaginary parts of $a$ and of $\log w$ both lie in $(-\pi, \pi]$, so their difference $2\pi k$ lies in $(-2\pi, 2\pi)$. Hence $k = 0$. $\square$

**Theorem (Power series of the logarithm).** For $z \in \mathbb{C}$ with $|z| < 1$,
$$\log(1 + z) = \sum_{n=1}^{\infty} \frac{(-1)^{n+1} z^n}{n} = z - \frac{z^2}{2} + \frac{z^3}{3} - \cdots.$$

*Proof.* Step 1. Put $F(z) = \sum_{n \ge 1} (-1)^{n+1} z^n/n$. The coefficients have modulus $1/n$, and $(1/n)^{1/n} \to 1$, so the radius of convergence is $1$ by the formula of Cauchy and Hadamard (Volume 17, Chapter 7). On the disc $|z| < 1$, the series converges absolutely, and its sum $F$ is complex differentiable with the series of derivatives (Volume 17, Chapter 7):
$$F'(z) = \sum_{n \ge 1} (-1)^{n+1} z^{n-1} = \sum_{m \ge 0} (-z)^m = \frac{1}{1 + z}.$$

Step 2. Put $H(z) = (1 + z) e^{-F(z)}$ on the disc. The exponential is its own derivative, by the same theorem of Volume 17 applied to its series. By the product rule and the chain rule,
$$H'(z) = e^{-F(z)} - (1 + z) F'(z) e^{-F(z)} = 0.$$
The disc is convex, so $H$ is constant by the mean value inequality (Volume 17, Chapter 3). Since $H(0) = 1$, this gives $e^{F(z)} = 1 + z$ for $|z| < 1$.

Step 3. Fix $z$ with $|z| < 1$. For $t \in [0, 1]$ put $\varphi(t) = \operatorname{Im} F(tz)$. This is a continuous function with $\varphi(0) = 0$. By Step 2 and Section 2, $e^{F(tz)} = e^{\operatorname{Re} F(tz)} e^{i\varphi(t)} = 1 + tz$, so
$$\cos \varphi(t) = \operatorname{Re} e^{i\varphi(t)} = \frac{\operatorname{Re}(1 + tz)}{e^{\operatorname{Re} F(tz)}} > 0,$$
because $\operatorname{Re}(1 + tz) \ge 1 - t|z| > 0$. If $|\varphi(1)| \ge \pi/2$, the intermediate value theorem (Volume 15, Chapter 2) gives $t$ with $|\varphi(t)| = \pi/2$, and then $\cos\varphi(t) = 0$. This is a contradiction. So $|\operatorname{Im} F(z)| < \pi/2$.

Step 4. The number $w = 1 + z$ is not $0$, $e^{F(z)} = w$, and $\operatorname{Im} F(z) \in (-\pi, \pi]$. By the lemma, $F(z) = \log(1 + z)$. $\square$

::: mathlib
`Complex.hasSum_taylorSeries_log` · `Mathlib.Analysis.SpecialFunctions.Complex.LogBounds`

The statement is `‖z‖ < 1 → HasSum (fun n ↦ (-1) ^ (n + 1) * z ^ n / ↑n) (Complex.log (1 + z))`. The sum runs over all `n : ℕ`, also `n = 0`, where the term is `(-1) * 1 / 0 = 0` because division by zero gives `0` in Lean. Mathlib's proof writes $\log(1 + z) = \int_0^1 z/(1 + tz)\,dt$ (`Complex.log_eq_integral`) and bounds the remainder of the partial sums with `Complex.norm_log_sub_logTaylor_le`. The companion `Complex.hasSum_taylorSeries_neg_log` gives the series of $-\log(1 - z)$.

<?decl Complex.hasSum_taylorSeries_log?>
:::

### Examples

**Example.** Compute $\cos(\pi/3 + i \log 2)$. The addition formula and $\cos(iy) = \cosh y$, $\sin(iy) = i\sinh y$ give
$$\cos(a + ib) = \cos a \cosh b - i \sin a \sinh b.$$
For $b = \log 2$, $\cosh b = (2 + 1/2)/2 = 5/4$ and $\sinh b = (2 - 1/2)/2 = 3/4$. With $a = \pi/3$, $\cos a = 1/2$ and $\sin a = \sqrt 3/2$, so
$$\cos(\pi/3 + i\log 2) = \frac58 - \frac{3\sqrt 3}{8}\, i.$$

**Example.** The zeros of the complex cosine are the real numbers $\pi/2 + k\pi$, $k \in \mathbb{Z}$. Indeed $\cos z = 0$ means $e^{iz} = -e^{-iz}$, that is $e^{2iz} = -1 = e^{i\pi}$. By periodicity (Section 2), this holds if and only if $2iz - i\pi = 2\pi i k$ for some $k \in \mathbb{Z}$, that is $z = \pi/2 + k\pi$. So the cosine has no zeros outside $\mathbb{R}$.

**Example.** $\sin i = i\sinh 1 = i(e - e^{-1})/2 \approx 1.1752\, i$. So $|\sin i| > 1$. On the vertical line $\operatorname{Re} z = \pi/2$, the addition formula gives $\sin(\pi/2 + iy) = \cos(iy) = \cosh y$, a real number that tends to $\infty$ with $|y|$.

**Example.** The real exponential gives $2.5 < e < 3$ for $e = \exp 1$. The lower bound is the partial sum $1 + 1 + 1/2$ of a series with positive terms, together with the positive term $1/6$. For the upper bound, the tail estimate of Section 2 with $z = 1$ and $n = 3$ gives $e - 5/2 \le 4/(3! \cdot 3) = 2/9$, so $e \le 5/2 + 2/9 < 3$.

**Example.** For complex $z$, de Moivre with $n = 3$ gives $(c + is)^3 = \cos 3z + i \sin 3z$, with $c = \cos z$ and $s = \sin z$. Replace $z$ by $-z$: since $\cos$ is even and $\sin$ is odd, $(c - is)^3 = \cos 3z - i \sin 3z$. Half the sum and half the difference give
$$\cos 3z = c^3 - 3cs^2 = 4c^3 - 3c, \qquad \sin 3z = 3c^2 s - s^3 = 3s - 4s^3,$$
with $s^2 = 1 - c^2$ from the addition formulas.

**Example.** Put $z = -1/2$ in the series of the logarithm. Since $\arg(1/2) = 0$, $\log(1/2) = -\log 2$ is real, and
$$\log 2 = \sum_{n=1}^{\infty} \frac{1}{n\, 2^n} = \frac12 + \frac18 + \frac1{24} + \frac1{64} + \cdots \approx 0.693.$$
This series converges much faster than $\sum (-1)^{n+1}/n$, which also has the sum $\log 2$ by Abel's theorem of Chapter 2, Section 4.

**Counterexample.** At $z = -1$ the series is $-\sum 1/n$, which diverges. For $|z| > 1$ the terms do not tend to $0$.

### The library around it

The power series of the trigonometric and hyperbolic functions are in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Series`: `Complex.hasSum_cos`, `Complex.hasSum_sin`, `Complex.hasSum_sinh`, the real forms `Real.hasSum_cos`, `Real.hasSum_sin` and `Real.hasSum_sinh`, and the `tsum` forms such as `Complex.cos_eq_tsum` and `Real.sin_eq_tsum`. The addition formulas are `Complex.cos_add` and `Complex.sin_add`, and the relation of Pythagoras is `Complex.cos_sq_add_sin_sq`, with `Real.sin_sq_add_cos_sq` on $\mathbb{R}$. The conjugation rules are `Complex.exp_conj`, `Complex.cos_conj`, `Complex.sin_conj` and `Complex.sinh_conj`.

For the real functions, the theorems above are `Real.exp_pos`, `Real.exp_add`, `Real.exp_strictMono`, `Real.add_one_le_exp` (for every real $x$), `Real.abs_sin_le_one`, `Real.sinh_strictMono` and `Real.sinh_bijective`. The inverse of the hyperbolic sine is `Real.arsinh`. On $\mathbb{R}$, `Real.hasSum_pow_div_log_of_abs_lt_one` gives the series of $-\log(1 - x)$.

A common error is to expect `Real.sin x` to unfold to a series. It unfolds to `(Complex.sin ↑x).re`, and `Complex.ofReal_sin` moves the problem to `ℂ`.

### Exercises

1. (A) Show that $\cos z$ and $\sin z$ have no common zero in $\mathbb{C}$. Hint: the relation $\cos^2 z + \sin^2 z = 1$.
2. (A) Show that $\sinh x \ge x$ for $x \ge 0$. Hint: the series of $\sinh$.
3. (A) Compute $\sin(\pi/6 + i \log 3)$ in the form $a + ib$.
4. (B) Show that $\cos z$ is real if and only if $z$ is real or $\operatorname{Re} z \in \pi\mathbb{Z}$. Hint: the formula $\cos(a + ib) = \cos a \cosh b - i \sin a \sinh b$.
5. (B) Use de Moivre and the method of the example with $z$ and $-z$ to write $\cos 4z$ as a polynomial in $\cos z$.
6. (B) Show that $\sum_{n \ge 1} z^n/n = -\log(1 - z)$ for $|z| < 1$. Deduce that $\sum_{n \ge 1} \cos(n\theta)/(2^n n) = -\log|1 - e^{i\theta}/2|$ for real $\theta$.
7. (B) Show that $|\log(1 + z) - z| \le |z|^2/(2(1 - |z|))$ for $|z| < 1$. Hint: bound the terms with $n \ge 2$ by $|z|^n/2$.
8. (C) Show that $(1 + z/n)^n \to e^z$ for every $z \in \mathbb{C}$. Hint: for $n > 2|z|$, write $(1 + z/n)^n = e^{n\log(1 + z/n)}$, and use Exercise 7.

### Notes and history

The formula $(\cos z + i \sin z)^n = \cos nz + i \sin nz$ carries the name of de Moivre. Many textbooks call the series of $\log(1 + x)$ the Mercator series, after Nicholas Mercator.

### Reference

<?reference?>
