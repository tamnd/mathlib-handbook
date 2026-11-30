---
title: Integration by parts for functions of bounded variation
kind: theory
modules:
  - Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
explains:
  E3: [BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub]
  E2: [BoundedVariationOn.vectorMeasure_bilinear_comp_eq, BoundedVariationOn.setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub]
  E1: auto
lower:
  BoundedVariationOn.vectorMeasure_bilinear_comp_eq: "the product rule for Stieltjes vector measures, a reformulation of BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub as an equality of measures through MeasureTheory.VectorMeasure.ext_of_Icc"
  BoundedVariationOn.setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub: "the special case of BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub where the pairing is the scalar multiplication"
families: []
requires: [V16, V18.C03, V18.C05, V18.C06, V18.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Integration by parts for functions of bounded variation

### Overview

For two continuously differentiable functions on $[a, b]$, integration by parts is the formula
$$\int_a^b f \, g' \, dx = f(b) g(b) - f(a) g(a) - \int_a^b f' g \, dx$$
of Chapter 8. In the language of Stieltjes integrals it reads $\int f \, dg = f g \big|_a^b - \int g \, df$. The Stieltjes form makes sense for functions of bounded variation, which can jump. But at a common jump of $f$ and $g$ the naive formula is false, and the second example below shows this. The correct formula uses the left limit $f(x^-)$ in one integral and the right limit $g(x^+)$ in the other.

This section proves the formula in full for functions with values in Banach spaces and a continuous bilinear pairing $B$. The proof is a computation with the theorem of Fubini for vector measures of Section 4: both integrals are the measure of a triangle in the square $[a, b]^2$. As a consequence, the vector measure of the product $B(f, g)$ satisfies a product rule. The scalar form, with real $f$, is a special case.

### Definitions

Let $E$, $F$ and $G$ be real Banach spaces and $B : E \times F \to G$ a continuous bilinear map. Let $f : \mathbb{R} \to E$ and $g : \mathbb{R} \to F$ be of bounded variation on $\mathbb{R}$. Such a function has a left limit $f(x^-)$ and a right limit $f(x^+)$ at each point. Section 3 of this chapter defines its vector measure $df$, with the values
$$df([a, b]) = f(b^+) - f(a^-), \qquad df((a, b]) = f(b^+) - f(a^+), \qquad df(\{a\}) = f(a^+) - f(a^-)$$
for $a \le b$. The variation of $df$ is a finite measure. The functions $x \mapsto f(x^-)$ and $x \mapsto f(x^+)$ are again of bounded variation, so they are bounded and Borel measurable. So they are integrable against $dg$ for the variation of $dg$.

As in Section 4, $\int_A B(h, dg)$ is the integral of an $E$-valued function $h$ against $dg$ with the pairing $B$, and $\int_A B(df, k)$ is the integral of an $F$-valued $k$ against $df$ with the pairing in the other order. Two facts of Section 4 are used. First, for a constant $c \in F$ and a measurable $A$, $\int_A B(df, c) = B(df(A), c)$, and in the same way $\int_A B(c', dg) = B(c', dg(A))$ for $c' \in E$. Second, the theorem of Fubini: for a bounded measurable real function $\varphi$ on $[a, b]^2$,
$$\int_{[a, b]} B\Big(df(x), \int_{[a, b]} \varphi(x, y) \, dg(y)\Big) = \int_{[a, b]} B\Big(\int_{[a, b]} \varphi(x, y) \, df(x), dg(y)\Big).$$

### Theorems and proofs

**Theorem (Integration by parts).** Let $f$, $g$ and $B$ be as above, and let $a \le b$. Then
$$\int_{[a, b]} B(f(x^-), dg) = B(f(b^+), g(b^+)) - B(f(a^-), g(a^-)) - \int_{[a, b]} B(df, g(x^+)).$$

::: mathlib
`BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub` · `Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts`

The hypotheses are `BoundedVariationOn f Set.univ` and `BoundedVariationOn g Set.univ`, and the measures are `hf.vectorMeasure` and `hg.vectorMeasure`. The pairing is `B : E →L[ℝ] F →L[ℝ] G`, and the second integral uses `B.flip`. The limits are `Function.leftLim` and `Function.rightLim`. The space of the variable is a densely ordered, second countable linear order with compact closed intervals, for example $\mathbb{R}$.

<?decl BoundedVariationOn.setIntegral_Icc_leftLim_vectorMeasure_eq_sub?>
:::

The idea is to compute one double integral in two ways. Let $T = \{(x, y) \in [a, b]^2 : y \le x\}$ be a triangle. Integrate its indicator first in $y$ against $dg$, then in $x$ against $df$, and compare with the other order.

*Proof.* Step 1: Fubini. Apply the theorem of Fubini of Section 4 to $\varphi = \mathbf{1}_T$, which is bounded and measurable. For $x \in [a, b]$, the inner integral in $y$ is $dg([a, x]) = g(x^+) - g(a^-)$. For $y \in [a, b]$, the inner integral in $x$ is $df([y, b]) = f(b^+) - f(y^-)$. So
$$\int_{[a, b]} B\big(df, g(x^+) - g(a^-)\big) = \int_{[a, b]} B\big(f(b^+) - f(y^-), dg(y)\big).$$

Step 2: the constant terms. The integral is linear, and the integral of a constant is the value of the measure. So the left side is
$$\int_{[a, b]} B(df, g(x^+)) - B\big(f(b^+) - f(a^-), g(a^-)\big),$$
since $df([a, b]) = f(b^+) - f(a^-)$. In the same way, the right side is
$$B\big(f(b^+), g(b^+) - g(a^-)\big) - \int_{[a, b]} B(f(y^-), dg(y)).$$

Step 3: rearrange. Put the two integrals on one side and expand $B$ by bilinearity. The terms $B(f(b^+), g(a^-))$ cancel, and what remains is
$$\int_{[a, b]} B(f(x^-), dg) = B(f(b^+), g(b^+)) - B(f(a^-), g(a^-)) - \int_{[a, b]} B(df, g(x^+)). \qquad \square$$

The hypothesis of bounded variation on all of $\mathbb{R}$ is not a restriction. A function of bounded variation on $[a, b]$ extends to $\mathbb{R}$ by the constant $f(a)$ on the left and $f(b)$ on the right, and the extension has the same limits inside $(a, b)$.

**Proposition (Product rule).** Let $f$, $g$ and $B$ be as above, and let $h(x) = B(f(x), g(x))$. Then $h$ is of bounded variation, and
$$dh = B(df, g(x^+)) + B(f(x^-), dg)$$
as vector measures: $dh(A) = \int_A B(df, g(x^+)) + \int_A B(f(x^-), dg)$ for each Borel set $A$.

*Proof.* The function $h$ is of bounded variation because $B$ is bilinear and bounded on bounded sets. Since $B$ is continuous, $h(x^\pm) = B(f(x^\pm), g(x^\pm))$. So $dh([a, b]) = B(f(b^+), g(b^+)) - B(f(a^-), g(a^-))$, and the theorem says that the right side has the same value on $[a, b]$. The closed intervals form a π-system that generates the Borel sets, and $\mathbb{R}$ is the increasing union of the intervals $[-n, n]$. So two vector measures that agree on closed intervals are equal. $\square$

**Corollary.** Let $f : \mathbb{R} \to \mathbb{R}$ and $g : \mathbb{R} \to F$ be of bounded variation, and let $a \le b$. Then
$$\int_{[a, b]} f(x^-) \, dg = f(b^+) g(b^+) - f(a^-) g(a^-) - \int_{[a, b]} g(x^+) \, df.$$

*Proof.* Apply the theorem with $E = \mathbb{R}$ and the scalar multiplication $B(t, v) = t v$. $\square$

### Examples

**Example (Smooth functions).** Let $f$ and $g$ be real and continuously differentiable, with $f'$ and $g'$ integrable on $\mathbb{R}$. Then $f$ and $g$ are continuous, so $f(x^\pm) = f(x)$. The measure $df$ is $f' \lambda$, since both vector measures give $f(b) - f(a)$ on $[a, b]$ by the fundamental theorem of calculus of Chapter 8. So the corollary becomes $\int_a^b f g' \, dx = f(b) g(b) - f(a) g(a) - \int_a^b f' g \, dx$, the classical formula.

**Example (A common jump).** Let $H = \mathbf{1}_{[0, \infty)}$ and take $f = g = H$ on $[a, b] = [-1, 1]$. Then $dH = \delta_0$, $H(0^-) = 0$ and $H(0^+) = 1$. The left side of the corollary is $\int_{[-1, 1]} H(x^-) \, dH = H(0^-) = 0$. The right side is $H(1^+)^2 - H((-1)^-)^2 - H(0^+) = 1 - 0 - 1 = 0$. The formula holds. The naive formula with the values $H(x)$ in both integrals fails: $\int_{[-1, 1]} H \, dH = H(0) = 1$, so it would claim $1 = 1 - 0 - 1$, which is false.

**Example (Squares).** Let $f$ be real and of bounded variation, and take $g = f$ with the product of real numbers. The product rule gives $d(f^2) = (f(x^+) + f(x^-)) \, df$. At a jump point $c$, the mass of $d(f^2)$ is $f(c^+)^2 - f(c^-)^2$, and the right side gives $(f(c^+) + f(c^-))(f(c^+) - f(c^-))$, the same number. For continuous $f$ the formula is $d(f^2) = 2 f \, df$, the chain rule for Stieltjes measures.

### The library around it

- `BoundedVariationOn.vectorMeasure_bilinear_comp_eq`: the product rule, as the equality of `(hf.bilinear_comp hg B).vectorMeasure` with the sum of two vector measures with densities. The variant with $f(x^+)$ and $g(x^-)$ is `BoundedVariationOn.vectorMeasure_bilinear_comp_eq'`.
- `BoundedVariationOn.setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub`: the corollary, for a real $f$, with the notations `∂•` and `∂<•` of Section 4.
- `BoundedVariationOn.setIntegral_leftLim_vectorMeasure_eq_sub`: the formula on an arbitrary set $s$, with the boundary term $dh(s)$.
- `BoundedVariationOn.setIntegral_Ioc_leftLim_vectorMeasure_eq_sub`: the formula on $(a, b]$, with $f(a^+)$ and $g(a^+)$ in the boundary term. Section 4 states the form `BoundedVariationOn.setIntegral_Icc_rightLim_vectorMeasure_eq_sub` with the limits exchanged.
- `BoundedVariationOn.setIntegral_Icc_rightLim_sub_leftLim_eq`: Step 1 of the proof.
- `MeasureTheory.VectorMeasure.ext_of_Icc`: two vector measures that agree on closed intervals are equal.
- `MeasureTheory.VectorMeasure.integral_integral_smul_swap`: the theorem of Fubini used in Step 1.

### Exercises

1. (A) Let $f(x) = x$ and $g = H$, the function of the second example. Check the corollary on $[-1, 1]$ by computing both sides.
2. (A) Let $f$ be real and of bounded variation. Show that $\int_{[a, b]} f(x^-) \, df + \int_{[a, b]} f(x^+) \, df = f(b^+)^2 - f(a^-)^2$.
3. (B) Prove the form of the theorem with $f(x^+)$ against $dg$ and $g(x^-)$ against $df$. Apply the theorem to $g$, $f$ and the bilinear map $(y, x) \mapsto B(x, y)$.
4. (B) Prove the formula on $(a, b]$: $\int_{(a, b]} B(f(x^-), dg) = B(f(b^+), g(b^+)) - B(f(a^+), g(a^+)) - \int_{(a, b]} B(df, g(x^+))$. Use the product rule and $dh((a, b]) = h(b^+) - h(a^+)$.
5. (B) Let $f$ be real, increasing and bounded. Use Exercise 2 to show $\int_{[a, b]} f(x^-) \, df \le \frac{1}{2} (f(b^+)^2 - f(a^-)^2) \le \int_{[a, b]} f(x^+) \, df$.
6. (C) Let $f$ be real and of bounded variation. Show that $\int_{[a, b]} (f(x^+) - f(x^-)) \, df = \sum_{c} (f(c^+) - f(c^-))^2$, where the sum is over the countably many jump points $c \in [a, b]$.

### Notes and history

Integration by parts for Stieltjes integrals is a standard part of the theory of functions of bounded variation, and the textbooks state it with one-sided limits or with normalized functions. The book of Folland, *Real Analysis*, Section 3.5, gives the scalar form with a proof by the theorem of Fubini on a triangle, as here. The form with a bilinear pairing covers the product of real functions, the product of a scalar and a vector, and the inner product of a Hilbert space in one statement.

### Reference

<?reference?>
