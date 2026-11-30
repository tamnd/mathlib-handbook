---
title: Northcott's theorem and Kronecker's theorem
kind: theory
modules:
  - Mathlib.NumberTheory.Height.NumberField
  - Mathlib.NumberTheory.MahlerMeasure
explains:
  E3: [NumberField.finite_setOfPred_mulHeight₁_le, Polynomial.pow_eq_one_of_mahlerMeasure_eq_one]
  E2: [NumberField.finite_setOfPred_logHeight₁_le, Polynomial.card_mahlerMeasure_le_prod, Polynomial.cyclotomic_mahlerMeasure_eq_one, Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one]
  E1: auto
lower:
  NumberField.finite_setOfPred_logHeight₁_le: "the form of Northcott theorem NumberField.finite_setOfPred_mulHeight₁_le for the logarithmic height, since the logarithm is increasing"
  Polynomial.card_mahlerMeasure_le_prod: "the quantitative form of Polynomial.finite_mahlerMeasure_le, a count of the integer points in the box of the coefficient bound"
  Polynomial.cyclotomic_mahlerMeasure_eq_one: "the converse direction of Kronecker theorem Polynomial.pow_eq_one_of_mahlerMeasure_eq_one: all roots of a cyclotomic polynomial lie on the unit circle"
  Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one: "the polynomial form of Kronecker theorem Polynomial.pow_eq_one_of_mahlerMeasure_eq_one: a root of unity of order n is a root of the n-th cyclotomic polynomial"
families: []
requires: [V11]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Northcott's theorem and Kronecker's theorem

### Overview

Section 8 defines the height $H(x)$ of an element $x$ of a number field $K$ and states two finiteness facts: there are only finitely many $x \in K$ of bounded height, and there are only finitely many integer polynomials of bounded degree and bounded Mahler measure. This section proves both facts in full and derives Kronecker's theorem from the second one.

The two finiteness theorems have the same structure. An algebraic number $x$ is a root of a polynomial with integer coefficients. If $x$ is small at all places, then the coefficients of this polynomial are small integers, and there are only finitely many such polynomials. Each polynomial has only finitely many roots. So there are only finitely many such $x$. The finite places control the denominator of $x$, and the infinite places control the size of the conjugates of $x$.

Kronecker's theorem is the extreme case. Let $\alpha$ be a root of an integer polynomial $p$ with Mahler measure $M(p) = 1$. All powers $\alpha^m$ are then roots of integer polynomials of the same degree with Mahler measure $1$. By finiteness, the powers take only finitely many values, so $\alpha$ is a root of unity. The theorem is the start of the study of small Mahler measures, and in this chapter it gives a second proof that the units of a number field with all conjugates on the unit circle are roots of unity.

### Definitions

Let $K$ be a number field. The infinite places $w$ of $K$ have the multiplicities $m_w \in \{1, 2\}$ of Section 13, and the finite places are the absolute values $\lvert x \rvert_{\mathfrak p} = N(\mathfrak p)^{-v_{\mathfrak p}(x)}$.

**Definition (Height).** The multiplicative height of $x \in K$ is
$$H(x) = \prod_{w \text{ infinite}} \max(1, w(x))^{m_w} \cdot \prod_{\mathfrak p} \max(1, \lvert x \rvert_{\mathfrak p}).$$
The logarithmic height is $h(x) = \log H(x)$.

In Lean, `Height.mulHeight₁` and `Height.logHeight₁` are defined for every field with admissible absolute values (Section 8), and `NumberField.mulHeight₁_eq` gives the formula above for a number field. The factor at a place is at least $1$, so $H(x) \geq 1$. Only finitely many finite factors differ from $1$, by Lemma 3 of Section 13.

**Definition (Denominator).** The denominator of $x \in K$ is the least positive integer $d$ with $dx \in \mathcal{O}_K$ (`Algebra.natDenominator`).

**Definition (Mahler measure).** For a complex polynomial $p = a \prod_{i=1}^n (X - \alpha_i)$ with $a \neq 0$, the Mahler measure is
$$M(p) = \lvert a \rvert \prod_{i=1}^n \max(1, \lvert \alpha_i \rvert).$$
In Lean, `Polynomial.mahlerMeasure` is defined by an integral over the unit circle, and `Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots` gives the product formula above. The measure is multiplicative (`Polynomial.mahlerMeasure_mul`), and $M(X - z) = \max(1, \lvert z \rvert)$ (`Polynomial.mahlerMeasure_X_sub_C`). For an integer polynomial, Mathlib applies `Polynomial.mahlerMeasure` to the image of $p$ in $\mathbb{C}[X]$.

### Theorems and proofs

#### Northcott's theorem

**Lemma 1 (Denominator bound).** For $x \in K$, the denominator $d$ of $x$ satisfies $d \leq H(x)$.

*Proof.* Let $\mathfrak b = \prod_{v_{\mathfrak p}(x) < 0} \mathfrak p^{-v_{\mathfrak p}(x)}$, the denominator ideal of $x$. Then $x\mathfrak b \subseteq \mathcal{O}_K$, since the exponent of each prime in $x\mathfrak b$ is at least $0$. The integer $N(\mathfrak b) = \lvert \mathcal{O}_K / \mathfrak b \rvert$ annihilates $\mathcal{O}_K/\mathfrak b$, so $N(\mathfrak b) \in \mathfrak b$, and $N(\mathfrak b) x \in x\mathfrak b \subseteq \mathcal{O}_K$. So $d \leq N(\mathfrak b)$. Now
$$N(\mathfrak b) = \prod_{v_{\mathfrak p}(x) < 0} N(\mathfrak p)^{-v_{\mathfrak p}(x)} = \prod_{\mathfrak p} \max(1, \lvert x \rvert_{\mathfrak p}),$$
which is the finite part of $H(x)$. The infinite part is at least $1$. $\square$

In Lean, Lemma 1 is `NumberField.natDenominator_le_mulHeight₁`.

**Lemma 2 (Finiteness of bounded integers).** For $C \in \mathbb{R}$, the set of $y \in \mathcal{O}_K$ with $\lvert \sigma(y) \rvert \leq C$ for each embedding $\sigma : K \to \mathbb{C}$ is finite.

*Proof.* Let $n = [K : \mathbb{Q}]$. For such $y$, the characteristic polynomial $\prod_\sigma (X - \sigma(y))$ has integer coefficients. Its coefficient of $X^{n-k}$ is $\pm$ the elementary symmetric function $e_k$ of the $\sigma(y)$, a sum of $\binom nk$ products of $k$ factors, so its absolute value is at most $\binom nk C^k$. There are only finitely many integer polynomials with these bounds, and each has at most $n$ roots. $\square$

In Lean, Lemma 2 is `NumberField.Embeddings.finite_of_norm_le`.

**Theorem (Northcott).** Let $K$ be a number field and $B \in \mathbb{R}$. Then the set $\{x \in K \mid H(x) \leq B\}$ is finite.

*Proof.* Let $H(x) \leq B$, and let $d$ be the denominator of $x$. By Lemma 1, $d \leq B$. Put $y = dx \in \mathcal{O}_K$. Let $\sigma$ be an embedding of $K$ and $w$ its place. Then
$$\lvert \sigma(y) \rvert = d\, w(x) \leq d \max(1, w(x)) \leq d \prod_{w'} \max(1, w'(x))^{m_{w'}}.$$
Lemma 1 and its proof bound $d$ by the finite part of $H(x)$, so $\lvert \sigma(y) \rvert \leq H(x) \leq B$. By Lemma 2, $y$ lies in a finite set $S$. So $x = y/d$ lies in the finite set $\{y/d \mid y \in S,\ 1 \leq d \leq B\}$. $\square$

::: mathlib
`NumberField.finite_setOfPred_mulHeight₁_le` · `Mathlib.NumberTheory.Height.NumberField`

The set is `{x | Height.mulHeight₁ x ≤ B}` and the conclusion is `Set.Finite`. The instance `NumberField.instNorthcottRealMulHeight₁` packs the theorem into the class `Northcott` of the order library, and the form for the logarithmic height is `NumberField.finite_setOfPred_logHeight₁_le`.

<?decl NumberField.finite_setOfPred_mulHeight₁_le?>
:::

**Corollary.** For $B \in \mathbb{R}$, the set $\{x \in K \mid h(x) \leq B\}$ is finite (`NumberField.finite_setOfPred_logHeight₁_le`).

*Proof.* Since $H(x) \geq 1 > 0$ and the logarithm is increasing, $h(x) \leq B$ if and only if $H(x) \leq e^B$. $\square$

**Example.** For $K = \mathbb{Q}$, $H(a/b) = \max(\lvert a \rvert, b)$ for $a/b$ in lowest terms with $b > 0$ (`Rat.mulHeight₁_eq_max`). The rational numbers with $H(x) \leq 2$ are $0, \pm1, \pm2, \pm\frac12$, seven numbers. The bound of the proof is coarser: $d \leq 2$ and $\lvert dx \rvert \leq 2$ give the candidates $y/d$ with $\lvert y \rvert \leq 2$ and $d \in \{1, 2\}$.

#### Integer polynomials of bounded Mahler measure

**Lemma 3 (Coefficient bound).** Let $p = \sum_k a_k X^k$ be a complex polynomial of degree $n$. Then $\lvert a_k \rvert \leq \binom nk M(p)$ for each $k$.

*Proof.* Write $p = a \prod_{i=1}^n (X - \alpha_i)$. Then $a_{n-k} = (-1)^k a\, e_k(\alpha_1, \dots, \alpha_n)$, where $e_k$ is the sum of the $\binom nk$ products of $k$ distinct roots. Each such product satisfies $\lvert \alpha_{i_1} \cdots \alpha_{i_k} \rvert \leq \prod_{i=1}^n \max(1, \lvert \alpha_i \rvert)$, because each factor on the right is at least $1$ and at least the matching factor on the left. So $\lvert a_{n-k} \rvert \leq \binom nk \lvert a \rvert \prod_i \max(1, \lvert \alpha_i \rvert) = \binom nk M(p)$. Since $\binom{n}{n-k} = \binom nk$, this is the claim. $\square$

In Lean, Lemma 3 is `Polynomial.norm_coeff_le_choose_mul_mahlerMeasure`.

**Proposition 4.** For $n \in \mathbb{N}$ and $B \geq 0$, the set of $p \in \mathbb{Z}[X]$ with $\deg p \leq n$ and $M(p) \leq B$ is finite, and it has at most $\prod_{i=0}^n (2\lfloor \binom ni B \rfloor + 1)$ elements.

*Proof.* By Lemma 3, the coefficient $a_i$ is an integer with $\lvert a_i \rvert \leq \binom ni B$. There are $2\lfloor \binom ni B \rfloor + 1$ such integers, and $n + 1$ coefficients. $\square$

The finiteness is `Polynomial.finite_mahlerMeasure_le` of Section 8, and the count is `Polynomial.card_mahlerMeasure_le_prod`. The proof in Mathlib puts the coefficients in the box `Polynomial.boxPoly`.

**Lemma 5.** Let $p \in \mathbb{Z}[X]$ be nonzero with roots $\alpha_1, \dots, \alpha_n$ and leading coefficient $a$. Then $M(p) \geq 1$, and $M(p) = 1$ if and only if $\lvert a \rvert = 1$ and $\lvert \alpha_i \rvert \leq 1$ for each $i$.

*Proof.* The integer $a$ is nonzero, so $\lvert a \rvert \geq 1$, and each factor $\max(1, \lvert \alpha_i \rvert)$ is at least $1$. A product of factors that are at least $1$ is $1$ exactly when each factor is $1$. $\square$

The inequality is `Polynomial.one_le_mahlerMeasure_of_ne_zero`.

#### Kronecker's theorem

**Theorem (Kronecker).** Let $p \in \mathbb{Z}[X]$ with $M(p) = 1$, and let $z \in \mathbb{C}$ be a nonzero root of $p$. Then $z^m = 1$ for some $m > 0$.

*Proof.* Write $p = a \prod_{i=1}^n (X - \alpha_i)$ over $\mathbb{C}$. By Lemma 5, $a = \pm 1$ and $\lvert \alpha_i \rvert \leq 1$ for each $i$. For $k \geq 1$, let
$$p_k = a \prod_{i=1}^n (X - \alpha_i^k).$$
The coefficients of $p_k$ are $\pm a$ times the elementary symmetric functions of the $\alpha_i^k$. These are symmetric polynomials with integer coefficients in $\alpha_1, \dots, \alpha_n$. By the theorem on symmetric polynomials, they are integer polynomials in the elementary symmetric functions $e_j(\alpha) = \pm a_{n-j}/a$, which are integers because $a = \pm 1$. So $p_k \in \mathbb{Z}[X]$. It has degree $n$, and $M(p_k) = \prod_i \max(1, \lvert \alpha_i \rvert^k) = 1$.

By Proposition 4, the polynomials $p_k$ for $k \geq 1$ lie in a finite set. So their roots lie in a finite set $R$. The number $z$ is one of the $\alpha_i$, so $z^k$ is a root of $p_k$, and $z^k \in R$ for each $k \geq 1$. Two powers agree: $z^k = z^l$ with $k < l$. Since $z \neq 0$, $z^{l - k} = 1$. $\square$

::: mathlib
`Polynomial.pow_eq_one_of_mahlerMeasure_eq_one` · `Mathlib.NumberTheory.MahlerMeasure`

The hypothesis is the Mahler measure of the image of $p$ in $\mathbb{C}[X]$, and the root $z$ is a member of the multiset `p.aroots ℂ`. The conclusion is `∃ n, 0 < n ∧ z ^ n = 1`. The proof in Mathlib follows the proof above, with the finiteness `Polynomial.finite_mahlerMeasure_le`.

<?decl Polynomial.pow_eq_one_of_mahlerMeasure_eq_one?>
:::

**Proposition 6.** For each $n$, the cyclotomic polynomial $\Phi_n$ has $M(\Phi_n) = 1$ (`Polynomial.cyclotomic_mahlerMeasure_eq_one`).

*Proof.* The polynomial $\Phi_n$ is monic (`Polynomial.cyclotomic.monic`), and its roots are the primitive $n$-th roots of unity, which have absolute value $1$. So each factor of $M(\Phi_n)$ is $1$. $\square$

**Corollary 7.** Let $p \in \mathbb{Z}[X]$ with $M(p) = 1$. If $p$ is not constant and $X \nmid p$, then $\Phi_n \mid p$ for some $n > 0$ (`Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`).

*Proof.* The polynomial $p$ has a complex root $z$, and $z \neq 0$ because $p(0) \neq 0$. By Kronecker's theorem, $z$ is a primitive $n$-th root of unity for some $n > 0$. The polynomial $\Phi_n$ is the minimal polynomial of $z$ over $\mathbb{Z}$ (`Polynomial.cyclotomic_eq_minpoly`), so it divides each integer polynomial with the root $z$. $\square$

So an integer polynomial with $M(p) = 1$ is $\pm X^k$ times a product of cyclotomic polynomials. Together with Proposition 6, this describes all integer polynomials with Mahler measure $1$.

### Examples

**Example.** The polynomial $p = X^2 + X + 1 = \Phi_3$ has the roots $\omega$ and $\omega^2$, with $\omega = e^{2\pi i/3}$, and $M(p) = 1$. Kronecker's theorem gives $\omega^3 = 1$. The polynomials of the proof are $p_1 = p_2 = p$ and $p_3 = (X - 1)^2$.

**Example.** The polynomial $p = X^2 - X - 1$ has the roots $\varphi = \frac{1 + \sqrt5}{2}$ and $-\varphi^{-1}$, so $M(p) = \varphi \approx 1.618$. In $K = \mathbb{Q}(\sqrt5)$, the unit $\varphi$ has $H(\varphi) = \varphi$: the two infinite places give $\max(1, \varphi) = \varphi$ and $\max(1, \varphi^{-1}) = 1$, and the finite places give $1$. The powers $\varphi^k$ have the heights $\varphi^k$, which tend to infinity, so the units of $K$ are not a set of bounded height.

**Counterexample.** The number $z = \frac{3 + 4i}{5}$ has $\lvert z \rvert = 1$ and $\lvert \bar z \rvert = 1$, but it is not a root of unity. Its minimal polynomial over $\mathbb{Z}$ is $5X^2 - 6X + 5$, with leading coefficient $5$, so $M = 5$. Kronecker's theorem needs both the roots on or in the unit circle and a leading coefficient $\pm 1$, that is, $z$ must be an algebraic integer.

**Counterexample.** Northcott's theorem fails for an infinite extension of $\mathbb{Q}$. Let $x_k = 2^{1/k}$ and $K_k = \mathbb{Q}(x_k)$, of degree $k$. The $k$ conjugates of $x_k$ have absolute value $2^{1/k}$ and $x_k$ is an algebraic integer, so $H(x_k) = 2$ in $K_k$. The absolute height $H(x_k)^{1/k} = 2^{1/k}$ does not depend on the field that contains $x_k$, and it is at most $2$ for all $k$. So the field of all algebraic numbers has infinitely many elements of absolute height at most $2$.

### The library around it

The modules `Mathlib.NumberTheory.Height.NumberField` and `Mathlib.NumberTheory.MahlerMeasure` hold the results of this section. Section 8 treats the general theory of heights: admissible families of absolute values, heights of tuples and of points of projective space, and the heights of points on elliptic curves. There the finiteness of the torsion of an elliptic curve over a number field comes from the theorem of Northcott of this section.

The analytic side of the Mahler measure is in `Mathlib.Analysis.Polynomial.MahlerMeasure`: the definition by the integral of $\log \lvert p \rvert$ over the unit circle, the formula with the roots, the multiplicativity and the bound $M(p) \leq \sum_k \lvert a_k \rvert$ (`Polynomial.mahlerMeasure_le_sum_norm_coeff`). The bound $\lvert a \rvert \leq M(p)$ for the leading coefficient is `Polynomial.leadingCoeff_le_mahlerMeasure`.

For a number field, Kronecker's theorem has a form with embeddings: an algebraic integer $x \in K$ with $\lvert \sigma(x) \rvert = 1$ for each embedding $\sigma$ is a root of unity (`NumberField.Embeddings.pow_eq_one_of_norm_eq_one`). The form with $\lvert \sigma(x) \rvert \leq 1$ and $x \neq 0$ is `NumberField.Embeddings.pow_eq_one_of_norm_le_one`. These forms use Lemma 2 in place of Proposition 4. Section 10 uses them to find the kernel of the logarithmic embedding of the units.

### Exercises

1. (A) List the rational numbers $x$ with $H(x) \leq 3$.
2. (A) Compute $M(2X^2 - 3X + 1)$ and $M(X^3 - 2)$.
3. (A) Check Lemma 3 for $p = (X - 2)^3$: compute the coefficients and $M(p)$.
4. (B) Show that $M(p) = M(X^n p(1/X))$ for $p \in \mathbb{C}[X]$ of degree $n$ with $p(0) \neq 0$.
5. (B) Let $x \in K$ be nonzero. Show that $H(x^k) = H(x)^k$ for $k \geq 1$, and that $H(x^{-1}) = H(x)$. Use the product formula of Section 13 for the second statement.
6. (B) Show that $x \in K^\times$ has $H(x) = 1$ if and only if $x$ is a root of unity. Use Northcott's theorem on the powers of $x$.
7. (B) Let $p \in \mathbb{Z}[X]$ be monic and irreducible, with all roots on the unit circle. Show that $p$ is a cyclotomic polynomial.
8. (C) Let $\alpha$ be an algebraic integer of degree $n$ with minimal polynomial $p$. Show that $H(\alpha) = M(p)$ in $K = \mathbb{Q}(\alpha)$.

### Notes and history

The proofs of this section follow Bombieri and Gubler, *Heights in Diophantine Geometry*, Chapter 1. Northcott proved the finiteness theorem for the points of projective space of bounded degree and bounded height, and the theorem of this section is the case of the affine line over a fixed field. Lehmer asked whether $M(p)$ is bounded away from $1$ for the integer polynomials with $M(p) > 1$. The smallest known value is the Mahler measure of Lehmer's polynomial $X^{10} + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1$, about $1.17628$. The question is open.

### Reference

<?reference?>
