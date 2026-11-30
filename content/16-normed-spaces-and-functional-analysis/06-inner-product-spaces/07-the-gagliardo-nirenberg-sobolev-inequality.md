---
title: The Gagliardo-Nirenberg-Sobolev inequality
kind: theory
modules:
  - Mathlib.Analysis.FunctionalSpaces.SobolevInequality
explains:
  E3: [MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq]
  E2: [MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one, MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner, MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le]
  E1: auto
lower:
  MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one: "the case p = 1 of MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq, and the first step of its proof"
  MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner: "the form of MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq for a Hilbert space as codomain, the second step of its proof"
  MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le: "a corollary of MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq for a function with bounded support and a smaller exponent"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Gagliardo-Nirenberg-Sobolev inequality

### Overview

A function on $\mathbb{R}^n$ with compact support is controlled by its derivative. In dimension $1$ this is the fundamental theorem of calculus: $|u(x)| \le \int_{\mathbb{R}} |u'|$. In dimension $n \ge 2$ the integral of $|Du|$ does not bound the supremum of $|u|$, but it bounds an $L^q$ norm of $u$ for one exponent $q$. The inequality of Gagliardo, Nirenberg and Sobolev says that
$$\|u\|_{L^{p^*}} \le C\, \|Du\|_{L^p}, \qquad \frac{1}{p^*} = \frac{1}{p} - \frac{1}{n},$$
for $1 \le p < n$ and each $C^1$ function $u$ with compact support. The constant $C$ depends on $n$ and $p$, not on $u$. This inequality is the first embedding theorem of the theory of Sobolev spaces: it says that a function with $p$ times integrable derivatives is $p^*$ times integrable, and $p^* > p$.

The exponent $p^*$ is forced by scaling. For $\lambda > 0$ put $u_\lambda(x) = u(\lambda x)$. Then $\|u_\lambda\|_{q} = \lambda^{-n/q}\|u\|_q$ and $\|Du_\lambda\|_p = \lambda^{1 - n/p}\|Du\|_p$. An inequality $\|u_\lambda\|_q \le C\|Du_\lambda\|_p$ for all $\lambda$ needs $-n/q = 1 - n/p$, which is $1/q = 1/p - 1/n$.

The proof has two steps. The first step is the case $p = 1$, due to Gagliardo and Nirenberg, with $p^* = n/(n - 1)$. It multiplies the $n$ one dimensional bounds along the coordinate directions and integrates the product with a lemma on products of functions of $n - 1$ variables. The second step applies the first step to a power $|u|^\gamma$ and uses the inequality of Hölder. This section proves both steps. It uses the integral of Lebesgue, the theorem of Fubini and Tonelli and the inequality of Hölder from measure theory. These are outside the subject of this volume and standard.

### Definitions

The section uses no new definition. It works with the norms
$$\|u\|_q = \Big(\int_{E} |u(x)|^q \,d\mu(x)\Big)^{1/q}, \qquad \|Du\|_p = \Big(\int_E \|Du(x)\|^p \,d\mu(x)\Big)^{1/p},$$
where $\|Du(x)\|$ is the operator norm of Chapter 2 of the derivative $Du(x) : E \to F$. For a finite dimensional real normed space $E$, a *Haar measure* is a nonzero translation invariant measure on $E$ that is finite on compact sets. Lebesgue measure on $\mathbb{R}^n$ is one. Each other Haar measure on $\mathbb{R}^n$ is $c\lambda$ for a constant $c > 0$, a standard fact of measure theory.

Mathlib uses the extended norm `MeasureTheory.eLpNorm u q μ`, with values in $[0, \infty]$. For $q = 0$ it is $0$ by convention. This convention makes the statements below true in some degenerate cases, as the Mathlib box explains.

### Theorems and proofs

The proof needs a lemma on integrals of products. For $x \in \mathbb{R}^n$ and $1 \le i \le n$, write $\hat{x}_i \in \mathbb{R}^{n-1}$ for $x$ without its coordinate $i$.

**Lemma (Gagliardo).** Let $n \ge 2$ and let $g_1, \dots, g_n : \mathbb{R}^{n-1} \to [0, \infty]$ be measurable. Then
$$\int_{\mathbb{R}^n} \prod_{i=1}^n g_i(\hat{x}_i)^{1/(n-1)} \,dx \le \prod_{i=1}^n \Big(\int_{\mathbb{R}^{n-1}} g_i\Big)^{1/(n-1)}.$$

*Proof.* By induction on $n$. For $n = 2$ the exponent is $1$, and $g_1(\hat{x}_1) g_2(\hat{x}_2) = g_1(x_2) g_2(x_1)$. Tonelli gives $\int\int g_1(x_2) g_2(x_1)\,dx_1\,dx_2 = \int g_1 \int g_2$, with equality.

Assume the lemma for $n$, and let $g_1, \dots, g_{n+1}$ be functions of $n$ variables, with $g_i(\hat{x}_i)$ for $x \in \mathbb{R}^{n+1}$. The factor $g_{n+1}(\hat{x}_{n+1})$ does not depend on $x_{n+1}$. Integrate first in $x_{n+1}$. The inequality of Hölder for $n$ functions, each with the exponent $n$, gives
$$\int_{\mathbb{R}} \prod_{i=1}^{n+1} g_i^{1/n}\,dx_{n+1} \le g_{n+1}(\hat{x}_{n+1})^{1/n} \prod_{i=1}^{n} h_i^{1/n}, \qquad h_i = \int_{\mathbb{R}} g_i(\hat{x}_i)\,dx_{n+1}.$$
For $i \le n$, the function $h_i$ depends on the $n - 1$ coordinates of $(x_1, \dots, x_n)$ other than $x_i$. Now integrate over $(x_1, \dots, x_n) \in \mathbb{R}^n$. The inequality of Hölder with the exponents $n$ and $n/(n-1)$ gives
$$\int_{\mathbb{R}^n} g_{n+1}^{1/n} \prod_{i=1}^n h_i^{1/n} \le \Big(\int_{\mathbb{R}^n} g_{n+1}\Big)^{1/n} \Big(\int_{\mathbb{R}^n} \prod_{i=1}^n h_i^{1/(n-1)}\Big)^{(n-1)/n}.$$
The induction hypothesis for $h_1, \dots, h_n$ bounds the last integral by $\prod_{i \le n} (\int h_i)^{1/(n-1)}$. By Tonelli, $\int_{\mathbb{R}^{n-1}} h_i = \int_{\mathbb{R}^n} g_i$. So the whole integral is at most $\prod_{i=1}^{n+1} (\int g_i)^{1/n}$, which is the lemma for $n + 1$. $\square$

**Proposition (the case $p = 1$).** Let $n \ge 2$, let $F$ be a real normed space and let $u : \mathbb{R}^n \to F$ be $C^1$ with compact support. Then
$$\|u\|_{n/(n-1)} \le \|Du\|_1,$$
where $\mathbb{R}^n$ has the Euclidean norm and Lebesgue measure.

*Proof.* Fix $x$ and $i$. The function $t \mapsto u(x + t e_i)$ is $C^1$ and vanishes for $t$ small enough, since the support of $u$ is compact. The fundamental theorem of calculus gives
$$|u(x)| = \Big|\int_{-\infty}^{0} \partial_i u(x + t e_i)\,dt\Big| \le \int_{\mathbb{R}} \|Du(x + t e_i)\|\,dt =: g_i(\hat{x}_i),$$
because $|\partial_i u(y)| = |Du(y) e_i| \le \|Du(y)\|$ and $|e_i| = 1$. The right side does not depend on $x_i$. Multiply the $n$ bounds and take the power $1/(n-1)$:
$$|u(x)|^{n/(n-1)} \le \prod_{i=1}^n g_i(\hat{x}_i)^{1/(n-1)}.$$
Integrate over $\mathbb{R}^n$ and apply the lemma of Gagliardo. By Tonelli, $\int_{\mathbb{R}^{n-1}} g_i = \int_{\mathbb{R}^n}\|Du\| = \|Du\|_1$ for each $i$. So $\int |u|^{n/(n-1)} \le \|Du\|_1^{n/(n-1)}$. Take the power $(n-1)/n$. $\square$

The Mathlib form of this proposition allows any Haar measure on any finite dimensional space $E$ and any normed space $F$ as codomain. The constant changes with the measure, as the proof of the theorem below shows.

::: mathlib
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` · `Mathlib.Analysis.FunctionalSpaces.SobolevInequality`

`eLpNorm_le_eLpNorm_fderiv_one μ (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) (hp : NNReal.HolderConjugate (finrank ℝ E) p) : eLpNorm u p μ ≤ eLpNormLESNormFDerivOneConst μ p * eLpNorm (fderiv ℝ u) 1 μ`. The hypothesis `HolderConjugate` says $1/n + 1/p = 1$, so $p = n/(n-1)$. The codomain `F` is any real normed space. The lemma of Gagliardo is `MeasureTheory.lintegral_prod_lintegral_pow_le`, the grid lines lemma.

<?decl MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one?>
:::

**Theorem (Gagliardo, Nirenberg and Sobolev).** Let $E$ be a real normed space of dimension $n \ge 1$ with a Haar measure $\mu$, and let $F$ be a finite dimensional real normed space. Let $1 \le p < n$ and define $p^*$ by $\frac{1}{p^*} = \frac{1}{p} - \frac{1}{n}$. There is a constant $C$, which depends on $E$, $\mu$, $F$ and $p$, such that
$$\|u\|_{L^{p^*}(\mu)} \le C\, \|Du\|_{L^p(\mu)}$$
for each $C^1$ function $u : E \to F$ with compact support.

*Proof.* The proof has three steps.

*Step 1: reduction to $\mathbb{R}^n$ with Lebesgue measure $\lambda$ and to $F = \mathbb{R}^m$ with the Euclidean norm.* Choose linear isomorphisms $T : \mathbb{R}^n \to E$ and $S : F \to \mathbb{R}^m$. They and their inverses are bounded, by the equivalence of norms of Chapter 3, Section 1. The image of $\lambda$ by $T$ is a Haar measure on $E$, so $\mu$ is $c$ times it for some $c > 0$, and $\int_E \varphi\,d\mu = c\int_{\mathbb{R}^n} \varphi(Ty)\,dy$ for $\varphi \ge 0$. Put $v = S \circ u \circ T$. It is $C^1$ with compact support, and $Dv(y) = S \circ Du(Ty) \circ T$, so $\|Dv(y)\| \le \|S\|\,\|T\|\,\|Du(Ty)\|$. Also $|u(Ty)| \le \|S^{-1}\|\,|v(y)|$. So the inequality for $v$ with a constant $C_0$ gives the inequality for $u$ with the constant $C = c^{1/p^* - 1/p}\,\|S^{-1}\|\,\|S\|\,\|T\|\,C_0$.

*Step 2: the case $p = 1$.* Then $n \ge 2$ and $p^* = n/(n-1)$. This is the proposition, with $C_0 = 1$.

*Step 3: the case $1 < p < n$.* Put $\gamma = p(n-1)/(n-p)$. Then $\gamma > 1$, because $p(n-1) - (n - p) = n(p - 1) > 0$. The function $y \mapsto |y|^\gamma$ on the Euclidean space $\mathbb{R}^m$ is $C^1$, with derivative $\gamma |y|^{\gamma - 2}\langle y, \cdot \rangle$ for $y \ne 0$ and $0$ at $y = 0$. The norm of the derivative is $\gamma|y|^{\gamma - 1}$, which tends to $0$ at $0$, so the derivative is continuous. By the chain rule, $w = |u|^\gamma$ is $C^1$ with compact support, and $\|Dw\| \le \gamma |u|^{\gamma-1}\|Du\|$. The proposition for $w$ and the inequality of Hölder with the exponents $p/(p-1)$ and $p$ give
$$\Big(\int |u|^{\gamma n/(n-1)}\Big)^{(n-1)/n} \le \gamma \int |u|^{\gamma - 1}\|Du\| \le \gamma\Big(\int |u|^{(\gamma - 1)p/(p-1)}\Big)^{(p-1)/p}\|Du\|_p.$$
A computation gives $\gamma n/(n-1) = np/(n-p) = p^*$ and $(\gamma - 1)p/(p - 1) = np/(n-p) = p^*$, since $\gamma - 1 = n(p-1)/(n-p)$. So both integrals are $I = \int |u|^{p^*}$, which is finite because $u$ is continuous with compact support. If $I = 0$, the inequality is clear. If $I > 0$, divide by $I^{(p-1)/p}$:
$$I^{(n-1)/n - (p-1)/p} \le \gamma\,\|Du\|_p.$$
The exponent is $\frac{1}{p} - \frac{1}{n} = \frac{1}{p^*}$, so $\|u\|_{p^*} \le \gamma\,\|Du\|_p$. $\square$

The proof of Step 3 uses the inner product of $\mathbb{R}^m$ in one place: $|y|^\gamma$ is $C^1$ for a Euclidean norm. For a general norm on $F$ this can fail, and Step 1 avoids the problem. Mathlib follows the same plan: the Hilbert space form comes first, and the general form follows by an isomorphism with a Euclidean space.

::: mathlib
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` · `Mathlib.Analysis.FunctionalSpaces.SobolevInequality`

`eLpNorm_le_eLpNorm_fderiv_of_eq μ [FiniteDimensional ℝ F] (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) : eLpNorm u p' μ ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (fderiv ℝ u) p μ`. The exponents `p p' : ℝ≥0` are real numbers, and `μ` has the class `IsAddHaarMeasure`. The hypothesis $p < n$ is absent: for $p = n$ the hypothesis `hp'` forces `p' = 0`, since $0^{-1} = 0$ in Mathlib, and `eLpNorm u 0 μ = 0`, so the statement holds for a trivial reason. For $p > n$ no `p'` satisfies `hp'`. The constant is a named definition, so a user can see what it depends on.

<?decl MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq?>
:::

**Proposition (Hilbert space codomain).** The theorem holds for $u : E \to F$ with $F$ a real inner product space of any dimension, with a constant that depends only on $E$, $\mu$ and $p$.

*Proof idea.* Step 3 of the proof uses only that $y \mapsto |y|^\gamma$ is $C^1$ on $F$ with derivative of norm $\gamma|y|^{\gamma-1}$. This holds in each real inner product space, by the computation of Step 3. Step 1 is needed only for $E$, so the constant does not depend on $F$. $\square$

::: mathlib
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner` · `Mathlib.Analysis.FunctionalSpaces.SobolevInequality`

The same hypotheses as `eLpNorm_le_eLpNorm_fderiv_of_eq`, with `[InnerProductSpace ℝ F']` in place of `[FiniteDimensional ℝ F]`, and the constant `eLpNormLESNormFDerivOfEqInnerConst μ p`.

<?decl MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner?>
:::

**Corollary (bounded support).** Let $s \subseteq E$ be bounded, $1 \le p < n$ and $0 < q$ with $\frac{1}{p} - \frac{1}{n} \le \frac{1}{q}$. There is a constant $C$, which depends on $E$, $\mu$, $F$, $s$, $p$ and $q$, such that $\|u\|_q \le C\,\|Du\|_p$ for each $C^1$ function $u : E \to F$ with support in $s$.

*Proof.* The condition says $q \le p^*$. The closure of $s$ is compact, so $u$ has compact support, and the theorem gives $\|u\|_{p^*} \le C\|Du\|_p$. On the set $s$ of finite measure, the inequality of Hölder gives $\|u\|_q \le \mu(s)^{1/q - 1/p^*}\|u\|_{p^*}$. $\square$

In Mathlib this is `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le`, with the hypothesis `u.support ⊆ s` and `Bornology.IsBounded s`. The case $q = p$ is `MeasureTheory.eLpNorm_le_eLpNorm_fderiv`, the inequality of Poincaré for functions that vanish outside a bounded set.

### Examples

**Example (a product function in the plane).** Let $n = 2$, $p = 1$ and $u(x_1, x_2) = a(x_1) b(x_2)$, with $a, b : \mathbb{R} \to \mathbb{R}$ of class $C^1$ with compact support. The proposition says $\|u\|_2 \le \|Du\|_1$. A direct check: $|a(t)| \le \int |a'| = \|a'\|_1$ for each $t$, so $\|a\|_2^2 \le \|a\|_\infty \|a\|_1 \le \|a'\|_1\|a\|_1$, and the same for $b$. So
$$\|u\|_2^2 = \|a\|_2^2\,\|b\|_2^2 \le \big(\|a'\|_1\|b\|_1\big)\big(\|a\|_1\|b'\|_1\big).$$
Both factors on the right are at most $\|Du\|_1$, because $\|Du(x)\| \ge |\partial_1 u(x)| = |a'(x_1)b(x_2)|$ and $\|Du(x)\| \ge |a(x_1) b'(x_2)|$. So $\|u\|_2 \le \|Du\|_1$, as the proposition says.

**Example (the exponent in dimension 3).** For $n = 3$ and $p = 2$, the exponent is $p^* = 6$, and Step 3 of the proof gives the constant $\gamma = p(n-1)/(n-p) = 4$ on $\mathbb{R}^3$ with Lebesgue measure: $\|u\|_6 \le 4\|Du\|_2$. This form is the one that the study of the Laplacian on $\mathbb{R}^3$ uses, since $\|Du\|_2^2$ is the energy $\int |\nabla u|^2$.

**Counterexample (compact support is needed).** Let $u = 1$ on $\mathbb{R}^n$. Then $Du = 0$, but $\|u\|_{p^*} = \infty$. A bound $|u(x)| \le \int |\partial_i u|$ along a line needs $u$ to vanish at one end of the line, and this is where the proof uses the compact support.

**Counterexample (the exponent is forced).** Fix $u \ne 0$ of class $C^1$ with compact support on $\mathbb{R}^n$, and put $u_\lambda(x) = u(\lambda x)$. The change of variables $y = \lambda x$ gives $\|u_\lambda\|_q = \lambda^{-n/q}\|u\|_q$ and $\|Du_\lambda\|_p = \lambda^{1 - n/p}\|Du\|_p$. So the ratio $\|u_\lambda\|_q / \|Du_\lambda\|_p$ is a constant times $\lambda^{n/p - 1 - n/q}$. If $1/q \ne 1/p - 1/n$, the exponent is not $0$, and the ratio is unbounded as $\lambda \to 0$ or as $\lambda \to \infty$. So no inequality $\|u\|_q \le C\|Du\|_p$ on all of $\mathbb{R}^n$ holds for $q \ne p^*$.

### The library around it

The module `Mathlib.Analysis.FunctionalSpaces.SobolevInequality` follows the proof of this section. Section 5 of this chapter gives a short summary of it next to the Bessel potential spaces.

- `MeasureTheory.lintegral_prod_lintegral_pow_le`: the lemma of Gagliardo for a product of $n$ measure spaces, in the form of the inequality of Hölder for $n$ partial integrals.
- `MeasureTheory.GridLines.T`: the integrand of the induction in the proof of the lemma. The induction pushes one integral inside the product at each step, with `MeasureTheory.lmarginal` for the partial integrals.
- `ENNReal.lintegral_mul_prod_norm_pow_le`: the inequality of Hölder for a product of finitely many functions with values in $[0, \infty]$, used at each step of the induction.
- `MeasureTheory.lintegral_pow_le_pow_lintegral_fderiv`: the case $p = 1$ in the form $\int |u|^{n/(n-1)} \le C\,(\int \|Du\|)^{n/(n-1)}$.
- `MeasureTheory.eLpNormLESNormFDerivOneConst`, `MeasureTheory.eLpNormLESNormFDerivOfEqInnerConst`, `MeasureTheory.SNormLESNormFDerivOfEqConst` and `MeasureTheory.eLpNormLESNormFDerivOfLeConst`: the constants of the four forms, as definitions.

Common errors:

- The theorem is about $C^1$ functions with compact support, `ContDiff ℝ 1 u` and `HasCompactSupport u`. A function in a Sobolev space needs an approximation argument, which the library does not give in this module.
- The exponents are of type `ℝ≥0`, and $0^{-1} = 0$. A statement with `p = finrank ℝ E` is true but empty.
- The norm of `fderiv ℝ u x` is the operator norm for the norm of `E`. A change of the norm of `E` changes the constant.

### Exercises

1. (A) Check the scaling computation: for $u_\lambda(x) = u(\lambda x)$ on $\mathbb{R}^n$, show $\|Du_\lambda\|_p = \lambda^{1 - n/p}\|Du\|_p$.
2. (A) Compute $p^*$ for $n = 4$ and $p = 2$, and the constant $\gamma$ of Step 3 of the proof.
3. (A) Show that for $n = 1$ and $u : \mathbb{R} \to \mathbb{R}$ of class $C^1$ with compact support, $\sup |u| \le \frac{1}{2}\int_{\mathbb{R}} |u'|$. Hint: integrate from the left and from the right.
4. (B) Prove the lemma of Gagliardo for $n = 3$ directly, with the inequality of Cauchy-Schwarz in place of the inequality of Hölder.
5. (B) Let $u$ be $C^1$ with compact support on $\mathbb{R}^n$, $n \ge 2$. Use the proposition for $p = 1$ to show $\lambda(A)^{(n-1)/n} \le \int \|Du\|$ when $u \ge 1$ on a measurable set $A$. This is a form of the isoperimetric inequality.
6. (B) Show that the function $y \mapsto |y|^\gamma$ on $\mathbb{R}^m$ with the Euclidean norm is $C^1$ for $\gamma > 1$ and not differentiable at $0$ for $\gamma = 1$.
7. (C) Find a norm on $\mathbb{R}^2$ for which $y \mapsto \|y\|^2$ is not differentiable at a point $y \ne 0$. Explain why Step 3 of the proof needs an inner product.

### Notes and history

The inequality has the names of Emilio Gagliardo, Louis Nirenberg and Sergei Sobolev. The proof of this section, through the case $p = 1$, is the one of Gagliardo and Nirenberg. The textbook of Evans on partial differential equations gives this proof, and the exponent $p^*$ is the *Sobolev conjugate* of $p$. The best constant for $p = 1$ is the constant of the isoperimetric inequality.

### Reference

<?reference?>
