---
title: The spectrum in a Banach algebra
kind: theory
modules:
  - Mathlib.Analysis.Normed.Algebra.Spectrum
  - Mathlib.Analysis.Normed.Algebra.GelfandFormula
  - Mathlib.Analysis.Normed.Algebra.GelfandRadius
  - Mathlib.Analysis.Normed.Field.Approximation
explains:
  E3: [spectrum.isCompact, spectrum.nonempty, spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius]
  E2: [spectrum.isClosed, quasispectrum.isClosed, quasispectrum.isCompact, spectralRadius_le_eNorm, NonUnitalAlgHom.toStrongDual, spectrum.hasDerivAt_resolvent_const_left, Commute.gelfandRadius_add_le, Commute.gelfandRadius_mul_le, gelfandRadius_add_le, gelfandRadius_mul_le, upperHemicontinuous_spectrum, upperHemicontinuous_quasispectrum, Subalgebra.spectrum_eq_union_sUnion_connectedComponentIn, Subalgebra.isBounded_connectedComponentIn_spectrum_compl, Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt]
  E1: auto
lower:
  spectrum.isClosed: "the first half of spectrum.isCompact: the spectrum is closed since the units form an open set"
  quasispectrum.isClosed: "the form of spectrum.isClosed for the quasispectrum of an algebra without a unit"
  quasispectrum.isCompact: "the form of spectrum.isCompact for the quasispectrum of an algebra without a unit"
  spectralRadius_le_eNorm: "the bound of the spectral radius by the norm in ENNReal, a restatement of spectrum.norm_le_norm_of_mem and a step of the formula of Gelfand"
  NonUnitalAlgHom.toStrongDual: "the automatic continuity of characters, an application of the bound spectrum.norm_le_norm_of_mem"
  spectrum.hasDerivAt_resolvent_const_left: "a technical step of the proof of spectrum.nonempty: the derivative of the resolvent"
  Commute.gelfandRadius_add_le: "a property of the definition gelfandRadius: subadditivity for commuting elements"
  Commute.gelfandRadius_mul_le: "a property of the definition gelfandRadius: submultiplicativity for commuting elements"
  gelfandRadius_add_le: "the special case of Commute.gelfandRadius_add_le for a commutative ring"
  gelfandRadius_mul_le: "the special case of Commute.gelfandRadius_mul_le for a commutative ring"
  upperHemicontinuous_spectrum: "a continuity property of the spectrum that refines spectrum.isClosed"
  upperHemicontinuous_quasispectrum: "the form of upperHemicontinuous_spectrum for the quasispectrum of an algebra without a unit"
  Subalgebra.spectrum_eq_union_sUnion_connectedComponentIn: "a refinement of Subalgebra.frontier_spectrum_subset_spectrum on the spectrum in a closed subalgebra"
  Subalgebra.isBounded_connectedComponentIn_spectrum_compl: "a step toward Subalgebra.spectrum_eq_of_isPreconnected_compl on the spectrum in a closed subalgebra"
  Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt: "a lemma of approximation by density, a step of the proof of IsAlgClosed.of_denseRange"
families: []
requires: [V06, V07, V11, V13, V14, V16.C01, V16.C02, V16.C04, V16.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The spectrum in a Banach algebra

### Overview

The spectrum of a matrix is its set of eigenvalues. It is finite, and over $\mathbb{C}$ it is nonempty. The spectrum of an element of a Banach algebra keeps the two properties that matter for analysis: it is compact, and over $\mathbb{C}$ it is nonempty. The largest absolute value of a point of the spectrum, the spectral radius, has a formula in terms of the norms of the powers: $\rho(a) = \lim_n \|a^n\|^{1/n}$. This is the formula of Gelfand. Section 3 of this chapter lists the library on these results. This section proves them in full.

The proofs build on each other. Compactness needs only the series of Neumann: the units form an open set, and $k \cdot 1 - a$ is a unit when $|k| > \|a\|$. Nonemptiness needs complex analysis: the resolvent $k \mapsto (k \cdot 1 - a)^{-1}$ is a holomorphic function that tends to $0$ at infinity, and the theorem of Liouville forbids such a function on all of $\mathbb{C}$. The formula of Gelfand needs both, and also the theorem of Banach and Steinhaus. The section then gives the supporting results: the subadditivity of the Gelfand radius, the continuity of characters, the upper semicontinuity of the spectrum, and the spectrum in a closed subalgebra.

### Definitions

In this section $\mathbb{K}$ is a normed field and $A$ is a normed algebra over $\mathbb{K}$ with a unit, with $\|xy\| \le \|x\|\,\|y\|$. Unless the text says otherwise, $A$ is complete. The spectrum of $a \in A$ is
$$\sigma(a) = \{k \in \mathbb{K} : k \cdot 1 - a \text{ is not a unit}\},$$
and its complement is the resolvent set. On the resolvent set, the resolvent is $R(k) = (k \cdot 1 - a)^{-1}$. The spectral radius is $\rho(a) = \sup\{|k| : k \in \sigma(a)\}$, with $\rho(a) = 0$ when $\sigma(a)$ is empty. The Gelfand radius $r(a)$ is the limit of $\|a^n\|^{1/n}$, which exists in each normed ring by Section 3.

Two facts of Chapter 2, Section 2 are used often. They come from the series of Neumann in a complete normed ring.

1. If $\|x\| < 1$, then $1 - x$ is a unit, with inverse $\sum_{n \ge 0} x^n$.
2. The set of units is open, and $u \mapsto u^{-1}$ is continuous on it.

For an algebra without a unit, the quasispectrum plays the role of the spectrum. It is the spectrum of $a$ in the unitization of Section 5, together with $0$.

### Theorems and proofs

**Lemma (bound on the spectrum).** If $k \in \sigma(a)$, then $|k| \le \|a\|$.

*Proof.* Let $|k| > \|a\|$. Then $k \ne 0$ and $\|a / k\| < 1$, so $1 - a/k$ is a unit by fact 1. So $k \cdot 1 - a = k(1 - a/k)$ is a unit, and $k \notin \sigma(a)$. $\square$

In terms of the spectral radius, the lemma states $\rho(a) \le \|a\|$.

**Proposition.** The spectrum $\sigma(a)$ is closed in $\mathbb{K}$.

*Proof.* The map $k \mapsto k \cdot 1 - a$ from $\mathbb{K}$ to $A$ is continuous. The resolvent set is the preimage of the set of units under this map. The units form an open set by fact 2, so the resolvent set is open, and its complement $\sigma(a)$ is closed. $\square$

**Theorem (the spectrum is compact).** Let $\mathbb{K}$ be a normed field in which closed bounded sets are compact, such as $\mathbb{R}$ or $\mathbb{C}$. Then $\sigma(a)$ is compact for each $a$ in a complete normed algebra $A$ over $\mathbb{K}$.

*Proof.* By the proposition, $\sigma(a)$ is closed. By the lemma, it lies in the closed ball of radius $\|a\|$, so it is bounded. A closed bounded set of $\mathbb{K}$ is compact by the hypothesis on $\mathbb{K}$. $\square$

Completeness is needed. In the algebra of polynomials with the sup norm on $[0, 1]$, the element $x$ has spectrum $\mathbb{C}$, since $k - x$ is never a polynomial unit. This set is not bounded.

::: mathlib
`spectrum.isCompact` · `Mathlib.Analysis.Normed.Algebra.Spectrum`

`spectrum.isCompact 𝕜 a : IsCompact (spectrum 𝕜 a)` under `[NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A] [ProperSpace 𝕜]`. The class `HasSummableGeomSeries A` replaces completeness: it asks only that geometric series of elements of norm less than $1$ converge, which is fact 1. The class `ProperSpace 𝕜` is the hypothesis on closed bounded sets. The lemma is `spectrum.norm_le_norm_of_mem`, and the proposition is `spectrum.isClosed`.

<?decl spectrum.isCompact?>
:::

The same proofs work for the quasispectrum of an algebra without a unit: it is closed, and compact over a proper field. In the extended nonnegative reals, the lemma reads $\rho(a) \le \|a\|$.

**Proposition (characters are continuous).** Let $\varphi : A \to \mathbb{K}$ be a nonzero homomorphism of algebras. Then $|\varphi(a)| \le \|a\|$ for each $a$, so $\varphi$ is a continuous linear functional of norm at most $1$.

*Proof.* Since $\varphi \ne 0$, $\varphi(1) = 1$, so $\varphi$ maps units to nonzero numbers. Let $k = \varphi(a)$. Then $\varphi(k \cdot 1 - a) = 0$, so $k \cdot 1 - a$ is not a unit, and $k \in \sigma(a)$. The lemma gives $|k| \le \|a\|$. $\square$

For an algebra without a unit, the same argument works with the quasispectrum: $\varphi(a)$ lies in the quasispectrum of $a$.

**Lemma (derivative of the resolvent).** For $k$ and $w$ in the resolvent set,
$$R(k) - R(w) = (w - k)\,R(k)\,R(w).$$
So $R$ is differentiable on the resolvent set, with $R'(w) = -R(w)^2$.

*Proof.* With $u = k \cdot 1 - a$ and $v = w \cdot 1 - a$, the identity $u^{-1} - v^{-1} = u^{-1}(v - u)v^{-1}$ holds, and $v - u = (w - k) \cdot 1$. This is the first formula. Divide by $k - w$. As $k \to w$, $R(k) \to R(w)$ by fact 2, so $(R(k) - R(w))/(k - w) = -R(k)R(w) \to -R(w)^2$. $\square$

::: mathlib
`spectrum.hasDerivAt_resolvent_const_left` · `Mathlib.Analysis.Normed.Algebra.GelfandFormula`

`spectrum.hasDerivAt_resolvent_const_left : k ∈ resolventSet 𝕜 a → HasDerivAt (resolvent a) (-resolvent a k ^ 2) k` in a complete normed algebra over a nontrivially normed field. Here `resolvent a k` is the inverse of $k \cdot 1 - a$, with the value $0$ off the resolvent set.

<?decl spectrum.hasDerivAt_resolvent_const_left?>
:::

**Theorem (the spectrum is nonempty).** Let $A$ be a nontrivial complete normed algebra over $\mathbb{C}$. Then $\sigma(a) \ne \emptyset$ for each $a \in A$.

*Proof.* Assume that $\sigma(a)$ is empty. Then $R$ is defined on all of $\mathbb{C}$. Let $f$ be a continuous linear functional on $A$, and let $g = f \circ R : \mathbb{C} \to \mathbb{C}$.

Step 1: $g$ is entire. By the lemma on the derivative, $g$ is complex differentiable at each point, with $g'(w) = -f(R(w)^2)$.

Step 2: $g(k) \to 0$ as $|k| \to \infty$. For $|k| \ge 2\|a\|$, $\|a/k\| \le 1/2$, and fact 1 gives
$$\|R(k)\| = \frac{1}{|k|}\Bigl\|\sum_{n \ge 0} (a/k)^n\Bigr\| \le \frac{1}{|k|}\Bigl(\|1\| + \sum_{n \ge 1} 2^{-n}\Bigr) = \frac{\|1\| + 1}{|k|}.$$
So $|g(k)| \le \|f\|\,(\|1\| + 1)/|k| \to 0$.

Step 3: $g = 0$. By Step 2, $|g| \le 1$ outside a disc, and $g$ is bounded on the disc since it is continuous and the disc is compact. So $g$ is a bounded entire function. By the theorem of Liouville, a standard result of complex analysis that Volume 19 proves, $g$ is constant. By Step 2 the constant is $0$.

Step 4: a contradiction. Step 3 gives $f(R(0)) = 0$ for each continuous linear functional $f$. By the theorem of Hahn and Banach of Chapter 5, the continuous linear functionals separate the points of $A$, so $R(0) = 0$. But $R(0) = (-a)^{-1}$ is a unit, and a unit is not $0$ in a nontrivial ring. $\square$

Over $\mathbb{R}$ the rotation by a right angle of $\mathbb{R}^2$ has empty spectrum, and Step 1 fails since there is no theorem of Liouville for real differentiable functions. In the zero ring each element is a unit, so each spectrum is empty.

::: mathlib
`spectrum.nonempty` · `Mathlib.Analysis.Normed.Algebra.GelfandFormula`

`spectrum.nonempty a : (spectrum ℂ a).Nonempty` under `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]`. Mathlib applies the theorem of Liouville directly to the resolvent, a function with values in the Banach space $A$, so Step 4 needs no functionals. Step 2 is `resolvent_tendsto_cobounded`.

<?decl spectrum.nonempty?>
:::

**Theorem (formula of Gelfand).** Let $A$ be a complete normed algebra over $\mathbb{C}$ and $a \in A$. Then
$$\lim_{n \to \infty} \|a^n\|^{1/n} = \rho(a).$$

The idea of the proof is this. The lower bound $\rho(a) \le \|a^n\|^{1/n}$ is algebra: a point $k$ of $\sigma(a)$ gives the point $k^n$ of $\sigma(a^n)$. The upper bound is analysis. The function $z \mapsto (1 - za)^{-1}$ is holomorphic on the disc $|z| < 1/\rho(a)$, and its Taylor series at $0$ is $\sum_n z^n a^n$. A Taylor series converges on each disc where the function is holomorphic, so the terms $z^n a^n$ stay bounded there.

*Proof.* If $A$ is the zero ring, both sides are $0$. Assume $A \ne 0$.

Step 1: $\rho(a) \le \|a^n\|^{1/n}$ for each $n \ge 1$. Let $k \in \sigma(a)$. The factorization
$$k^n \cdot 1 - a^n = (k \cdot 1 - a)\,b, \qquad b = \sum_{j=0}^{n-1} k^{n-1-j} a^j,$$
has factors that commute. If $k^n \cdot 1 - a^n$ had an inverse $c$, then $b c$ would be an inverse of $k \cdot 1 - a$, since $c$ commutes with $k \cdot 1 - a$. So $k^n \in \sigma(a^n)$, and the lemma gives $|k|^n \le \|a^n\|$. Take the supremum over $k$ and the $n$-th root. So $\rho(a) \le \liminf_n \|a^n\|^{1/n}$.

Step 2: the bounded terms. Let $z \in \mathbb{C}$ with $|z|\rho(a) < 1$. For $t$ in the closed disc $D$ of radius $|z|$, the element $1 - ta$ is a unit: this is clear for $t = 0$, and for $t \ne 0$, $1 - ta = t(t^{-1} \cdot 1 - a)$ with $|t^{-1}| > \rho(a)$, so $t^{-1} \notin \sigma(a)$. Let $f$ be a continuous linear functional on $A$, and let $h(t) = f((1 - ta)^{-1})$. By the method of the lemma on the derivative, $h$ is holomorphic on a neighborhood of $D$. For $|t| < 1/\|a\|$, fact 1 gives $(1 - ta)^{-1} = \sum_n t^n a^n$, so $h(t) = \sum_n f(a^n)\,t^n$ near $0$. By the uniqueness of Taylor coefficients, this is the Taylor series of $h$ at $0$. A holomorphic function on a disc is the sum of its Taylor series on the whole disc, a standard result of complex analysis (Volume 19). So the series $\sum_n f(a^n) z^n$ converges, and its terms are bounded: $\sup_n |f(z^n a^n)| < \infty$.

Step 3: the uniform bound. Step 2 holds for each $f$ in the dual $A'$. Chapter 5 embeds $A$ isometrically into the dual of $A'$. So the elements $z^n a^n$ form a family of continuous linear functionals on the Banach space $A'$ that is bounded at each point. The theorem of Banach and Steinhaus of Chapter 4 gives $M$ with $\|z^n a^n\| \le M$ for all $n$.

Step 4: the upper bound. For $z \ne 0$, Step 3 gives $\|a^n\|^{1/n} \le M^{1/n}/|z|$, and $M^{1/n} \to 1$. So $\limsup_n \|a^n\|^{1/n} \le 1/|z|$. This holds for each $z$ with $|z| < 1/\rho(a)$, with no bound on $|z|$ when $\rho(a) = 0$. So $\limsup_n \|a^n\|^{1/n} \le \rho(a)$. With Step 1, the limit exists and equals $\rho(a)$. $\square$

The theorem shows that $\rho(a)$, a quantity of algebra, depends only on the norms of the powers of $a$. It also shows that the Gelfand radius $r(a)$ equals $\rho(a)$, so $\sigma(a)$ has a point of absolute value $r(a)$ by compactness.

::: mathlib
`spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius` · `Mathlib.Analysis.Normed.Algebra.GelfandFormula`

`spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius a : Tendsto (fun n ↦ (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n)) atTop (𝓝 (spectralRadius ℂ a))`. The limit is in the extended nonnegative reals, where the spectral radius lives. Step 1 is `spectralRadius_le_pow_eNorm_rPow_one_div` and Step 4 is `spectrum.limsup_pow_nnNorm_pow_one_div_le_spectralRadius`. Mathlib proves Step 2 for the function with values in $A$, with `spectrum.differentiableOn_inverse_one_sub_smul`, so it needs no theorem of Banach and Steinhaus. The theorem `spectrum.gelfand_formula` has the same statement, and `spectrum.spectralRadius_eq_gelfandRadius` is the form with `gelfandRadius`.

<?decl spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius?>
:::

The Gelfand radius is defined in each normed ring, complete or not. Section 3 lists its properties. Two of them need a proof here.

**Proposition.** Let $a$ and $b$ commute in a normed ring. Then $r(a + b) \le r(a) + r(b)$ and $r(ab) \le r(a)\,r(b)$. In a commutative normed ring these hold for all $a$ and $b$.

*Proof.* For the product, $(ab)^n = a^n b^n$ since $a$ and $b$ commute. So $\|(ab)^n\|^{1/n} \le \|a^n\|^{1/n}\,\|b^n\|^{1/n}$, and the limit of the right side is $r(a)\,r(b)$. For the sum, let $s > r(a)$ and $t > r(b)$. Section 3 gives $C$ with $\|a^n\| \le C s^n$ and $\|b^n\| \le C t^n$ for all $n$. The binomial theorem for commuting elements gives
$$\|(a + b)^n\| \le \sum_{j=0}^{n} \binom{n}{j} \|a^j\|\,\|b^{n-j}\| \le C^2 (s + t)^n.$$
Take the $n$-th root and let $n \to \infty$: $r(a + b) \le s + t$. Let $s$ and $t$ decrease to $r(a)$ and $r(b)$. $\square$

::: mathlib
`Commute.gelfandRadius_add_le` · `Mathlib.Analysis.Normed.Algebra.GelfandRadius`

`Commute.gelfandRadius_add_le : Commute a b → gelfandRadius (a + b) ≤ gelfandRadius a + gelfandRadius b` and `Commute.gelfandRadius_mul_le` in a `SeminormedRing`. The forms `gelfandRadius_add_le` and `gelfandRadius_mul_le` need a `SeminormedCommRing` and no hypothesis. The bound $\|a^n\| \le C s^n$ is `norm_pow_le_mul_pow_of_gelfandRadius_lt`.

<?decl Commute.gelfandRadius_add_le?>
:::

**Proposition (upper semicontinuity).** Let $\mathbb{K}$ be proper, $a \in A$, and $U$ an open set with $\sigma(a) \subseteq U$. Then there is $\delta > 0$ with $\sigma(b) \subseteq U$ for each $b$ with $\|b - a\| < \delta$.

*Proof.* Let $K$ be the closed ball of radius $\|a\| + 1$ minus $U$. It is compact, and $k \mapsto \|R(k)\|$ is continuous on it by fact 2, so it has a bound $M$. Let $\|b - a\| < \min(1, 1/M)$. For $k \in K$, $k \cdot 1 - b = (k \cdot 1 - a)(1 - R(k)(b - a))$ is a unit by fact 1. For $|k| > \|a\| + 1$, $|k| > \|b\|$, so $k \notin \sigma(b)$ by the lemma. $\square$

The spectrum can jump down. The matrices $\begin{pmatrix} 0 & 1 \\ \varepsilon & 0 \end{pmatrix}$ have spectrum $\{\pm\sqrt{\varepsilon}\}$, which shrinks to $\{0\}$ as $\varepsilon \to 0$. For matrices the eigenvalues are the roots of the characteristic polynomial, and the same principle holds for roots: close monic polynomials have close roots. Over a dense subfield $K$ of a normed field $L$, each monic polynomial $f$ over $L$ of degree $d$ is close to a monic polynomial over $K$ of degree $d$: choose $c_i \in K$ with $|c_i - f_i| < \varepsilon$ for $i < d$, and take $X^d + \sum_{i < d} c_i X^i$.

**Proposition (spectrum in a subalgebra).** Let $S$ be a closed subalgebra of $A$ and $x \in S$. Then $\sigma_S(x)$ is the union of $\sigma_A(x)$ and of some bounded connected components of the complement of $\sigma_A(x)$.

*Proof idea.* A unit of $S$ is a unit of $A$, so $\sigma_A(x) \subseteq \sigma_S(x)$. The boundary of $\sigma_S(x)$ lies in $\sigma_A(x)$: at a boundary point $k$, the elements $k_n \cdot 1 - x$ with $k_n \to k$ outside $\sigma_S(x)$ have inverses in $S$ that are not bounded, so $k \cdot 1 - x$ is not a unit of $A$. So on a component $C$ of the complement of $\sigma_A(x)$, the set $C \cap \sigma_S(x)$ is open and closed in $C$, and $C$ is connected. A component that meets $\sigma_S(x)$ lies in it, so it is bounded. $\square$

### Examples

**Example (a Jordan block).** Let $A$ be the $2 \times 2$ complex matrices with the operator norm and $a = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. Then $\sigma(a) = \{1\}$ and $\rho(a) = 1$, while $\|a\| > 1$. The powers are $a^n = \begin{pmatrix} 1 & n \\ 0 & 1 \end{pmatrix}$, with $n \le \|a^n\| \le n + 1$. So $\|a^n\|^{1/n}$ lies between $n^{1/n}$ and $(n + 1)^{1/n}$, and both tend to $1$, as the formula of Gelfand states.

**Example (a nilpotent matrix).** For $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $N^2 = 0$, so $\|N^n\|^{1/n} = 0$ for $n \ge 2$ and $\rho(N) = 0$. The spectrum is $\{0\}$, nonempty as the theorem states.

**Example (continuous functions).** Let $A = C(X)$ for a compact space $X$, with the sup norm, and $f \in A$. Then $k - f$ is a unit if and only if $f$ does not take the value $k$. So $\sigma(f) = f(X)$, a compact nonempty set, and $\rho(f) = \|f\|$. Here $\|f^n\| = \|f\|^n$, so the formula of Gelfand is exact for each $n$.

**Example (a subalgebra with a larger spectrum).** Let $A = C(\mathbb{T})$ on the unit circle and $S$ the closed subalgebra generated by $1$ and $z$. In $A$, $\sigma_A(z) = \mathbb{T}$. In $S$, each element extends to a holomorphic function on the open disc, by the maximum principle, and $z - k$ for $|k| < 1$ has no inverse in $S$. So $\sigma_S(z)$ is the closed disc: the bounded component of the complement of $\mathbb{T}$ is filled in.

### The library around it

- `spectrum.isClosed`: the spectrum is closed in a normed algebra with `HasSummableGeomSeries`.
- `spectrum.isCompact`: the spectrum is compact over a proper field.
- `quasispectrum.isClosed` and `quasispectrum.isCompact`: the same two results for the quasispectrum of an algebra without a unit.
- `spectralRadius_le_eNorm`: the spectral radius is at most `‖a‖ₑ`.
- `NonUnitalAlgHom.toStrongDual`: a multiplicative linear functional, bundled as a continuous linear functional.
- `spectrum.hasDerivAt_resolvent_const_left`: the derivative of the resolvent is $-R(k)^2$.
- `spectrum.nonempty`: the spectrum in a nontrivial complex Banach algebra is nonempty.
- `spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`: the formula of Gelfand.
- `Commute.gelfandRadius_add_le` and `Commute.gelfandRadius_mul_le`: subadditivity and submultiplicativity of `gelfandRadius` for commuting elements.
- `gelfandRadius_add_le` and `gelfandRadius_mul_le`: the same two bounds in a commutative ring.
- `upperHemicontinuous_spectrum` and `upperHemicontinuous_quasispectrum`: the proposition on upper semicontinuity, as `UpperHemicontinuous (spectrum 𝕜)`.
- `Subalgebra.spectrum_eq_union_sUnion_connectedComponentIn`: the spectrum in a closed subalgebra is $\sigma_A(x)$ with some components of its complement added.
- `Subalgebra.isBounded_connectedComponentIn_spectrum_compl`: each such added component is bounded.
- `Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt`: a monic polynomial over $L$ is close to a monic polynomial over a dense subfield $K$, of the same degree.

### Exercises

1. (A) Compute $\sigma(a)$ and $\rho(a)$ for $a = \begin{pmatrix} 2 & 0 \\ 0 & -3 \end{pmatrix}$, and check the formula of Gelfand directly.
2. (A) Show that $\rho(a) = 0$ for each nilpotent element $a$ of a complex Banach algebra, and that $\sigma(a) = \{0\}$.
3. (A) Show that $\sigma(1 + a) = 1 + \sigma(a)$.
4. (B) Show that $\rho(ab) = \rho(ba)$ by proving that $1 - ab$ is a unit if and only if $1 - ba$ is a unit.
5. (B) Let $a$ be a unit. Show that $\sigma(a^{-1}) = \{k^{-1} : k \in \sigma(a)\}$, and that $0 \notin \sigma(a)$.
6. (B) Use the theorem of nonemptiness to prove the theorem of Gelfand and Mazur: a complex Banach division algebra is $\mathbb{C}$.
7. (C) Let $S$ be the right shift on $\ell^2$. Show that $\|S^n\| = 1$ for all $n$, so $\rho(S) = 1$, and show that each $k$ with $|k| < 1$ is in $\sigma(S)$.

### Notes and history

The formula for the spectral radius and the theorem of Gelfand and Mazur are named after Gelfand and Mazur in all textbooks on Banach algebras. The proof of Step 2 with the theorem of Banach and Steinhaus is the one of the book of Rudin on functional analysis.

### Reference

<?reference?>
