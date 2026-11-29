---
title: The residue of the Dedekind zeta function
kind: theory
modules:
  - Mathlib.NumberTheory.NumberField.DedekindZeta
  - Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
  - Mathlib.NumberTheory.LSeries.SumCoeff
explains:
  E3: [NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT]
  E2: [NumberField.dedekindZeta, NumberField.dedekindZeta_residue, LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg, NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop, NumberField.Ideal.tendsto_norm_le_div_atTop]
  E1: auto
families: []
requires: [V12.C06, V07.C09, V18.C09]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The residue of the Dedekind zeta function

### Overview

The Dedekind zeta function of a number field $K$ is the series
$$\zeta_K(s) = \sum_{I \ne 0}\frac{1}{N(I)^s} = \sum_{n \ge 1}\frac{a_n}{n^s},$$
where $I$ runs over the nonzero ideals of $\mathcal{O}_K$ and $a_n$ is the number of ideals of norm $n$. For $K = \mathbb{Q}$ it is the Riemann zeta function. Chapter 6, Section 2 defined L-series and gave the statement of the class number formula as Mathlib has it:
$$\lim_{s \to 1^+}(s - 1)\zeta_K(s) = \frac{2^{r_1}(2\pi)^{r_2}R_Kh_K}{w_K\sqrt{|d_K|}}.$$
The right side joins all the invariants of this chapter: the numbers $r_1$ and $r_2$ of real and complex places, the regulator $R_K$, the class number $h_K$, the number $w_K$ of roots of unity, and the discriminant $d_K$.

This section proves the formula. The proof has two halves. The first half is a statement about Dirichlet series with nonnegative coefficients: if the partial sums $a_1 + \cdots + a_n$ grow like $\kappa n$, then $(s - 1)\sum a_nn^{-s} \to \kappa$. It is proved here in full. The second half counts the ideals of norm at most $x$ and shows that the count grows like $\kappa x$, with $\kappa$ the right side above. It works one ideal class at a time and turns the count into a count of lattice points in a cone of the mixed space of Section 3. The asymptotic count of lattice points in a dilated region and the volume of the region are cited from Volume 7, Chapter 9, Section 3, and from Section 3.

The section is placed in this chapter, and not with the L-series of Chapter 6, because it needs the class group, the units and the mixed space of this chapter.

### Definitions

**Definition (Dedekind zeta function).** For $s \in \mathbb{C}$, $\zeta_K(s) = \sum_{n \ge 1}a_nn^{-s}$, with $a_n$ the number of ideals $I$ of $\mathcal{O}_K$ with $N(I) = n$.

The numbers $a_n$ are finite by Section 2. The zero ideal has norm $0$ and does not contribute. The series converges absolutely for real $s > 1$, by the second half of the proof below and the first lemma. As for $\zeta$, unique factorization of ideals gives an Euler product over the prime ideals, but the proof of this section does not need it.

The residue constant is
$$\kappa_K = \frac{2^{r_1}(2\pi)^{r_2}R_Kh_K}{w_K\sqrt{|d_K|}}.$$
It is positive, since $R_K > 0$ (Section 2) and $h_K \ge 1$.

::: mathlib
`NumberField.dedekindZeta` · `Mathlib.NumberTheory.NumberField.DedekindZeta`

`dedekindZeta K s = LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s`. The constant is `NumberField.dedekindZeta_residue K`, with the formula `NumberField.dedekindZeta_residue_def` and `NumberField.dedekindZeta_residue_pos`.

<?decl NumberField.dedekindZeta?>
:::

**Example.** For $K = \mathbb{Q}$, $a_n = 1$ for every $n$, since $n\mathbb{Z}$ is the only ideal of norm $n$. So $\zeta_{\mathbb{Q}} = \zeta$. Here $r_1 = 1$, $r_2 = 0$, $R = 1$, $h = 1$, $w = 2$ and $d = 1$, so $\kappa = 2/2 = 1$, the residue of $\zeta$ at $1$.

**Example.** For $K = \mathbb{Q}(i)$, the ideals are $(\alpha)$ with $\alpha \ne 0$, and each ideal has $4$ generators. So $a_n$ is a quarter of the number of $(x, y) \in \mathbb{Z}^2$ with $x^2 + y^2 = n$. Here $r_1 = 0$, $r_2 = 1$, $R = 1$, $h = 1$, $w = 4$ and $d = -4$, so $\kappa = 2\pi/(4 \cdot 2) = \pi/4$. This agrees with the count of lattice points in a disc: the number of $(x, y)$ with $x^2 + y^2 \le N$ is about $\pi N$, so $a_1 + \cdots + a_N$ is about $\pi N/4$.

### Theorems and proofs

#### From partial sums to the residue

**Lemma (an Abelian theorem).** Let $a_n \ge 0$, let $A(x) = \sum_{1 \le n \le x}a_n$, and suppose that $A(n)/n \to \kappa$. Then for real $s > 1$ the series $L(s) = \sum_n a_nn^{-s}$ converges, and $(s - 1)L(s) \to \kappa$ as $s \to 1^+$.

*Proof.* There is $C$ with $A(x) \le Cx$ for all $x \ge 1$, since $A(n)/n$ converges and $A(x) \le A(\lfloor x \rfloor + 1)$.

Abel summation: for $k \le N$, $k^{-s} = N^{-s} + s\int_k^Nx^{-s-1}\,dx$. Multiply by $a_k$ and add over $k \le N$. Since $\sum_{k \le x}a_k = A(x)$, this gives
$$\sum_{k=1}^{N}a_kk^{-s} = A(N)N^{-s} + s\int_1^NA(x)x^{-s-1}\,dx.$$
For $s > 1$, $A(N)N^{-s} \le CN^{1-s} \to 0$, and the integral converges since $A(x)x^{-s-1} \le Cx^{-s}$. The partial sums increase, since $a_k \ge 0$. So $L(s) = s\int_1^\infty A(x)x^{-s-1}\,dx$.

Now $s\int_1^\infty\kappa x \cdot x^{-s-1}\,dx = s\kappa/(s - 1)$. So
$$(s - 1)L(s) - s\kappa = s(s - 1)\int_1^\infty(A(x) - \kappa x)x^{-s-1}\,dx.$$
Let $\varepsilon > 0$, and choose $X$ with $|A(x) - \kappa x| \le \varepsilon x$ for $x \ge X$. This is possible since $A(x)/x \to \kappa$ also along the real numbers, by $A(\lfloor x \rfloor) = A(x)$ and $\lfloor x \rfloor/x \to 1$. The part of the integral over $[1, X]$ is at most $\int_1^X(C + \kappa)x^{-1}\,dx = (C + \kappa)\log X$ for $1 < s \le 2$, so after multiplication by $s(s - 1)$ it tends to $0$. The part over $[X, \infty)$ is at most $\varepsilon\int_1^\infty x^{-s}\,dx = \varepsilon/(s - 1)$, so after multiplication it is at most $s\varepsilon \le 2\varepsilon$. So $\limsup_{s \to 1^+}|(s - 1)L(s) - \kappa| \le 2\varepsilon$, since $s\kappa \to \kappa$. As $\varepsilon$ is arbitrary, $(s - 1)L(s) \to \kappa$. $\square$

::: mathlib
`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg` · `Mathlib.NumberTheory.LSeries.SumCoeff`

The hypotheses are `Tendsto (fun n ↦ (∑ k ∈ Icc 1 n, f k) / n) atTop (𝓝 l)` and `∀ n, 0 ≤ f n`, and the conclusion is the limit of `(s - 1) * LSeries f s` along `𝓝[>] 1`. The module proves it with Abel summation, as above.

<?decl LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg?>
:::

**Example.** For $a_n = 1$, $A(n)/n = 1$, and the lemma gives $(s - 1)\zeta(s) \to 1$. Directly, $\int_1^\infty x^{-s}\,dx = 1/(s - 1)$ lies between $\zeta(s) - 1$ and $\zeta(s)$, so $1 \le (s - 1)\zeta(s) \le 1 + (s - 1)$.

#### Counting the ideals in a class

The next two results are cited. The first is from Section 3, and the second is the counting theorem for lattice points in Volume 7, Chapter 9, Section 3.

**Theorem (the fundamental cone, cited).** There is a cone $\mathcal{C}$ in the mixed space $\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$, closed under multiplication by positive reals, with these properties. For each $\alpha \in K^\times$, the orbit $\{u\alpha : u \in \mathcal{O}_K^\times\}$ meets $\mathcal{C}$ in exactly $w_K$ points, namely $\zeta u_0\alpha$ for $\zeta \in \mu_K$ and one fixed unit $u_0$. The set $D = \{x \in \mathcal{C} : |N(x)| \le 1\}$ is bounded, its frontier has volume $0$, and its volume is $2^{r_1}\pi^{r_2}R_K$.

**Theorem (lattice points, cited).** Let $\Lambda$ be a lattice in a real vector space of dimension $n$, let $\mathcal{C}$ be a cone and $F$ a function with $F(tx) = t^nF(x)$ for $t \ge 0$, and suppose that $D = \{x \in \mathcal{C} : F(x) \le 1\}$ is bounded and measurable, with a frontier of volume $0$. Then
$$\frac{\#\{x \in \Lambda \cap \mathcal{C} : F(x) \le c\}}{c} \to \frac{\operatorname{vol}(D)}{\operatorname{covol}(\Lambda)} \qquad (c \to \infty).$$

The idea of the second theorem: $\{F \le c\}$ is $D$ scaled by $c^{1/n}$, and the number of lattice points in $tD$ is $t^n\operatorname{vol}(D)/\operatorname{covol}(\Lambda)$ up to the points near the frontier, which are of smaller order.

The covolume of the image of a nonzero ideal $J$ in the mixed space is $2^{-r_2}\sqrt{|d_K|}\,N(J)$ (Section 3).

**Theorem (ideals in a class).** Let $c$ be an ideal class, and let $Z_c(x)$ be the number of nonzero integral ideals $I$ in $c$ with $N(I) \le x$. Then
$$\frac{Z_c(x)}{x} \to \frac{2^{r_1}(2\pi)^{r_2}R_K}{w_K\sqrt{|d_K|}} \qquad (x \to \infty).$$

*Proof.* Choose an integral ideal $J$ in the class $c^{-1}$. For an integral ideal $I$ in $c$, the product $IJ$ is principal, it is divisible by $J$, and $N(IJ) = N(I)N(J)$. Conversely, a principal ideal $P$ divisible by $J$ is $P = IJ$ with $I = PJ^{-1}$ integral, and then $I$ is in the class $c$. So $I \mapsto IJ$ is a bijection from the ideals of $c$ with $N(I) \le x$ to the principal ideals $P \subseteq J$ with $N(P) \le xN(J)$.

A nonzero principal ideal $P = \alpha\mathcal{O}_K$ is contained in $J$ exactly when $\alpha \in J$. Its generators are the $u\alpha$ with $u$ a unit, and by the cone theorem exactly $w_K$ of them lie in $\mathcal{C}$. Also $N(P) = |N(\alpha)|$. So
$$w_K\,Z_c(x) = \#\{\alpha \in J \cap \mathcal{C} : |N(\alpha)| \le xN(J)\}.$$
The function $F(x) = |N(x)|$ on the mixed space satisfies $F(tx) = t^nF(x)$. Apply the lattice point theorem to the lattice of $J$ and $c' = xN(J)$:
$$\frac{w_K\,Z_c(x)}{xN(J)} \to \frac{2^{r_1}\pi^{r_2}R_K}{2^{-r_2}\sqrt{|d_K|}\,N(J)}.$$
Multiply by $N(J)/w_K$. This gives the limit $2^{r_1}2^{r_2}\pi^{r_2}R_K/(w_K\sqrt{|d_K|})$. $\square$

::: mathlib
`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop` · `Mathlib.NumberTheory.NumberField.Ideal.Asymptotics`

The count is over `(Ideal (𝓞 K))⁰`, the nonzero ideals, with `ClassGroup.mk0 I = C`. The proof uses `NumberField.mixedEmbedding.fundamentalCone.card_isPrincipal_dvd_norm_le` for the count of generators in the cone, `ZLattice.covolume.tendsto_card_le_div'` for the lattice points, and `NumberField.mixedEmbedding.fundamentalCone.volume_normLeOne` for the volume.

<?decl NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop?>
:::

**Corollary (all ideals).** The number $Z(x)$ of nonzero ideals of $\mathcal{O}_K$ with $N(I) \le x$ satisfies $Z(x)/x \to \kappa_K$.

*Proof.* $Z(x) = \sum_cZ_c(x)$, a sum of $h_K$ terms, one for each class. Each term divided by $x$ has the same limit, by the theorem. $\square$

::: mathlib
`NumberField.Ideal.tendsto_norm_le_div_atTop` · `Mathlib.NumberTheory.NumberField.Ideal.Asymptotics`

This form counts all the ideals, with the zero ideal, which changes the count by $1$. The form for nonzero ideals is `NumberField.Ideal.tendsto_norm_le_div_atTop₀`.

<?decl NumberField.Ideal.tendsto_norm_le_div_atTop?>
:::

#### The class number formula

**Theorem (class number formula).** For real $s \to 1^+$, $(s - 1)\zeta_K(s) \to \kappa_K$.

*Proof.* The coefficients $a_n$ of $\zeta_K$ are nonnegative, and $a_1 + \cdots + a_n = Z(n)$, the number of nonzero ideals of norm at most $n$. By the corollary, $Z(n)/n \to \kappa_K$. The Abelian theorem gives the result. $\square$

::: mathlib
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` · `Mathlib.NumberTheory.NumberField.DedekindZeta`

The statement is `Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K))`. The Lean proof is the three lines above: the Abelian theorem from `Mathlib.NumberTheory.LSeries.SumCoeff`, applied to the ideal count of `NumberField.Ideal.tendsto_norm_le_div_atTop₀`, with a step that matches the partial sums with the count.

<?decl NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT?>
:::

**Example.** For $K = \mathbb{Q}(\sqrt{-5})$, $r_1 = 0$, $r_2 = 1$, $R = 1$, $h = 2$ (Section 2), $w = 2$ and $d = -20$. So $\kappa = 2\pi \cdot 2/(2\sqrt{20}) = \pi/\sqrt5 \approx 1.40$. The two classes contribute equally, so the principal ideals of norm at most $x$ are about $\frac{\pi}{2\sqrt5}x$, and so are the ideals in the class of $(2, 1 + \sqrt{-5})$.

### Examples

**Example.** For $K = \mathbb{Q}(\sqrt2)$, $r_1 = 2$, $r_2 = 0$, $R = \log(1 + \sqrt2)$, $h = 1$, $w = 2$ and $d = 8$. So $\kappa = 4\log(1 + \sqrt2)/(2\sqrt8) = \log(1 + \sqrt2)/\sqrt2 \approx 0.62$.

**Example.** For an imaginary quadratic field, $r_1 = 0$, $r_2 = 1$, $R = 1$, and $\kappa = 2\pi h/(w\sqrt{|d|})$. So the residue determines the class number: $h = w\sqrt{|d|}\,\kappa/(2\pi)$. With the factorization $\zeta_K = \zeta \cdot L(\chi_d, s)$, which this volume does not prove, $\kappa = L(\chi_d, 1)$, and this is Dirichlet's class number formula for these fields.

**Counterexample.** The Abelian theorem has no converse. Take $a_n = 1 + \cos(\log n) \ge 0$. Then $A(x)/x$ is close to $1 + \operatorname{Re}(x^i/(1 + i))$ for large $x$, by comparison with $\int_1^x(1 + \cos(\log t))\,dt$, and this does not converge. But $(s - 1)L(s) \to 1$, since $L(s) = \zeta(s) + \operatorname{Re}\zeta(s - i)$ and $\zeta$ stays bounded near $1 - i$ (a fact about the continuation of $\zeta$ that this section cites). So the ideal count of this section says more than the statement about the residue alone.

### The library around it

Chapter 6, Section 2 describes the module `Mathlib.NumberTheory.NumberField.DedekindZeta` with the statement and the constants. Section 3 of this chapter describes the fundamental cone, its integer points and the volume of `NumberField.mixedEmbedding.fundamentalCone.normLeOne`. The module `Mathlib.NumberTheory.LSeries.SumCoeff` also has the form `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div` for complex coefficients, where the limit is taken along real $s$. The index of this edition has no continuation of $\zeta_K$ beyond $\operatorname{Re}s > 1$ and no functional equation for it.

### Exercises

1. (A) Compute $\kappa_K$ for $K = \mathbb{Q}(\sqrt{-1})$, $\mathbb{Q}(\sqrt{-2})$ and $\mathbb{Q}(\sqrt{-3})$.
2. (A) Check the Abel summation formula for $N = 2$ by a direct computation.
3. (B) Show that the number of $(x, y) \in \mathbb{Z}^2$ with $x^2 + y^2 \le N$ is $\pi N + O(\sqrt N)$, by counting unit squares that meet the disc of radius $\sqrt N$.
4. (B) Use Exercise 3 to prove the Corollary for $K = \mathbb{Q}(i)$ directly.
5. (B) Show that the map $I \mapsto IJ$ of the proof is injective, by the cancellation law for ideals of a Dedekind domain.
6. (B) Let $a_n \ge 0$ with $A(n) \le Cn$. Show that $\sum a_nn^{-s}$ converges for real $s > 1$ and that $(s - 1)L(s)$ stays bounded as $s \to 1^+$.
7. (C) For $K = \mathbb{Q}(\sqrt{-5})$, show that the number of principal ideals of norm at most $x$ is half the number of $(a, b) \in \mathbb{Z}^2$ with $a^2 + 5b^2 \le x$, apart from $(0, 0)$. Deduce directly that this number divided by $x$ tends to $\pi/(2\sqrt5)$.

### Notes and history

The module `Mathlib.NumberTheory.NumberField.DedekindZeta` gives D. Marcus, *Number Fields*, as its reference, and the proof of this section has the same steps. The same counting argument with the Euler product gives the analytic class number formula in other forms, for example for the zeta function of an order or with a condition on the residues of the ideals.

### Reference

<?reference?>
