---
title: Hardy's function and the zeros of zeta
kind: theory
modules:
  - Mathlib.NumberTheory.LSeries.HardyZ
  - Mathlib.NumberTheory.LSeries.ZetaZeros
explains:
  E2: [abs_hardyZ, continuous_hardyZ, hardyZ_eq_zero_iff, hardyZ_neg, isClosed_riemannZetaZeros, isDiscrete_riemannZetaZeros, IsCompact.inter_riemannZetaZeros_finite]
  E1: auto
lower:
  abs_hardyZ: "the basic property of the definition hardyZ: its absolute value is the modulus of riemannZeta on the critical line, a consequence of completedRiemannZeta = Gammaℝ times riemannZeta"
  continuous_hardyZ: "the continuity of hardyZ, from differentiableAt_completedZeta and the continuity of Complex.Gammaℝ, the hypothesis for the intermediate value theorem"
  hardyZ_eq_zero_iff: "a direct consequence of abs_hardyZ, the reason for the definition hardyZ"
  hardyZ_neg: "the symmetry of hardyZ under t to -t, from completedRiemannZeta_one_sub and Complex.Gammaℝ_conj"
  isClosed_riemannZetaZeros: "a topological property of the zero set riemannZetaZeros, from the continuity of riemannZeta away from 1 and riemannZeta_eventually_ne_zero_nhds_one"
  isDiscrete_riemannZetaZeros: "the identity theorem for the analytic function riemannZeta on the complement of 1, applied to its zero set riemannZetaZeros"
  IsCompact.inter_riemannZetaZeros_finite: "the consequence of isClosed_riemannZetaZeros and isDiscrete_riemannZetaZeros that a closed discrete set meets a compact set in a finite set"
families: []
requires: [V12.C02, V13, V19]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Hardy's function and the zeros of zeta

### Overview

The Riemann hypothesis says that each nontrivial zero of $\zeta$ lies on the critical line $\operatorname{Re}s = \frac12$. To study the zeros on this line, it is useful to have a real function of a real variable that vanishes exactly at them. Then a change of sign proves a zero, by the intermediate value theorem. Hardy's function $Z(t)$ is such a function. This section defines it, proves that it is real, even and continuous, and that $\lvert Z(t)\rvert = \lvert\zeta(\frac12 + it)\rvert$.

The second part of the section is about the set of all zeros of $\zeta$ in $\mathbb{C}$. The set is closed and discrete, so each compact set contains only finitely many zeros. These facts are the base of the counting of zeros: the number $N(T)$ of zeros with $0 < \operatorname{Im}s \leq T$ is finite.

Both parts use the functional equation $\Lambda(1 - s) = \Lambda(s)$ of Section 11 and the analytic continuation of $\zeta$ to $\mathbb{C} \setminus \{1\}$. The second part also uses the fact that $\zeta$ has no zero near $1$, from Section 8.

### Definitions

Recall from Section 11 the gamma factor $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$, `Complex.Gammaℝ`, and the completed zeta function $\Lambda(s) = \Gamma_{\mathbb{R}}(s)\zeta(s)$, `completedRiemannZeta`. For $\operatorname{Re}s > 0$, $\Gamma_{\mathbb{R}}(s) \neq 0$, by `Complex.Gammaℝ_ne_zero_of_re_pos`. The function $\Lambda$ is holomorphic away from $0$ and $1$, by `differentiableAt_completedZeta`.

**Definition (Hardy's function).** For $t \in \mathbb{R}$,
$$Z(t) = \frac{\operatorname{Re}\Lambda(\frac12 + it)}{\lvert\Gamma_{\mathbb{R}}(\frac12 + it)\rvert}.$$

This is `hardyZ` of Section 4, a function `ℝ → ℝ`. The real part in the definition only makes the type real: the next Proposition shows that $\Lambda(\frac12 + it)$ is real.

**Definition (Zero set).** The zero set of $\zeta$ is $\{s \in \mathbb{C} : \zeta(s) = 0\}$, `riemannZetaZeros` of Section 8.

In Mathlib, $\zeta(1)$ is a finite junk value. Section 8 proves that it is not $0$, `riemannZeta_one_ne_zero`, so $1$ is not in the zero set. The zero set contains the trivial zeros $-2, -4, -6, \dots$, by `riemannZeta_neg_two_mul_nat_add_one`, and the nontrivial zeros in the strip $0 < \operatorname{Re}s < 1$.

A subset $D$ of a topological space is *discrete* if each point of $D$ has a neighbourhood that contains no other point of $D$. This is the predicate `IsDiscrete`.

### Theorems and proofs

**Lemma (Conjugation).** For all $s \in \mathbb{C}$, $\Lambda(\bar s) = \overline{\Lambda(s)}$ and $\Gamma_{\mathbb{R}}(\bar s) = \overline{\Gamma_{\mathbb{R}}(s)}$.

*Proof idea.* For $\operatorname{Re}s > 1$, $\zeta(s) = \sum n^{-s}$ and $\Gamma(s) = \int_0^\infty t^{s - 1}e^{-t}\,dt$ have real coefficients, so they commute with conjugation. The identity theorem extends the symmetry of $\zeta$ to $\mathbb{C} \setminus \{1\}$, and Section 8 proves it as `riemannZeta_conj`. For $\Gamma_{\mathbb{R}}$ the same argument applies, `Complex.Gammaℝ_conj`. For $\Lambda$ on $\operatorname{Re}s \leq 0$, apply the functional equation, `completedRiemannZeta_conj`. $\square$

**Proposition (Reality on the critical line).** For $t \in \mathbb{R}$, $\Lambda(\frac12 + it)$ is real, and $Z(t) = \Lambda(\frac12 + it)/\lvert\Gamma_{\mathbb{R}}(\frac12 + it)\rvert$.

*Proof.* Let $s = \frac12 + it$. Then $\bar s = \frac12 - it = 1 - s$. By the Lemma and the functional equation,
$$\overline{\Lambda(s)} = \Lambda(\bar s) = \Lambda(1 - s) = \Lambda(s).$$
So $\Lambda(s)$ is real, and it is equal to its real part. $\square$

In Mathlib the two statements are `completedRiemannZeta_half_add_mul_I_im` and `ofReal_hardyZ`.

**Proposition.** For $t \in \mathbb{R}$, $\lvert Z(t)\rvert = \lvert\zeta(\frac12 + it)\rvert$.

*Proof.* Let $s = \frac12 + it$. Since $s \neq 0$, $\Lambda(s) = \Gamma_{\mathbb{R}}(s)\zeta(s)$, and $\Gamma_{\mathbb{R}}(s) \neq 0$ since $\operatorname{Re}s > 0$. By the previous Proposition, $\lvert Z(t)\rvert = \lvert\Lambda(s)\rvert/\lvert\Gamma_{\mathbb{R}}(s)\rvert = \lvert\zeta(s)\rvert$. $\square$

::: mathlib
`abs_hardyZ` · `Mathlib.NumberTheory.LSeries.HardyZ`

The statement is `|hardyZ t| = ‖riemannZeta (1 / 2 + t * I)‖` for all `t : ℝ`. The left side is the absolute value of a real number and the right side is the norm of a complex number.

<?decl abs_hardyZ?>
:::

**Corollary.** For $t \in \mathbb{R}$, $Z(t) = 0$ if and only if $\zeta(\frac12 + it) = 0$.

*Proof.* A real number is $0$ if and only if its absolute value is $0$, and the same holds for the norm of a complex number. Apply the Proposition. $\square$

::: mathlib
`hardyZ_eq_zero_iff` · `Mathlib.NumberTheory.LSeries.HardyZ`

The statement is `hardyZ t = 0 ↔ riemannZeta (1 / 2 + t * I) = 0`. The module docstring calls it the reason the definition exists.

<?decl hardyZ_eq_zero_iff?>
:::

**Proposition.** $Z$ is an even function: $Z(-t) = Z(t)$ for $t \in \mathbb{R}$.

*Proof.* Let $s = \frac12 + it$. Then $\frac12 - it = 1 - s$, so $\Lambda(\frac12 - it) = \Lambda(1 - s) = \Lambda(s)$ by the functional equation. Also $\frac12 - it = \bar s$, so $\Gamma_{\mathbb{R}}(\frac12 - it) = \overline{\Gamma_{\mathbb{R}}(s)}$ by the Lemma, and the two absolute values are equal. $\square$

::: mathlib
`hardyZ_neg` · `Mathlib.NumberTheory.LSeries.HardyZ`

The statement is `hardyZ (-t) = hardyZ t`. With it, the zeros of $\zeta$ on the critical line are symmetric about the real axis.

<?decl hardyZ_neg?>
:::

**Proposition.** $Z$ is continuous on $\mathbb{R}$.

*Proof.* The point $\frac12 + it$ is never $0$ or $1$, so $\Lambda$ is holomorphic near it, and $t \mapsto \operatorname{Re}\Lambda(\frac12 + it)$ is continuous. The function $t \mapsto \lvert\Gamma_{\mathbb{R}}(\frac12 + it)\rvert$ is continuous and never $0$, since $\Gamma$ is holomorphic and nonzero on $\operatorname{Re}s > 0$. A quotient of continuous real functions with a nonzero denominator is continuous. $\square$

::: mathlib
`continuous_hardyZ` · `Mathlib.NumberTheory.LSeries.HardyZ`

The statement is `Continuous hardyZ`. The proof uses `differentiableAt_completedZeta` for the numerator and `Complex.Gammaℝ_ne_zero_of_re_pos` for the denominator.

<?decl continuous_hardyZ?>
:::

**Corollary (Sign changes give zeros).** Let $a < b$ be real with $Z(a)Z(b) < 0$. Then $\zeta(\frac12 + it) = 0$ for some $t \in (a, b)$.

*Proof.* $Z$ is continuous and changes sign on $[a, b]$, so it has a zero $t \in (a, b)$, by the intermediate value theorem. By the Corollary above, $\zeta(\frac12 + it) = 0$. $\square$

The rest of this part is about the whole zero set. Two facts from earlier sections are necessary. The function $\zeta$ is analytic on the open connected set $\mathbb{C} \setminus \{1\}$, `analyticOn_riemannZeta`. And $\zeta$ has no zero in a neighbourhood of $1$, `riemannZeta_eventually_ne_zero_nhds_one` of Section 8: near $1$ the pole makes $\lvert\zeta(s)\rvert$ large, and at $1$ itself the junk value is not $0$.

**Proposition.** The zero set of $\zeta$ is closed in $\mathbb{C}$.

*Proof.* Let $s_0$ be a point with $\zeta(s_0) \neq 0$. If $s_0 = 1$, the fact from Section 8 gives a neighbourhood of $1$ without zeros. If $s_0 \neq 1$, then $\zeta$ is continuous at $s_0$, so $\zeta(s) \neq 0$ for all $s$ near $s_0$. So the complement of the zero set is open. $\square$

::: mathlib
`isClosed_riemannZetaZeros` · `Mathlib.NumberTheory.LSeries.ZetaZeros`

The statement is `IsClosed riemannZetaZeros`. Mathlib proves it and the next result together: the complement of the zero set is in the filter `Filter.codiscrete ℂ`, and a set is codiscrete if and only if its complement is closed and discrete.

<?decl isClosed_riemannZetaZeros?>
:::

**Proposition.** The zero set of $\zeta$ is discrete.

*Proof.* Let $\zeta(s_0) = 0$. Then $s_0 \neq 1$. The open set $\mathbb{C} \setminus \{1\}$ is connected, $\zeta$ is analytic on it, and $\zeta(2) \neq 0$, so $\zeta$ is not identically $0$ there. By the identity theorem, the zeros of $\zeta$ in $\mathbb{C} \setminus \{1\}$ have no accumulation point in $\mathbb{C} \setminus \{1\}$. In particular, $s_0$ has a neighbourhood with no other zero. $\square$

::: mathlib
`isDiscrete_riemannZetaZeros` · `Mathlib.NumberTheory.LSeries.ZetaZeros`

The statement is `IsDiscrete riemannZetaZeros`. The identity theorem in the form that Mathlib uses is `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin`, and the value $\zeta(2) \neq 0$ comes from `riemannZeta_ne_zero_of_one_le_re`.

<?decl isDiscrete_riemannZetaZeros?>
:::

**Corollary.** Each compact set $K \subseteq \mathbb{C}$ contains only finitely many zeros of $\zeta$.

*Proof.* Let $D$ be the zero set. Then $K \cap D$ is a closed subset of the compact set $K$, so it is compact. Each point of $K \cap D$ has an open neighbourhood that meets $D$ in this point only, since $D$ is discrete. These neighbourhoods cover $K \cap D$. A finite subcover exists, and each of its sets contains only one point of $K \cap D$. So $K \cap D$ is finite. $\square$

::: mathlib
`IsCompact.inter_riemannZetaZeros_finite` · `Mathlib.NumberTheory.LSeries.ZetaZeros`

The statement is `(S ∩ riemannZetaZeros).Finite` for a set `S : Set ℂ` with `IsCompact S`. The same module gives the form with filters, `tendsto_riemannZeta_cofinite_cocompact`: each sequence of distinct zeros tends to infinity.

<?decl IsCompact.inter_riemannZetaZeros_finite?>
:::

For example, the zeros of $\zeta$ in the rectangle $0 \leq \operatorname{Re}s \leq 1$, $0 \leq \operatorname{Im}s \leq T$ are finite in number, for each $T > 0$. So the zeros in the strip can be listed by their imaginary parts, and the counting function $N(T)$ is well defined.

### Examples

**Example (The value at $0$).** At $t = 0$, $\Gamma_{\mathbb{R}}(\frac12) = \pi^{-1/4}\Gamma(\frac14)$ is a positive real number. So $Z(0) = \Lambda(\frac12)/\Gamma_{\mathbb{R}}(\frac12) = \zeta(\frac12) \approx -1.4604$. In general $\Gamma_{\mathbb{R}}(\frac12 + it) = \lvert\Gamma_{\mathbb{R}}(\frac12 + it)\rvert e^{i\theta(t)}$ for a real angle $\theta(t)$, and then $Z(t) = e^{i\theta(t)}\zeta(\frac12 + it)$. The function $\theta$ is the Riemann-Siegel theta function. The factor $e^{i\theta(t)}$ turns $\zeta(\frac12 + it)$ onto the real axis.

**Example (The first zero).** Numerical values are $Z(14) \approx -0.106$ and $Z(15) \approx 0.720$. By the Corollary on sign changes, $\zeta$ has a zero $\frac12 + it$ with $14 < t < 15$. A finer computation gives $Z(14.13) \approx -0.0037$ and $Z(14.14) \approx 0.0042$, so the zero has $14.13 < t < 14.14$. The true value is $t \approx 14.1347$. Since $Z$ is even, $\zeta(\frac12 - it) = 0$ too. These numbers come from a computation outside Mathlib: the library proves the method, not the numerical values.

**Example (Zeros in a disc).** The closed disc $\lvert s\rvert \leq 15$ is compact, so it contains only finitely many zeros. It contains the seven trivial zeros $-2, -4, \dots, -14$. Numerical computation shows that the only nontrivial zeros in it are $\frac12 \pm 14.1347\,i$, since the next ordinate is about $21.02$. So the disc contains $9$ zeros.

**Counterexample (Why the pole matters).** The proof of closedness needs the behaviour of $\zeta$ near $1$. Consider $f(s) = \sin\bigl(\pi/(1 - s)\bigr)$, which is analytic on $\mathbb{C} \setminus \{1\}$. Its zeros are the points $1 - \frac1k$ for the nonzero integers $k$, and they accumulate at $1$. If $f(1)$ is given the junk value $0$, the zero set is closed but not discrete. If $f(1)$ is given the junk value $1$, the zero set is discrete but not closed, and the compact set $[0, 1]$ contains infinitely many zeros. For $\zeta$ neither case occurs, because $1$ is a simple pole and not an essential singularity.

**Counterexample (A discrete set that is not closed).** The set $\{1/n : n \geq 1\}$ is discrete in $\mathbb{C}$, but its intersection with the compact set $[0, 1]$ is infinite. So in the Corollary both hypotheses, closed and discrete, are necessary.

### The library around it

The module `Mathlib.NumberTheory.LSeries.HardyZ` defines `hardyZ` and proves its basic properties. The module `Mathlib.NumberTheory.LSeries.ZetaZeros` defines `riemannZetaZeros` and proves the topological facts.

- `abs_hardyZ`: the absolute value of $Z(t)$ is the modulus of $\zeta(\frac12 + it)$.
- `hardyZ_eq_zero_iff`: $Z(t) = 0$ if and only if $\zeta(\frac12 + it) = 0$.
- `hardyZ_neg`: $Z(-t) = Z(t)$.
- `continuous_hardyZ`: $Z$ is continuous on $\mathbb{R}$.
- `isClosed_riemannZetaZeros`: the zero set of $\zeta$ is closed in $\mathbb{C}$.
- `isDiscrete_riemannZetaZeros`: the zero set of $\zeta$ is discrete.
- `IsCompact.inter_riemannZetaZeros_finite`: a compact set meets the zero set in a finite set.

The supporting results on the critical line are `conj_completedRiemannZeta_half_add_mul_I`, which says $\overline{\Lambda(\frac12 + it)} = \Lambda(\frac12 + it)$, and `completedRiemannZeta_half_add_mul_I_im`, which says that the imaginary part is $0$. The membership test of the zero set is `mem_riemannZetaZeros`. The Riemann hypothesis, `RiemannHypothesis` of Section 4, is a statement about the points of `riemannZetaZeros` that are not trivial zeros. The module docstring of `Mathlib.NumberTheory.LSeries.HardyZ` lists the relation of $Z$ to the Riemann-Siegel theta function as work for the future.

### Exercises

1. (A) Use `hardyZ_neg` and `hardyZ_eq_zero_iff` to show that $\zeta(\frac12 + it) = 0$ implies $\zeta(\frac12 - it) = 0$. Then prove the same statement with the Lemma on conjugation in place of $Z$.
2. (A) Show that $Z(t) = \zeta(\frac12 + it)$ is false for some $t$, by a comparison of the imaginary parts: $Z(t)$ is real, but $\zeta(\frac12 + it)$ is not real for all $t$.
3. (B) Let $s_0$ be a nontrivial zero of $\zeta$. Show that $\bar s_0$, $1 - s_0$ and $1 - \bar s_0$ are zeros too. When are these four points not distinct?
4. (B) Show that each bounded subset of $\mathbb{C}$ contains only finitely many zeros of $\zeta$, and deduce that the zero set is countable.
5. (B) Prove the topological step of the Corollary in general: in a Hausdorff space, a closed discrete subset of a compact set is finite. Give an example of a discrete subset of $[0, 1]$ that is infinite.
6. (C) Let $Z$ change sign at $n$ points of $(0, T)$. Show that $\zeta$ has at least $n$ zeros $\frac12 + it$ with $0 < t < T$. Explain why a zero of $\zeta$ of even order on the line is not found by this method.

### Notes and history

Hardy used the function $Z$ to prove that $\zeta$ has infinitely many zeros on the critical line. His proof compares integrals of $Z(t)$ and of $\lvert Z(t)\rvert$ over long intervals, and shows that $Z$ changes sign in each of them. Later work showed that a positive proportion of the zeros lies on the line. The numerical verification of the Riemann hypothesis for the first zeros uses the same principle as the Corollary on sign changes: one counts the sign changes of $Z$ up to height $T$, with the Riemann-Siegel formula for fast evaluation, and compares the count with $N(T)$, computed with the argument principle. The fact that each compact set contains only finitely many zeros makes $N(T)$ a finite number, which is the starting point of this method.

### Reference

<?reference?>
