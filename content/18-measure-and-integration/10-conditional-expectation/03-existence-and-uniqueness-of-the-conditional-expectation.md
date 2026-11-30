---
title: Existence and uniqueness of the conditional expectation
kind: theory
modules:
  - Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
explains:
  E3: [MeasureTheory.condExp, MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq]
  E2: [MeasureTheory.stronglyMeasurable_condExp, MeasureTheory.integrable_condExp]
  E1: auto
lower:
  MeasureTheory.stronglyMeasurable_condExp: "a basic property of the definition condExp, condition 1 of the definition in this section, true with no hypothesis because of the junk value"
  MeasureTheory.integrable_condExp: "a basic property of the definition condExp, condition 2 of the definition in this section, true with no hypothesis because of the junk value"
families: []
requires: [V18.C02, V18.C04, V18.C05, V18.C06, V18.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Existence and uniqueness of the conditional expectation

### Overview

Roll a fair die and let $f$ be the number that it shows. Suppose that a friend only tells you whether the number is even or odd. Your best guess of $f$ is then $4$ if the number is even and $3$ if it is odd: the average of $f$ over the set of outcomes that you cannot tell apart. This guess is a new function, constant on the sets that the partial information can see. It is the *conditional expectation* of $f$ given that information.

In measure theory the information is a σ-algebra $m$ that is smaller than the σ-algebra $m_0$ of the space. The guess must be $m$-measurable, and it must have the same integral as $f$ over each set of $m$. Section 1 of this chapter describes how Mathlib constructs such a function through $L^2$ and $L^1$. This section gives the classical proof of existence through the theorem of Radon and Nikodym, the proof of uniqueness, and the first properties, each with a full proof. The proofs are for real functions on a finite measure space. Section 2 of this chapter and the Mathlib box explain the general case.

### Definitions

Throughout, $(\alpha, m_0, \mu)$ is a measure space and $m \le m_0$ is a sub-σ-algebra: each set of $m$ is in $m_0$. A function is *$m$-measurable* if it is measurable for $m$ on $\alpha$. The *trim* $\nu = \mu|_m$ is the measure on $(\alpha, m)$ given by $\nu(s) = \mu(s)$ for $s \in m$ (Chapter 2). It is a measure because the countable additivity of $\mu$ on $m_0$ holds in particular on $m$.

**Definition (Conditional expectation).** Let $f : \alpha \to \mathbb{R}$ be integrable for $\mu$. A *conditional expectation* of $f$ given $m$ is a function $g : \alpha \to \mathbb{R}$ such that

1. $g$ is $m$-measurable;
2. $g$ is integrable for $\mu$;
3. $\int_s g \, d\mu = \int_s f \, d\mu$ for each $s \in m$.

The uniqueness theorem below shows that two conditional expectations of $f$ agree $\mu$-almost everywhere. One writes $\mathbb{E}[f \mid m]$ for any of them, and statements about it hold almost everywhere.

The definition asks for two things that pull in opposite directions. Condition 1 says that $g$ uses only the information in $m$. Condition 3 says that $g$ keeps all the information about $f$ that the sets of $m$ can detect. The first properties follow directly from the definition.

- If $f$ is itself $m$-measurable, then $g = f$ satisfies the three conditions.
- If $m = \{\emptyset, \alpha\}$ and $\mu$ is a probability measure, an $m$-measurable function is constant, and the constant $c = \int f \, d\mu$ satisfies condition 3 for $s = \alpha$. So $\mathbb{E}[f \mid m] = \int f \, d\mu$.
- Taking $s = \alpha$ in condition 3 gives $\int \mathbb{E}[f \mid m] \, d\mu = \int f \, d\mu$.

::: mathlib
`MeasureTheory.condExp` · `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`

The function `condExp m μ f`, with notation `μ[f | m]`, is defined for `f` with values in a complete normed space `E` and for any measure whose trim `μ.trim hm` is σ-finite. Mathlib does not use the theorem of Radon and Nikodym: it projects orthogonally in $L^2$ and extends to $L^1$ by continuity, as in Section 1 of this chapter. The function is total, with the junk value $0$ if $f$ is not integrable, if $m \not\le m_0$ or if the trim is not σ-finite.

<?decl MeasureTheory.condExp?>
:::

### Theorems and proofs

The first lemma lets an integral of an $m$-measurable function move between $\mu$ and its trim $\nu$. The proof is the standard induction of integration theory: indicators, simple functions, then monotone limits.

**Lemma (Integrals against the trim).** Let $h : \alpha \to [0, \infty]$ be $m$-measurable. Then $\int h \, d\nu = \int h \, d\mu$.

*Proof.* If $h = \mathbf{1}_s$ with $s \in m$, both sides are $\nu(s) = \mu(s)$. Both sides are additive and positively homogeneous in $h$, so the equality holds for each nonnegative simple function that is $m$-measurable. A general $m$-measurable $h \ge 0$ is the increasing limit of a sequence $h_k$ of $m$-measurable simple functions (Chapter 4, Section 1: the construction of the approximation uses only preimages of intervals under $h$, and these are in $m$). The monotone convergence theorem, `MeasureTheory.lintegral_iSup` of Chapter 4, Section 2, applies on both sides:
$$\int h \, d\nu = \lim_k \int h_k \, d\nu = \lim_k \int h_k \, d\mu = \int h \, d\mu. \qquad \square$$

::: mathlib
`MeasureTheory.lintegral_trim` · `Mathlib.MeasureTheory.Integral.Lebesgue.Add`

It takes `hm : m ≤ m0` and a function that is `Measurable[m]`, and states `∫⁻ a, f a ∂μ.trim hm = ∫⁻ a, f a ∂μ`. The Bochner form `MeasureTheory.integral_trim` follows by splitting a real function into its positive and negative parts.

<?decl MeasureTheory.lintegral_trim?>
<?decl MeasureTheory.integral_trim?>
:::

**Theorem (Uniqueness).** Let $g_1, g_2$ be $m$-measurable and integrable with $\int_s g_1 \, d\mu = \int_s g_2 \, d\mu$ for each $s \in m$. Then $g_1 = g_2$ $\mu$-almost everywhere.

*Proof.* Let $s = \{g_1 > g_2\}$. It is in $m$, because $g_1$ and $g_2$ are $m$-measurable. By the hypothesis and the linearity of the integral, $\int_s (g_1 - g_2) \, d\mu = 0$. The integrand is strictly positive on $s$. A nonnegative function with integral $0$ vanishes almost everywhere (Chapter 4, Section 1). So $\mathbf{1}_s (g_1 - g_2) = 0$ almost everywhere, and $\mu(s) = 0$. In the same way $\mu(\{g_2 > g_1\}) = 0$. So $g_1 = g_2$ outside a null set. $\square$

The proof uses condition 1 in an essential way: the set $\{g_1 > g_2\}$ must be a test set in $m$. A function that is only $m_0$-measurable cannot be identified from its integrals over the sets of $m$.

::: mathlib
`MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq` · `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`

This is the uniqueness theorem in the form that proofs use: a function `g` that is almost everywhere strongly measurable for `m`, integrable on the sets of `m` of finite measure, and has the same integrals as `f` on these sets, is almost everywhere equal to `μ[f | m]`. The hypotheses are `hm : m ≤ m₀`, the class `SigmaFinite (μ.trim hm)` and `Integrable f μ`. The test sets satisfy `MeasurableSet[m] s` and `μ s < ∞`. Section 5 of this chapter proves the general results on functions determined by their integrals that the Mathlib proof uses.

<?decl MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq?>
:::

**Theorem (Existence).** Let $\mu$ be a finite measure and let $f : \alpha \to \mathbb{R}$ be integrable. Then $f$ has a conditional expectation given $m$.

*Proof.* *Step 1: $f \ge 0$.* For $s \in m$ put $\rho(s) = \int_s f \, d\mu$. This is a measure on $(\alpha, m)$: it is the measure with density $f$ of Chapter 4, Section 3, restricted to the sets of $m$. It is finite, since $\rho(\alpha) = \int f \, d\mu < \infty$. The trim $\nu$ is finite, since $\nu(\alpha) = \mu(\alpha)$. If $s \in m$ and $\nu(s) = 0$, then $\mu(s) = 0$ and $\rho(s) = \int_s f \, d\mu = 0$. So $\rho \ll \nu$ on $(\alpha, m)$.

The theorem of Radon and Nikodym, `MeasureTheory.Measure.withDensity_rnDeriv_eq` of Chapter 4, Section 3, applies on the measure space $(\alpha, m, \nu)$. It gives an $m$-measurable $h : \alpha \to [0, \infty]$ with
$$\rho(s) = \int_s h \, d\nu \quad \text{for each } s \in m.$$
Then $\int h \, d\nu = \rho(\alpha) < \infty$, so the set $N = \{h = \infty\}$ is in $m$ and $\nu(N) = 0$. Replace $h$ by $0$ on $N$. The new $h$ is real, $m$-measurable, and has the same integrals over sets of $m$.

For $s \in m$, the function $\mathbf{1}_s h$ is $m$-measurable. The lemma on integrals against the trim gives
$$\int_s h \, d\mu = \int \mathbf{1}_s h \, d\mu = \int \mathbf{1}_s h \, d\nu = \rho(s) = \int_s f \, d\mu.$$
With $s = \alpha$ this gives $\int h \, d\mu = \int f \, d\mu < \infty$, so $h$ is integrable for $\mu$. Thus $g = h$ satisfies the three conditions.

*Step 2: general $f$.* Write $f = f^+ - f^-$ with $f^+ = \max(f, 0)$ and $f^- = \max(-f, 0)$. Both are nonnegative and integrable. Step 1 gives conditional expectations $g^+$ of $f^+$ and $g^-$ of $f^-$. The function $g = g^+ - g^-$ is $m$-measurable and integrable, and for $s \in m$,
$$\int_s g \, d\mu = \int_s g^+ \, d\mu - \int_s g^- \, d\mu = \int_s f^+ \, d\mu - \int_s f^- \, d\mu = \int_s f \, d\mu. \qquad \square$$

The finiteness of $\mu$ is used twice: for the theorem of Radon and Nikodym, which needs $\nu$ σ-finite, and for $\nu(\alpha) < \infty$. The proof works without change when the trim $\nu$ is σ-finite. When $\nu$ is not σ-finite the theorem can fail, as the counterexample below shows. This is why Mathlib asks for the class `SigmaFinite (μ.trim hm)`.

::: mathlib
`MeasureTheory.setIntegral_condExp` · `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`

This is condition 3 for the Mathlib function: under `hm`, `[SigmaFinite (μ.trim hm)]` and `Integrable f μ`, the integral of `μ[f | m]` over a set of `m` is the integral of `f`. Conditions 1 and 2 are `MeasureTheory.stronglyMeasurable_condExp` and `MeasureTheory.integrable_condExp`, which need no hypothesis.

<?decl MeasureTheory.setIntegral_condExp?>
:::

**Proposition (Measurability and integrability of the Mathlib function).** Let $E$ be a Banach space and $f : \alpha \to E$ any function. Then the Mathlib function $\mu[f \mid m]$ is $m$-strongly measurable and integrable for $\mu$, with no hypothesis on $m$, $\mu$ or $f$.

*Proof.* Use the three cases of the definition in Section 1. If $m \not\le m_0$, or the trim is not σ-finite, or $f$ is not integrable, the value is $0$, which is $m$-strongly measurable and integrable. If $f$ is integrable and $m$-strongly measurable, the value is $f$. Otherwise the value is an $m$-strongly measurable representative of a class in $L^1(\mu; E)$. It is integrable, since it is almost everywhere equal to an element of $L^1$. $\square$

Thus conditions 1 and 2 of the definition hold for the Mathlib function in all cases, and only condition 3 needs hypotheses.

Every property below follows from uniqueness: compute a candidate, check the three conditions, and conclude.

**Proposition (First properties).** Let $\mu$ be finite and $f, f_1, f_2$ integrable. Then, almost everywhere:

1. $\mathbb{E}[a f_1 + b f_2 \mid m] = a \, \mathbb{E}[f_1 \mid m] + b \, \mathbb{E}[f_2 \mid m]$ for real $a, b$;
2. $\mathbb{E}[f \mid m] = f$ if $f$ is $m$-measurable;
3. $f_1 \le f_2$ almost everywhere implies $\mathbb{E}[f_1 \mid m] \le \mathbb{E}[f_2 \mid m]$;
4. $|\mathbb{E}[f \mid m]| \le \mathbb{E}[|f| \mid m]$, and so $\int |\mathbb{E}[f \mid m]| \, d\mu \le \int |f| \, d\mu$;
5. if $m_1 \le m_2 \le m_0$, then $\mathbb{E}[\mathbb{E}[f \mid m_2] \mid m_1] = \mathbb{E}[f \mid m_1]$.

*Proof.* Part 1. The right side is $m$-measurable and integrable, and its integral over $s \in m$ is $a \int_s f_1 + b \int_s f_2 = \int_s (a f_1 + b f_2)$. Uniqueness gives the equality.

Part 2. This is the first property after the definition, together with uniqueness.

Part 3. Let $g_i = \mathbb{E}[f_i \mid m]$ and $s = \{g_1 > g_2\} \in m$. Then $\int_s (g_1 - g_2) \, d\mu = \int_s (f_1 - f_2) \, d\mu \le 0$. The integrand on the left is strictly positive on $s$, so $\mu(s) = 0$, as in the proof of uniqueness.

Part 4. From $-|f| \le f \le |f|$, parts 1 and 3 give $-\mathbb{E}[|f| \mid m] \le \mathbb{E}[f \mid m] \le \mathbb{E}[|f| \mid m]$. This is the first claim. Integrate it and use $\int \mathbb{E}[|f| \mid m] \, d\mu = \int |f| \, d\mu$.

Part 5. Let $g = \mathbb{E}[f \mid m_2]$ and $h = \mathbb{E}[g \mid m_1]$. The function $h$ is $m_1$-measurable and integrable. For $s \in m_1$, also $s \in m_2$, so
$$\int_s h \, d\mu = \int_s g \, d\mu = \int_s f \, d\mu.$$
So $h$ is a conditional expectation of $f$ given $m_1$. $\square$

::: mathlib
`MeasureTheory.condExp_condExp_of_le` · `Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic`

Part 5, the tower property, with `hm₂ : m₂ ≤ m₀` and the σ-finite class for the trim to `m₂`. Part 1 is `MeasureTheory.condExp_add` with `MeasureTheory.condExp_smul`, part 2 is `MeasureTheory.condExp_of_stronglyMeasurable`, part 3 is `MeasureTheory.condExp_mono` and the integral bound of part 4 is `MeasureTheory.integral_abs_condExp_le`.

<?decl MeasureTheory.condExp_condExp_of_le?>
<?decl MeasureTheory.condExp_mono?>
<?decl MeasureTheory.integral_abs_condExp_le?>
:::

### Examples

**Example (A finite partition).** Let $\alpha = A_1 \cup \dots \cup A_k$ be a partition into sets of $m_0$ with $\mu(A_i) > 0$, and let $m$ be the σ-algebra of the unions of the $A_i$. A function is $m$-measurable if and only if it is constant on each $A_i$. So
$$\mathbb{E}[f \mid m] = \sum_{i = 1}^k \Big( \frac{1}{\mu(A_i)} \int_{A_i} f \, d\mu \Big) \mathbf{1}_{A_i}.$$
Condition 3 holds for $s = A_i$ by construction, and for a union of the $A_i$ by additivity. For the die of the overview, $\alpha = \{1, \dots, 6\}$ with $\mu(\{j\}) = \frac{1}{6}$, $A_1 = \{2, 4, 6\}$ and $A_2 = \{1, 3, 5\}$. The value on $A_1$ is $2 \cdot \frac{1}{6}(2 + 4 + 6) = 4$, and the value on $A_2$ is $3$. On $[0, 1]$ with Lebesgue measure, $f(x) = x$ and $A_1 = [0, \frac{1}{2})$, $A_2 = [\frac{1}{2}, 1]$, the values are $\frac{1}{4}$ and $\frac{3}{4}$.

**Example (Integrating out a variable).** Let $\alpha = [0, 1]^2$ with Lebesgue measure $\lambda \otimes \lambda$, and let $m$ be the σ-algebra of the sets $B \times [0, 1]$ with $B$ a Borel subset of $[0, 1]$. An $m$-measurable function depends only on the first coordinate. For integrable $f$, put
$$g(x, y) = \int_0^1 f(x, y') \, dy'.$$
By the theorem of Fubini (`MeasureTheory.integral_prod`, Chapter 6, Section 2), $g$ is defined for almost every $x$, is $m$-measurable and is integrable. For $s = B \times [0, 1]$, Fubini again gives
$$\int_s g = \int_B \int_0^1 f(x, y') \, dy' \, dx = \int_s f.$$
So $\mathbb{E}[f \mid m] = g$. For $f(x, y) = x + y^2$, the result is $x + \frac{1}{3}$.

**Example (The two extreme σ-algebras).** If $m = m_0$, every integrable $f$ is $m$-measurable, and $\mathbb{E}[f \mid m_0] = f$. If $m = \{\emptyset, \alpha\}$ and $\mu$ is a probability measure, $\mathbb{E}[f \mid m]$ is the constant $\int f \, d\mu$. The conditional expectation interpolates between full information and no information.

**Counterexample (A trim that is not σ-finite).** Let $\alpha = \mathbb{R}$ with Lebesgue measure on the Borel sets, and let $m = \{\emptyset, \mathbb{R}\}$. The trim has $\nu(\mathbb{R}) = \infty$, so it is not σ-finite. An $m$-measurable function is a constant $c$. Let $f = \mathbf{1}_{[0, 1]}$. Condition 2 forces $c = 0$, since a nonzero constant is not integrable. Then condition 3 for $s = \mathbb{R}$ reads $0 = 1$. So $f$ has no conditional expectation given $m$. Mathlib returns the junk value $0$ in this case.

### The library around it

- `MeasureTheory.stronglyMeasurable_condExp`: the function `μ[f | m]` is `StronglyMeasurable[m]`, for all `m`, `μ` and `f`.
- `MeasureTheory.integrable_condExp`: the function `μ[f | m]` is `Integrable` for `μ`, for all `m`, `μ` and `f`.

Section 1 of this chapter describes the Mathlib construction and the lemmas `MeasureTheory.condExpL2`, `MeasureTheory.condExpL1CLM` and `MeasureTheory.condExp_ae_eq_condExpL1` that connect the three steps. Section 2 gives the properties beyond this section: the pull out property `MeasureTheory.condExp_stronglyMeasurable_mul_of_bound`, the contraction in $L^p$, the conditional inequality of Jensen and the relation with the theorem of Radon and Nikodym. The lemma `MeasureTheory.condExp_bot` gives the case of the trivial σ-algebra, and `MeasureTheory.condExp_nonneg` the positivity.

Common errors of a learner:

- Forgetting the hypothesis `hm : m ≤ m₀`. It is an argument of most lemmas, and without it the value is the junk value $0$.
- Expecting equality of functions. Most lemmas give `=ᵐ[μ]`, an equality almost everywhere. The exception is `MeasureTheory.condExp_of_stronglyMeasurable`, which gives an equality of functions.
- Using the wrong σ-algebra for measurability. In `setIntegral_condExp`, the set must be measurable for `m`, not for `m₀`.

### Exercises

1. (A) On $[0, 1]$ with Lebesgue measure and the partition $[0, \frac{1}{3})$, $[\frac{1}{3}, 1]$, compute $\mathbb{E}[x^2 \mid m]$.
2. (A) Show that $\mathbb{E}[c \mid m] = c$ for a constant $c$ on a finite measure space.
3. (B) Let $h$ be bounded and $m$-measurable, and $f$ integrable. Show that $\mathbb{E}[h f \mid m] = h \, \mathbb{E}[f \mid m]$ almost everywhere. Hint: first take $h = \mathbf{1}_t$ with $t \in m$, then simple $h$, then use the dominated convergence theorem.
4. (B) Let $\mu$ be a probability measure and $f$ integrable. Suppose that $\mu(s \cap \{f \in B\}) = \mu(s) \mu(\{f \in B\})$ for each $s \in m$ and each Borel set $B$. Show that $\mathbb{E}[f \mid m] = \int f \, d\mu$.
5. (B) Show that $(\mathbb{E}[f \mid m])^2 \le \mathbb{E}[f^2 \mid m]$ almost everywhere for $f$ with $f^2$ integrable on a finite measure space. Hint: expand $\mathbb{E}[(f - g)^2 \mid m] \ge 0$ with $g = \mathbb{E}[f \mid m]$ and use Exercise 3.
6. (B) Extend the existence theorem to a measure whose trim $\nu$ is σ-finite. Hint: cut $\alpha$ into sets $A_k \in m$ of finite measure and glue.
7. (C) Let $f$ be square integrable on a finite measure space and $g = \mathbb{E}[f \mid m]$. Show that $\int (f - g) h \, d\mu = 0$ for each square integrable $m$-measurable $h$. Conclude that $g$ is the orthogonal projection of $f$ onto the $m$-measurable functions in $L^2$, as in the construction of Mathlib.

### Notes and history

The definition through integrals over the sets of a σ-algebra and the existence proof through the theorem of Radon and Nikodym are the standard ones of the texts on probability. The proof through orthogonal projection in $L^2$, which Mathlib follows, avoids the theorem of Radon and Nikodym and works for functions with values in a Banach space.

### Reference

<?reference?>
