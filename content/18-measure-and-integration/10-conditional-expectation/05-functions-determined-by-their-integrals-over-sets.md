---
title: Functions determined by their integrals over sets
kind: theory
modules:
  - Mathlib.MeasureTheory.Function.AEEqOfIntegral
  - Mathlib.MeasureTheory.Function.AEEqOfLIntegral
  - Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
  - Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
explains:
  E3: [MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq]
  E2: [MeasureTheory.ae_eq_zero_of_forall_dual, MeasureTheory.ae_eq_zero_of_forall_inner, MeasureTheory.AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq, MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq, MeasureTheory.Lp.ae_eq_zero_of_forall_setIntegral_eq_zero, MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq', MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite, MeasureTheory.AEMeasurable.ae_eq_of_forall_setLIntegral_eq, MeasureTheory.lpMeasSubgroup, MeasureTheory.Lp.induction_stronglyMeasurable, MeasureTheory.MemLp.induction_stronglyMeasurable]
  E1: auto
lower:
  MeasureTheory.ae_eq_zero_of_forall_dual: "a step of the proof of Integrable.ae_eq_of_forall_setIntegral_eq for values in a separable space"
  MeasureTheory.ae_eq_zero_of_forall_inner: "the form of ae_eq_zero_of_forall_dual for an inner product space, where the functionals are inner products with vectors"
  MeasureTheory.AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq: "a variant of Integrable.ae_eq_of_forall_setIntegral_eq for functions with a σ-finite support"
  MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq: "the form of AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq for classes in Lp with p finite and nonzero"
  MeasureTheory.Lp.ae_eq_zero_of_forall_setIntegral_eq_zero: "the special case of Lp.ae_eq_of_forall_setIntegral_eq with g equal to zero"
  MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq': "the form of Lp.ae_eq_of_forall_setIntegral_eq for a sub-σ-algebra, a technical step of the uniqueness of condExp"
  MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite: "the form of ae_eq_of_forall_setIntegral_eq_of_sigmaFinite for functions with values in the extended nonnegative reals"
  MeasureTheory.AEMeasurable.ae_eq_of_forall_setLIntegral_eq: "a variant of ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite that replaces the σ-finite measure by finite lower integrals"
  MeasureTheory.lpMeasSubgroup: "the additive subgroup under the submodule lpMeas, a step of the construction of condExpL2"
  MeasureTheory.Lp.induction_stronglyMeasurable: "the induction principle Lp.induction for the classes that are measurable for a sub-σ-algebra"
  MeasureTheory.MemLp.induction_stronglyMeasurable: "the form of Lp.induction_stronglyMeasurable for functions in place of classes"
families: []
requires: [V16, V18.C02, V18.C04, V18.C05, V18.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Functions determined by their integrals over sets

### Overview

A conditional expectation is defined by its integrals over the sets of a σ-algebra. Such a definition makes sense only if these integrals fix the function up to a null set. This section proves that fact and its variants. The main theorem says that two integrable functions with the same integral over each measurable set of finite measure are equal almost everywhere. It holds for functions with values in any Banach space, and it needs no σ-finite hypothesis on the measure.

The proof has two steps. For a real function, the sets where the function is larger than $1/n$ have finite measure, and their integrals give the result at once. For a function with values in a Banach space $E$, continuous linear functionals reduce the problem to the real case.

Section 1 of this chapter uses these results to identify the conditional expectation, and Section 3 proves the uniqueness of the conditional expectation for real functions. The section needs the measures of Chapter 2, the Bochner integral of Chapter 5, the spaces $L^p$ of Chapter 7 and the theorem of Hahn and Banach of Volume 16.

### Definitions

Let $(\alpha, m_0, \mu)$ be a measure space. A function $f : \alpha \to E$ is *finitely strongly measurable* if it is the pointwise limit of simple functions whose supports have finite measure. The support of such a function is then σ-finite: it lies in the union of the countably many supports of the simple functions. Mathlib calls a function that is almost everywhere equal to such a function `MeasureTheory.AEFinStronglyMeasurable`. An integrable function has this property, and so has a function in $L^p$ for $0 < p < \infty$.

The next definition belongs to the construction of the conditional expectation in Section 1. Let $m \le m_0$ be a smaller σ-algebra.

**Definition (Classes with a measurable representative).** For $0 < p \le \infty$, the set of classes in $L^p(\mu; F)$ that have an $m$-strongly measurable representative is an additive subgroup of $L^p(\mu; F)$. It is the subgroup `MeasureTheory.lpMeasSubgroup F m p μ`.

When $F$ is a normed space over a field $\mathbb{K}$, the same set is a submodule, `MeasureTheory.lpMeas F 𝕜 m p μ`. The subgroup is the form with no field of scalars. Its use is the identification with $L^p(\mu|_m; F)$, where $\mu|_m$ is the trim of $\mu$ to $m$: the map `MeasureTheory.lpMeasSubgroupToLpTrimIso` is an isometric bijection onto `Lp F p (μ.trim hm)`. Thus the subgroup is complete, and the orthogonal projection of Section 1 exists.

::: mathlib
`MeasureTheory.lpMeasSubgroup` · `Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable`

The carrier is the set of `f : Lp F p μ` with `AEStronglyMeasurable[m] f μ`, and `MeasureTheory.mem_lpMeasSubgroup_iff_aestronglyMeasurable` states the membership condition. The first argument is the σ-algebra `m`, and the definition does not need `m ≤ m0`.

<?decl MeasureTheory.lpMeasSubgroup?>
:::

### Theorems and proofs

#### The real case

**Lemma (Real functions).** Let $u : \alpha \to \mathbb{R}$ be integrable with $\int_s u \, d\mu = 0$ for each measurable set $s$ with $\mu(s) < \infty$. Then $u = 0$ $\mu$-almost everywhere.

*Proof.* Change $u$ on a null set so that it becomes measurable. The integrals over sets do not change. For $n \ge 1$ let $s_n = \{x : u(x) > 1/n\}$. The set $s_n$ is measurable, and the inequality of Markov gives $\mu(s_n) \le n \int |u| \, d\mu < \infty$. Hence the hypothesis applies to $s_n$, and
$$0 = \int_{s_n} u \, d\mu \ge \frac{\mu(s_n)}{n}.$$
So $\mu(s_n) = 0$. The set $\{u > 0\}$ is the union of the sets $s_n$, so it is a null set. The same argument for $-u$ shows that $\{u < 0\}$ is a null set. $\square$

The proof uses integrability in one place only: to give the sets $s_n$ finite measure. This is why the theorem needs no σ-finite hypothesis.

#### Countably many functionals

**Lemma (Norming functionals).** Let $E$ be a normed space over $\mathbb{R}$ or $\mathbb{C}$ and let $Y \subseteq E$ be separable. There are continuous linear functionals $c_1, c_2, \dots$ on $E$ with $\|c_k\| \le 1$ and
$$\|y\| = \sup_k |c_k(y)| \quad \text{for each } y \in Y.$$

*Proof.* Let $y_1, y_2, \dots$ be dense in $Y$. The theorem of Hahn and Banach gives $c_k$ with $\|c_k\| \le 1$ and $c_k(y_k) = \|y_k\|$. For each $k$, $|c_k(y)| \le \|y\|$. Let $y \in Y$ and $\varepsilon > 0$, and choose $k$ with $\|y - y_k\| < \varepsilon$. Then
$$|c_k(y)| \ge c_k(y_k) - |c_k(y - y_k)| \ge \|y_k\| - \varepsilon \ge \|y\| - 2\varepsilon.$$
Since $\varepsilon$ is arbitrary, the supremum is $\|y\|$. $\square$

**Proposition (Zero through functionals).** Let $E$ be a separable normed space over $\mathbb{R}$ or $\mathbb{C}$, and let $f : \alpha \to E$. Suppose that $c \circ f = 0$ $\mu$-almost everywhere for each continuous linear functional $c$ on $E$. Then $f = 0$ $\mu$-almost everywhere.

*Proof.* Take the functionals $c_k$ of the lemma for $Y = E$. Each set $N_k = \{x : c_k(f(x)) \ne 0\}$ is a null set, so their union $N$ is a null set. For $x \notin N$, $\|f(x)\| = \sup_k |c_k(f(x))| = 0$. $\square$

**Proposition (Zero through inner products).** Let $E$ be a separable inner product space, and let $f : \alpha \to E$ with $\langle c, f(x) \rangle = 0$ for $\mu$-almost every $x$, for each $c \in E$. Then $f = 0$ $\mu$-almost everywhere.

*Proof.* Let $c_1, c_2, \dots$ be dense in $E$. Outside a null set $N$, $\langle c_k, f(x) \rangle = 0$ for each $k$. For $x \notin N$, the map $c \mapsto \langle c, f(x) \rangle$ is continuous and zero on a dense set, so it is zero. With $c = f(x)$ this gives $\|f(x)\|^2 = 0$. $\square$

#### The main theorem

**Theorem (Integrals over sets determine a function).** Let $E$ be a Banach space, and let $f, g : \alpha \to E$ be integrable. Suppose that
$$\int_s f \, d\mu = \int_s g \, d\mu$$
for each measurable set $s$ with $\mu(s) < \infty$. Then $f = g$ $\mu$-almost everywhere.

*Proof.* A complex Banach space is also a real Banach space with the same Bochner integral, so let $E$ be real. Let $h = f - g$. It is integrable, and $\int_s h \, d\mu = 0$ for each measurable $s$ of finite measure, by linearity of the integral.

The function $h$ is almost everywhere strongly measurable. So there is a strongly measurable $h'$ and a null set $N_0$ with $h = h'$ outside $N_0$. The function $h'$ is a pointwise limit of simple functions, so its range $Y$ lies in the closure of a countable set. Thus $Y$ is separable.

Let $c$ be a continuous linear functional on $E$. The function $c \circ h$ is real and integrable, since $|c(h(x))| \le \|c\| \, \|h(x)\|$. A continuous linear map commutes with the Bochner integral (Chapter 5). This uses the completeness of $E$. So for each measurable $s$ of finite measure,
$$\int_s c \circ h \, d\mu = c\left(\int_s h \, d\mu\right) = 0.$$
The lemma on real functions gives $c \circ h = 0$ almost everywhere.

Take the functionals $c_k$ of the lemma on norming functionals for $Y$. Let $N_k$ be the null set where $c_k \circ h \ne 0$, and let $N = N_0 \cup N_1 \cup N_2 \cup \dots$. It is a null set. For $x \notin N$, the value $h(x) = h'(x)$ is in $Y$, so
$$\|h(x)\| = \sup_k |c_k(h(x))| = 0.$$
Hence $f = g$ outside $N$. $\square$

Both hypotheses on $f$ and $g$ are necessary. Without integrability the theorem fails, as Example (A measure with no sets of finite measure) shows. The completeness of $E$ is a hypothesis of Mathlib, because the Bochner integral of Mathlib is $0$ for a space that is not complete.

::: mathlib
`MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq` · `Mathlib.MeasureTheory.Function.AEEqOfIntegral`

The functions `f g : α → E` are explicit arguments, and `E` is a normed space over `ℝ` with `CompleteSpace E`. The hypotheses are `Integrable f μ`, `Integrable g μ` and, for each `s` with `MeasurableSet s` and `μ s < ∞`, the equality of the set integrals. The conclusion is `f =ᵐ[μ] g`. The case $g = 0$ is `MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero`. The step through functionals is `MeasureTheory.ae_eq_zero_of_forall_dual`, which needs `SecondCountableTopology E`, and `MeasureTheory.ae_eq_zero_of_forall_dual_of_isSeparable` is the form for a function with values in a separable set.

<?decl MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq?>
:::

#### Variants for functions that are not integrable

The σ-finite form of the theorem is in Section 1 of this chapter: on a σ-finite measure space, it is enough that $f$ and $g$ are integrable on each set of finite measure. The next form replaces the σ-finite measure by a σ-finite support.

**Proposition (Finitely strongly measurable functions).** Let $E$ be a Banach space, and let $f, g : \alpha \to E$ be almost everywhere finitely strongly measurable. Suppose that $f$ and $g$ are integrable on each measurable set of finite measure, with equal integrals there. Then $f = g$ $\mu$-almost everywhere.

*Proof.* Let $h = f - g$. Up to a null set, $h$ is zero outside a union $t = t_1 \cup t_2 \cup \dots$ of measurable sets of finite measure. Fix $n$. The function $h \mathbf{1}_{t_n}$ is integrable, and for each measurable $s$ the set $s \cap t_n$ has finite measure, so $\int_s h \mathbf{1}_{t_n} \, d\mu = \int_{s \cap t_n} h \, d\mu = 0$. The main theorem gives $h = 0$ almost everywhere on $t_n$. A countable union of null sets is a null set, so $h = 0$ almost everywhere. $\square$

**Proposition (Classes in $L^p$).** Let $E$ be a Banach space, $0 < p < \infty$, and let $f, g$ be in $L^p(\mu; E)$. Suppose that $f$ and $g$ are integrable on each measurable set of finite measure, with equal integrals there. Then $f = g$ $\mu$-almost everywhere. In particular, if all these integrals of $f$ are $0$, then $f = 0$ almost everywhere.

*Proof.* The inequality of Markov gives $\mu(\{\|f\| > 1/n\}) \le n^p \|f\|_p^p < \infty$. So a function of $L^p$ is finitely strongly measurable, and the previous proposition applies. $\square$

For $p \ge 1$ the integrability on sets of finite measure is automatic, by the inequality of Hölder: $\int_s \|f\| \, d\mu \le \mu(s)^{1 - 1/p} \|f\|_p$. For $p < 1$ it is a true hypothesis.

**Proposition (Sub-σ-algebras).** Let $m \le m_0$, let $E$ be a Hilbert space, $0 < p < \infty$, and let $f, g$ be in $L^p(\mu; E)$ with $m$-strongly measurable representatives. Suppose that $f$ and $g$ are integrable on each set $s \in m$ with $\mu(s) < \infty$, with equal integrals there. Then $f = g$ $\mu$-almost everywhere.

*Proof idea.* The class $f - g$ is in `lpMeasSubgroup`, so the isometry with $L^p(\mu|_m; E)$ gives an $m$-measurable function in $L^p$ for the trim $\mu|_m$. For an $m$-measurable function the integrals over $s \in m$ for $\mu$ and for $\mu|_m$ are the same (Lemma (Integrals against the trim) of Section 3). The proposition on classes in $L^p$ for the measure space $(\alpha, m, \mu|_m)$ gives the result. $\square$

The test sets are now only the sets of $m$, and no σ-finite hypothesis on the trim is necessary.

#### Functions with values in $[0, \infty]$

**Proposition (Lower integrals on a σ-finite space).** Let $\mu$ be σ-finite and let $f, g : \alpha \to [0, \infty]$ be measurable with $\int_s f \, d\mu = \int_s g \, d\mu$ for each measurable $s$ of finite measure. Then $f = g$ $\mu$-almost everywhere.

*Proof.* By symmetry it is enough to show that $\{g < f\}$ is a null set. Let $\alpha = t_1 \cup t_2 \cup \dots$ with $\mu(t_j) < \infty$. If $g(x) < f(x)$, then $g(x)$ is finite and there are $n, k$ with $g(x) \le n$ and $f(x) \ge g(x) + 1/k$. Let $A = t_j \cap \{g \le n\} \cap \{f \ge g + 1/k\}$. Then $\mu(A) < \infty$ and $\int_A g \, d\mu \le n \mu(A) < \infty$, so
$$\int_A g \, d\mu = \int_A f \, d\mu \ge \int_A g \, d\mu + \frac{\mu(A)}{k}.$$
Hence $\mu(A) = 0$. The set $\{g < f\}$ is the union of countably many such sets. $\square$

**Proposition (Lower integrals that are finite).** Let $f, g : \alpha \to [0, \infty]$ be almost everywhere measurable with $\int f \, d\mu < \infty$ and $\int g \, d\mu < \infty$. Suppose that $\int_s f \, d\mu = \int_s g \, d\mu$ for each measurable $s$ of finite measure. Then $f = g$ $\mu$-almost everywhere.

*Proof.* Change $f$ and $g$ on a null set so that they become measurable. Let $t$ be the union of the sets $\{f > 1/n\}$ and $\{g > 1/n\}$ for $n \ge 1$. Each of these sets has finite measure by the inequality of Markov, so the restriction $\mu_t$ of $\mu$ to $t$ is σ-finite. A measurable $s$ with $\mu_t(s) < \infty$ gives a set $s \cap t$ of finite measure, so $f$ and $g$ have equal lower integrals over $s$ for $\mu_t$. The previous proposition gives $f = g$ almost everywhere on $t$. Outside $t$ both functions are $0$. $\square$

#### Induction on classes with a measurable representative

Proofs about the conditional expectation often show a property first for indicators of sets of $m$ and then extend it. The next principle organizes this argument.

**Proposition (Induction for a sub-σ-algebra).** Let $m \le m_0$, $p < \infty$, and let $P$ be a property of the classes in $L^p(\mu; F)$. Suppose that:

1. $P$ holds for the class of $c \mathbf{1}_s$, for each $c \in F$ and each $s \in m$ with $\mu(s) < \infty$;
2. if $f$ and $g$ are $m$-strongly measurable functions in $L^p$ with disjoint supports and $P$ holds for their classes, then $P$ holds for the class of $f + g$;
3. the set of classes with an $m$-strongly measurable representative that satisfy $P$ is closed in that set.

Then $P$ holds for each class in $L^p(\mu; F)$ with an $m$-strongly measurable representative. The same holds for a property of functions in place of classes, if the property is also stable under equality almost everywhere.

*Proof idea.* The isometry of `lpMeasSubgroup` with $L^p(\mu|_m; F)$ carries the problem to the trim. For $p < \infty$ the simple functions with supports of finite measure are dense in $L^p(\mu|_m; F)$ (Chapter 7). A simple function is a sum of indicators with disjoint supports, so properties 1 and 2 give $P$ on a dense set, and property 3 gives $P$ everywhere. This is the principle `MeasureTheory.Lp.induction` for the trim. $\square$

### Examples

**Example (A measure with no sets of finite measure).** Let $\alpha = \{a\}$ be one point with $\mu(\{a\}) = \infty$. The only measurable set of finite measure is $\emptyset$. So the functions $f = 1$ and $g = 0$ have the same integral over each measurable set of finite measure, but $f \ne g$ on a set of positive measure. So the main theorem needs the integrability, and the σ-finite form of Section 1 needs the σ-finite measure. The lower integral of $f$ is $\infty$, so this example also shows that the finite lower integrals are necessary in Proposition (Lower integrals that are finite).

**Example (Integrals over intervals).** Let $u : \mathbb{R} \to \mathbb{R}$ be integrable for the Lebesgue measure with $\int_a^b u \, dx = 0$ for each $a < b$. The finite measures $\nu^{\pm}(s) = \int_s u^{\pm} \, dx$ agree on the intervals. The intervals form a π-system that generates the Borel σ-algebra, so $\nu^+ = \nu^-$ on all Borel sets (Chapter 2). Hence $\int_s u \, dx = 0$ for each Borel set $s$, and the main theorem gives $u = 0$ almost everywhere.

**Example (Functions with values in the plane).** Let $f : \alpha \to \mathbb{R}^2$ have components $f_1, f_2$. The coordinate maps are continuous linear functionals. If $f_1 = 0$ and $f_2 = 0$ almost everywhere, then Proposition (Zero through functionals) gives $f = 0$ almost everywhere.

**Example (Square integrable functions).** Let $f \in L^2(\mathbb{R})$ with $\int_s f \, dx = 0$ for each Borel set $s$ of finite measure. The function $f$ need not be integrable on $\mathbb{R}$, as $f(x) = (1 + |x|)^{-1}$ shows. But the inequality of Cauchy and Schwarz gives $\int_s |f| \, dx \le \lambda(s)^{1/2} \|f\|_2$, so $f$ is integrable on each set of finite measure. Proposition (Classes in $L^p$) with $p = 2$ gives $f = 0$ almost everywhere.

### The library around it

- `MeasureTheory.ae_eq_zero_of_forall_dual`: a function with values in a second countable normed space over $\mathbb{K}$ is zero almost everywhere if each continuous linear functional of it is zero almost everywhere.
- `MeasureTheory.ae_eq_zero_of_forall_inner`: a function with values in a second countable inner product space is zero almost everywhere if its inner product with each vector is zero almost everywhere.
- `MeasureTheory.AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq`: two almost everywhere finitely strongly measurable functions that are integrable on sets of finite measure, with equal integrals there, are equal almost everywhere.
- `MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq`: two classes of `Lp E p μ` with $p \ne 0$ and $p \ne \infty$ and with equal integrals over the sets of finite measure are equal almost everywhere.
- `MeasureTheory.Lp.ae_eq_zero_of_forall_setIntegral_eq_zero`: a class of `Lp E p μ` with $p \ne 0$ and $p \ne \infty$ and with zero integrals over the sets of finite measure is zero almost everywhere.
- `MeasureTheory.Lp.ae_eq_of_forall_setIntegral_eq'`: the form for a sub-σ-algebra: the test sets satisfy `MeasurableSet[m] s`, the classes are `AEStronglyMeasurable[m]`, and the values are in a complete inner product space.
- `MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite`: on a σ-finite space, two measurable functions with values in $[0, \infty]$ with equal lower integrals over the sets of finite measure are equal almost everywhere.
- `MeasureTheory.AEMeasurable.ae_eq_of_forall_setLIntegral_eq`: the same for almost everywhere measurable functions with finite lower integrals, on any measure space.
- `MeasureTheory.Lp.induction_stronglyMeasurable`: the induction principle for the classes of `Lp F p μ` with `p ≠ ∞` that are `AEStronglyMeasurable[m]`, from indicators, sums with disjoint supports and a closed condition in `lpMeas F ℝ m p μ`.
- `MeasureTheory.MemLp.induction_stronglyMeasurable`: the same principle for functions `f` with `MemLp f p μ`, with a further hypothesis that the property is stable under equality almost everywhere.

### Exercises

1. (A) Let $u$ be integrable and real with $\int_s u \, d\mu \ge 0$ for each measurable $s$ of finite measure. Show that $u \ge 0$ almost everywhere.
2. (A) Show that two integrable functions $f, g : [0, 1] \to \mathbb{R}$ with $\int_0^t f \, dx = \int_0^t g \, dx$ for each $t \in [0, 1]$ are equal almost everywhere.
3. (B) Let $\mu$ be the counting measure on an uncountable set. Show that $\mu$ is not σ-finite. Show that an integrable function for $\mu$ is zero outside a countable set, and prove the main theorem for $\mu$ directly.
4. (B) Let $E$ be a separable Hilbert space with an orthonormal basis $(e_k)$, and let $f : \alpha \to E$ with $\langle e_k, f \rangle = 0$ almost everywhere for each $k$. Show that $f = 0$ almost everywhere.
5. (C) Use the induction principle for a sub-σ-algebra to show that the class of each $m$-strongly measurable function in $L^2$ is a limit in $L^2$ of classes of $m$-measurable simple functions.

### Notes and history

The main theorem is the uniqueness part of the theorem of Radon and Nikodym in its usual proofs, and the reason why a conditional expectation is well defined. For functions with values in a Banach space, the reduction to scalar functions through countably many functionals is the standard method of the theory of the Bochner integral. Mathlib proves the theorem with no σ-finite hypothesis, through the finite measure of the sets where an integrable function is large.

### Reference

<?reference?>
