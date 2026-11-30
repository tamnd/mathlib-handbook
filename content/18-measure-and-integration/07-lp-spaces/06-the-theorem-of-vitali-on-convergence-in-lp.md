---
title: The theorem of Vitali on convergence in Lp
kind: theory
modules:
  - Mathlib.MeasureTheory.Function.UniformIntegrable
  - Mathlib.MeasureTheory.Function.UnifTight
explains:
  E3: [MeasureTheory.UniformIntegrable, MeasureTheory.tendstoInMeasure_iff_tendsto_Lp]
  E2: [MeasureTheory.unifIntegrable_finite, MeasureTheory.unifTight_finite, MeasureTheory.tendsto_Lp_of_tendsto_ae, MeasureTheory.Lp.finStronglyMeasurable, MeasureTheory.MemLp.aefinStronglyMeasurable]
  E1: auto
lower:
  MeasureTheory.unifIntegrable_finite: "the finite form of Lemma 1, a step of the proof of MeasureTheory.tendstoInMeasure_iff_tendsto_Lp"
  MeasureTheory.unifTight_finite: "the tightness half of the finite form of Lemma 1, a step of the proof of MeasureTheory.tendstoInMeasure_iff_tendsto_Lp"
  MeasureTheory.tendsto_Lp_of_tendsto_ae: "a variant of MeasureTheory.tendstoInMeasure_iff_tendsto_Lp with convergence almost everywhere in place of convergence in measure"
  MeasureTheory.Lp.finStronglyMeasurable: "the tightness step of Lemma 1 for an element of MeasureTheory.Lp: its support is a countable union of sets of finite measure"
  MeasureTheory.MemLp.aefinStronglyMeasurable: "the form of MeasureTheory.Lp.finStronglyMeasurable for a function with MeasureTheory.MemLp, up to a null set"
families: []
requires: [V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The theorem of Vitali on convergence in Lp

### Overview

Section 5 describes the predicates of uniform integrability and uniform tightness and the forms of the theorem of Vitali in Mathlib. This section proves the theorem in its general form: for $1 \le p < \infty$ and functions in $\mathcal{L}^p$, a sequence converges in $L^p$ if and only if it converges in measure and is uniformly integrable and uniformly tight. The proof uses only the inequalities of Minkowski and Markov and the dominated convergence theorem. It also defines the predicate of probability theory, uniform integrability with a bound on the norms.

Throughout, $(X, \mu)$ is a measure space, $E$ a normed space, $1 \le p < \infty$, and $\|f\|_p$ the seminorm of Section 1. All sets are measurable.

### Definitions

**Definition (uniform integrability and tightness).** A family $(f_i)_{i \in I}$ of functions $X \to E$ is *uniformly integrable* in the sense of measure theory if for each $\varepsilon > 0$ there is $\delta > 0$ such that $\|\mathbf{1}_s f_i\|_p \le \varepsilon$ for all $i$ and all $s$ with $\mu(s) \le \delta$. It is *uniformly tight* if for each $\varepsilon > 0$ there is a set $s$ with $\mu(s) < \infty$ and $\|\mathbf{1}_{X \setminus s} f_i\|_p \le \varepsilon$ for all $i$.

**Definition (uniform integrability in probability).** A family $(f_i)$ is *uniformly integrable* in the sense of probability theory if it is uniformly integrable in the sense above and $\sup_i \|f_i\|_p < \infty$.

The motivation is the failure of the convergence theorems without domination. A sequence can converge to $0$ at every point and keep $\int |f_n| = 1$ in two ways: it can put its mass on smaller and smaller sets, as $n \mathbf{1}_{[0, 1/n]}$ does, or it can spread its mass to infinity, as $\frac1n \mathbf{1}_{[0, n]}$ does. Uniform integrability forbids the first, and uniform tightness the second. The bound on the norms of the second definition is what probability theory needs for limits: with it, the limit of a convergent sequence is in $\mathcal{L}^p$.

First properties.

- A subfamily of a uniformly integrable family is uniformly integrable, with the same $\delta$. The same holds for tightness, with the same set.
- If $|f_i| \le |h_i|$ almost everywhere and $(h_i)$ is uniformly integrable, so is $(f_i)$, since $\|\mathbf{1}_s f_i\|_p \le \|\mathbf{1}_s h_i\|_p$.
- On a space with an atom, the measure theoretic notion does not bound the norms. On a one point space with $\mu(\{x\}) = 1$, the constants $f_n = n$ are uniformly integrable with $\delta = \frac12$, since the only set of measure at most $\frac12$ is empty. But $\sup_n \|f_n\|_p = \infty$, so the family is not uniformly integrable in the sense of probability.

::: mathlib
`MeasureTheory.UniformIntegrable` · `Mathlib.MeasureTheory.Function.UniformIntegrable`

`UniformIntegrable f p μ` is a structure with the two fields `unifIntegrable : UnifIntegrable f p μ` and `iSup_eLpNorm_lt : ⨆ i, eLpNorm (f i) p μ < ∞`. The predicate `MeasureTheory.UnifIntegrable f p μ` is defined as a limit: the supremum of `eLpNorm (f i) p (μ.restrict s)` over `i` and over the sets with `μ s ≤ ε` tends to `0` as `ε → 0`. The form `MeasureTheory.unifIntegrable_iff` gives the definition with $\varepsilon$ and $\delta$ above. The tightness predicate is `MeasureTheory.UnifTight`.

<?decl MeasureTheory.UniformIntegrable?>
:::

### Theorems and proofs

**Lemma 1 (One function).** Let $f \in \mathcal{L}^p(\mu)$. Then the family $\{f\}$ is uniformly integrable and uniformly tight.

*Proof.* Put $h = \|f\|^p$, a function with $\int h \, d\mu < \infty$, so $h < \infty$ almost everywhere by the inequality of Markov (Chapter 4, Section 2). Let $\varepsilon > 0$.

Integrability. For $M > 0$, the functions $h \mathbf{1}_{\{h > M\}}$ are dominated by $h$ and tend to $0$ almost everywhere as $M \to \infty$ through the integers. The dominated convergence theorem for nonnegative functions of Chapter 4 gives $M$ with $\int_{\{h > M\}} h \, d\mu \le \varepsilon^p / 2$. Let $\delta = \varepsilon^p / (2M)$. If $\mu(s) \le \delta$, then
$$\int_s h \, d\mu \le \int_{s \cap \{h \le M\}} h \, d\mu + \int_{\{h > M\}} h \, d\mu \le M \mu(s) + \frac{\varepsilon^p}{2} \le \varepsilon^p,$$
so $\|\mathbf{1}_s f\|_p \le \varepsilon$.

Tightness. Let $s_k = \{h \ge 1/k\}$. By the inequality of Markov, $\mu(s_k) \le k \int h \, d\mu < \infty$. The functions $h \mathbf{1}_{X \setminus s_k}$ are dominated by $h$ and tend to $0$ at every point, since $h(x) > 0$ puts $x$ in $s_k$ for large $k$. Dominated convergence gives $k$ with $\int_{X \setminus s_k} h \, d\mu \le \varepsilon^p$. $\square$

**Lemma 2 (Finite unions and differences).** Let $(f_i)$ be uniformly integrable and uniformly tight, and let $g_1, \dots, g_m \in \mathcal{L}^p$. Then the family that consists of the $f_i$ and the $g_j$, and the family $(f_i - g_1)_i$, are uniformly integrable and uniformly tight.

*Proof.* Let $\varepsilon > 0$. Lemma 1 gives $\delta_j$ and $s_j$ for each $g_j$, and the hypothesis gives $\delta_0$ and $s_0$ for the family $(f_i)$. The number $\delta = \min_j \delta_j$ and the set $s = s_0 \cup \dots \cup s_m$, which has finite measure, work for the union of the families, since $\|\mathbf{1}_{X \setminus s} f\|_p \le \|\mathbf{1}_{X \setminus s_j} f\|_p$ when $s_j \subseteq s$. For the differences, Minkowski's inequality of Section 1 gives
$$\|\mathbf{1}_A (f_i - g_1)\|_p \le \|\mathbf{1}_A f_i\|_p + \|\mathbf{1}_A g_1\|_p$$
for each set $A$. Take $A$ with $\mu(A) \le \delta$ for integrability and $A = X \setminus s$ for tightness, with $\varepsilon/2$ in place of $\varepsilon$. $\square$

**Theorem 3 (Vitali).** Let $1 \le p < \infty$, and let $f_n, g \in \mathcal{L}^p(\mu)$. Then $\|f_n - g\|_p \to 0$ if and only if three conditions hold: $f_n \to g$ in measure, $(f_n)$ is uniformly integrable, and $(f_n)$ is uniformly tight.

*Proof.* Change all the functions on a null set so that they are measurable; this changes no seminorm and no measure of a set $\{\|f_n - g\| \ge \eta\}$.

Suppose first that $\|f_n - g\|_p \to 0$. For $\eta > 0$, the inequality of Markov applied to $\|f_n - g\|^p$ gives
$$\mu(\{\|f_n - g\| \ge \eta\}) \le \eta^{-p} \|f_n - g\|_p^p \to 0,$$
so $f_n \to g$ in measure. Let $\varepsilon > 0$, and choose $N$ with $\|f_n - g\|_p \le \varepsilon / 2$ for $n \ge N$. By Lemma 1 and Lemma 2, the finite family $f_0, \dots, f_{N-1}, g$ has a number $\delta$ and a set $s$ of finite measure that work for $\varepsilon / 2$. For $n < N$ they work for $\varepsilon$. For $n \ge N$ and a set $A$, Minkowski gives $\|\mathbf{1}_A f_n\|_p \le \|\mathbf{1}_A g\|_p + \|f_n - g\|_p \le \|\mathbf{1}_A g\|_p + \varepsilon/2$, and this is at most $\varepsilon$ for $\mu(A) \le \delta$ and for $A = X \setminus s$.

Conversely, suppose the three conditions. Put $h_n = f_n - g$. By Lemma 2, $(h_n)$ is uniformly integrable and uniformly tight, and $h_n \to 0$ in measure. Let $\varepsilon > 0$. Choose $s$ with $\mu(s) < \infty$ and $\|\mathbf{1}_{X \setminus s} h_n\|_p \le \varepsilon$ for all $n$, and $\delta > 0$ with $\|\mathbf{1}_A h_n\|_p \le \varepsilon$ for all $n$ and all $A$ with $\mu(A) \le \delta$. Let $\eta = \varepsilon (1 + \mu(s))^{-1/p}$ and $A_n = s \cap \{\|h_n\| \ge \eta\}$. Convergence in measure gives $N$ with $\mu(A_n) \le \delta$ for $n \ge N$. On $s \setminus A_n$, $\|h_n\| < \eta$, so $\|\mathbf{1}_{s \setminus A_n} h_n\|_p \le \eta \, \mu(s)^{1/p} \le \varepsilon$. The three sets $X \setminus s$, $A_n$ and $s \setminus A_n$ are disjoint with union $X$, and Minkowski gives, for $n \ge N$,
$$\|h_n\|_p \le \|\mathbf{1}_{X \setminus s} h_n\|_p + \|\mathbf{1}_{A_n} h_n\|_p + \|\mathbf{1}_{s \setminus A_n} h_n\|_p \le 3 \varepsilon. \qquad \square$$

::: mathlib
`MeasureTheory.tendstoInMeasure_iff_tendsto_Lp` · `Mathlib.MeasureTheory.Function.UnifTight`

For `1 ≤ p`, `p ≠ ⊤`, `∀ n, MemLp (f n) p μ` and `MemLp g p μ`: `TendstoInMeasure μ f atTop g ∧ UnifIntegrable f p μ ∧ UnifTight f p μ ↔ Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0)`. The two directions are `MeasureTheory.tendsto_Lp_of_tendstoInMeasure` and the pair `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.unifIntegrable_of_tendsto_Lp`. On a finite measure space, where every family is uniformly tight with $s = X$, the form is `MeasureTheory.tendstoInMeasure_iff_tendsto_Lp_finite`.

<?decl MeasureTheory.tendstoInMeasure_iff_tendsto_Lp?>
:::

**Corollary 4 (Finite measure spaces).** Let $\mu(X) < \infty$ and $f_n, g \in \mathcal{L}^p(\mu)$. Then $\|f_n - g\|_p \to 0$ if and only if $f_n \to g$ in measure and $(f_n)$ is uniformly integrable.

*Proof.* Each family is uniformly tight with $s = X$, since $\mathbf{1}_\emptyset f_i = 0$. Apply Theorem 3. $\square$

**Corollary 5 (Bounded in a higher exponent).** Let $\mu(X) < \infty$, $q > p$, and $\sup_n \|f_n\|_q = K < \infty$. Then $(f_n)$ is uniformly integrable in the sense of probability for the exponent $p$.

*Proof.* Proposition 4 of Section 1 gives $\|f_n\|_p \le K \mu(X)^{1/p - 1/q}$, a common bound. For a set $s$, the same proposition for the measure $\mu|_s$ gives $\|\mathbf{1}_s f_n\|_p \le \|f_n\|_q \, \mu(s)^{1/p - 1/q} \le K \mu(s)^{1/p - 1/q}$, which tends to $0$ with $\mu(s)$ uniformly in $n$, because $1/p - 1/q > 0$. $\square$

Three supporting results follow from Lemma 1 and from the proof of Theorem 3. The first one is the finite form of Lemma 1.

**Proposition (Finite families).** Let $f_1, \dots, f_m \in \mathcal{L}^p(\mu)$. Then the finite family $(f_1, \dots, f_m)$ is uniformly integrable and uniformly tight.

*Proof.* Let $\varepsilon > 0$. Lemma 1 gives a number $\delta_j > 0$ and a set $s_j$ of finite measure for each $f_j$. The number $\delta = \min_j \delta_j$ and the set $s = s_1 \cup \dots \cup s_m$ work for all the $f_j$ together, because $\mathbf{1}_{X \setminus s} \le \mathbf{1}_{X \setminus s_j}$. $\square$

The second one replaces convergence in measure by convergence almost everywhere. Then the functions $f_n$ need not be in $\mathcal{L}^p$ in advance.

**Proposition (Vitali for convergence almost everywhere).** Let $f_n$ be almost everywhere strongly measurable, let $g \in \mathcal{L}^p(\mu)$, let $(f_n)$ be uniformly integrable and uniformly tight, and let $f_n \to g$ almost everywhere. Then $\|f_n - g\|_p \to 0$.

*Proof.* Put $h_n = f_n - g$. The proof of Lemma 2 for differences uses only Minkowski's inequality, so $(h_n)$ is uniformly integrable and uniformly tight. Let $s$ be a set of finite measure. On $s$, the convergence $h_n \to 0$ almost everywhere gives convergence in measure, by the proposition on convergence in measure of Section 3 of Chapter 5. The second half of the proof of Theorem 3 uses convergence in measure only on such a set $s$. So it gives $\|h_n\|_p \to 0$. $\square$

The third one is the tightness step of Lemma 1 in another form: a function of $\mathcal{L}^p$ lives on a countable union of sets of finite measure.

**Proposition (Support of a function of $\mathcal{L}^p$).** Let $0 < p < \infty$ and let $f \in \mathcal{L}^p(\mu)$ be strongly measurable. Then there are simple functions $\varphi_k \to f$ at each point with $\mu(\{\varphi_k \ne 0\}) < \infty$ for each $k$. For an $f$ that is only almost everywhere strongly measurable, the same holds almost everywhere.

*Proof.* Take simple functions $\psi_k \to f$ at each point. Put $\varphi_k = \psi_k$ where $\|\psi_k\| \le 2 \|f\|$ and $\varphi_k = 0$ elsewhere, as in Chapter 5, Section 2. Then $\varphi_k \to f$, and $\|\varphi_k\| \le 2 \|f\|$, so $\varphi_k \in \mathcal{L}^p$. A simple function has finitely many values. Let $c > 0$ be the least norm of a nonzero value of $\varphi_k$. The inequality of Markov gives $\mu(\{\varphi_k \ne 0\}) \le c^{-p} \|\varphi_k\|_p^p < \infty$. $\square$

This property is the hypothesis of the uniqueness theorems of Chapter 10: a function with this property is determined almost everywhere by its integrals over the sets of finite measure.

### Examples

**Example (a dominated family).** Let $|f_i| \le h$ almost everywhere for all $i$, with $h \in \mathcal{L}^p$. By Lemma 1 for $h$ and the first properties, $(f_i)$ is uniformly integrable and uniformly tight, and $\|f_i\|_p \le \|h\|_p$. So Theorem 3 contains the dominated convergence theorem in $L^p$: if $f_n \to g$ almost everywhere on a set of finite measure that carries all the functions, then $f_n \to g$ in measure by Section 3 of Chapter 5, and Theorem 3 gives $\|f_n - g\|_p \to 0$.

**Example (mass on small sets).** On $[0, 1]$ with Lebesgue measure and $p = 1$, let $f_n = n \mathbf{1}_{[0, 1/n]}$. Then $\|f_n\|_1 = 1$, and $f_n \to 0$ in measure, since $\lambda(\{f_n \ne 0\}) = 1/n$. The family is not uniformly integrable: for each $\delta > 0$ and $n \ge 1/\delta$, the set $s = [0, 1/n]$ has $\lambda(s) \le \delta$ and $\|\mathbf{1}_s f_n\|_1 = 1$. Theorem 3 agrees: $\|f_n - 0\|_1 = 1 \not\to 0$.

**Counterexample (mass at infinity).** On $\mathbb{R}$ with $p = 1$, let $f_n = \frac1n \mathbf{1}_{[0, n]}$. Then $\sup |f_n| = 1/n$, so $f_n \to 0$ uniformly and in measure. The family is uniformly integrable, since $\|\mathbf{1}_s f_n\|_1 \le \lambda(s)$. But $\|f_n\|_1 = 1$. Theorem 3 shows that the family is not uniformly tight: indeed, for a set $s$ of finite measure, $\|\mathbf{1}_{\mathbb{R} \setminus s} f_n\|_1 \ge 1 - \lambda(s)/n \to 1$.

### The library around it

The two files of this section are `Mathlib.MeasureTheory.Function.UniformIntegrable` and `Mathlib.MeasureTheory.Function.UnifTight`. Lemma 1 is `MeasureTheory.unifIntegrable_const` and `MeasureTheory.unifTight_const`, and Lemma 2 rests on `MeasureTheory.UnifIntegrable.sub` and `MeasureTheory.unifIntegrable_finite`. The single function estimate of Lemma 1 is `MeasureTheory.MemLp.eLpNorm_indicator_le`. Mathlib proves the finite case of Theorem 3 with the theorem of Egorov and then reduces the general case to it with tightness. The proof above avoids Egorov and uses convergence in measure directly.

The supporting results of this section have these names:

- `MeasureTheory.unifIntegrable_finite`: for $1 \le p$, $p \ne \infty$ and a finite index type, a family of functions with `MemLp (f i) p μ` is `UnifIntegrable f p μ`.
- `MeasureTheory.unifTight_finite`: for $p \ne \infty$ and a finite index type, a family of functions with `MemLp (f i) p μ` is `UnifTight f p μ`.
- `MeasureTheory.tendsto_Lp_of_tendsto_ae`: for $1 \le p$, $p \ne \infty$, a sequence of `AEStronglyMeasurable` functions that is `UnifIntegrable` and `UnifTight` and tends almost everywhere to a `g` with `MemLp g p μ` satisfies `eLpNorm (f n - g) p μ → 0`.
- `MeasureTheory.Lp.finStronglyMeasurable`: for $p \ne 0$ and $p \ne \infty$, a representative of an element of `MeasureTheory.Lp G p μ` is `FinStronglyMeasurable`, the Mathlib name of the property of the last proposition.
- `MeasureTheory.MemLp.aefinStronglyMeasurable`: for $p \ne 0$ and $p \ne \infty$, a function with `MemLp f p μ` is `AEFinStronglyMeasurable`, the same property up to a null set.

The predicate `UniformIntegrable` appears in probability theory. On a finite measure space, `MeasureTheory.uniformIntegrable_iff` gives the criterion by truncation of Section 5, and Corollary 5 is one way to check it.

Common errors of a learner:

- Using `UnifIntegrable` where a lemma asks for `UniformIntegrable`. The first gives no bound on `eLpNorm (f i) p μ`.
- Forgetting the hypothesis `∀ n, MemLp (f n) p μ` of `tendstoInMeasure_iff_tendsto_Lp`. Without it, `eLpNorm (f n - g) p μ` may be `∞` for all $n$ while the other side holds.

### Exercises

1. (A) Show that every finite family of functions in $\mathcal{L}^p$ is uniformly integrable in the sense of probability.
2. (A) Show that $f_n = \mathbf{1}_{[n, n+1]}$ on $\mathbb{R}$ is uniformly integrable for $p = 1$ and does not converge in measure to $0$.
3. (B) Let $\mu$ be a probability measure and $\sup_n \int f_n^2 \, d\mu < \infty$ for real $f_n$. Show that $f_n \to g$ almost everywhere implies $\int |f_n - g| \, d\mu \to 0$.
4. (B) Show that if $(f_i)$ is uniformly integrable for $p$ and $c_i$ are real numbers with $|c_i| \le 1$, then $(c_i f_i)$ is uniformly integrable.
5. (B) On $[0, 1]$, decide whether $f_n = \sqrt{n} \, \mathbf{1}_{[0, 1/n]}$ converges in $L^1$, in $L^2$, or in neither.
6. (C) Let $\mu$ be finite and without atoms. Show that a family that is uniformly integrable in the sense of measure theory for $p = 1$ has $\sup_i \|f_i\|_1 < \infty$. *Hint:* cut $X$ into finitely many sets of measure at most $\delta$.

### Notes and history

The theorem carries the name of Giuseppe Vitali. In probability theory, uniform integrability with the bound on the norms is the condition under which almost sure convergence of random variables gives the convergence of their means.

### Reference

<?reference?>
