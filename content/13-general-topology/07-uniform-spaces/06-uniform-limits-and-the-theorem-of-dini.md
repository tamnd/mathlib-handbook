---
title: Uniform limits and the theorem of Dini
kind: theory
modules:
  - Mathlib.Topology.UniformSpace.UniformConvergence
  - Mathlib.Topology.UniformSpace.UniformApproximation
  - Mathlib.Topology.UniformSpace.Dini
explains:
  E3: [TendstoUniformly, continuous_of_uniform_approx_of_continuous, Monotone.tendstoLocallyUniformly_of_forall_tendsto]
  E2: [TendstoUniformlyOn.continuousOn, TendstoUniformly.tendsto_comp, TendstoUniformlyOn.tendsto_comp]
  E1: auto
lower:
  TendstoUniformlyOn.continuousOn: "the form of TendstoUniformly.continuous on a set, proved by restriction to the subspace"
  TendstoUniformly.tendsto_comp: "a short two entourage argument on the values of a uniformly convergent family at moving points"
  TendstoUniformlyOn.tendsto_comp: "the form of TendstoUniformly.tendsto_comp on a set, with the same proof"
families: []
requires: [V13.C01, V13.C02, V13.C03, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Uniform limits and the theorem of Dini

### Overview

A sequence of functions can converge at each point and still lose the good properties of its terms. The functions $x^n$ on $[0, 1]$ are continuous, and their pointwise limit is $0$ on $[0, 1)$ and $1$ at $1$, a function that is not continuous. Uniform convergence asks for more: one index $N$ must work for all points at the same time. With this condition the limit of continuous functions is continuous.

This section defines uniform convergence for functions with values in a uniform space, proves that a uniform limit of continuous functions is continuous, and proves the theorem of Dini. The theorem of Dini gives uniform convergence for free in one case: a monotone sequence of continuous real functions on a compact space that converges pointwise to a continuous limit converges uniformly. The proofs use the entourages of Section 1. Section 5 describes the rest of the library of uniform convergence.

### Definitions

Let $X$ be a set, $Y$ a uniform space, $(F_i)_{i \in I}$ a family of functions $X \to Y$, $f : X \to Y$ a function and $p$ a filter on $I$. For a sequence, $I = \mathbb{N}$ and $p$ is the filter $\mathrm{atTop}$ of the sets that contain a tail $\{n : n \ge N\}$.

**Definition (Uniform convergence).** The family $(F_i)$ converges uniformly to $f$ along $p$ if for each entourage $V$ of $Y$ the set

$$\{i \in I : (f(x), F_i(x)) \in V \text{ for all } x \in X\}$$

is in $p$. For a sequence and a metric space $Y$, this says: for each $\varepsilon > 0$ there is $N$ such that $d(f(x), F_n(x)) < \varepsilon$ for all $n \ge N$ and all $x \in X$.

The motivation is the order of the quantifiers. Pointwise convergence says: for each $x$ and each $\varepsilon$ there is $N$. Uniform convergence says: for each $\varepsilon$ there is $N$ for all $x$. In a metric space the condition is $\sup_x d(f(x), F_n(x)) \to 0$.

The first properties are direct from the definition. Uniform convergence implies pointwise convergence: for fixed $x$, the sets $V[f(x)]$ form a basis of the neighbourhoods of $f(x)$, and the condition at $x$ alone says that $F_i(x) \to f(x)$. Uniform convergence on $X$ implies uniform convergence on each subset of $X$. If $g : Y \to Z$ is uniformly continuous, then $g \circ F_i$ converges uniformly to $g \circ f$: for an entourage $W$ of $Z$, the set $V = \{(y, y') : (g(y), g(y')) \in W\}$ is an entourage of $Y$, and the condition for $V$ gives the condition for $W$.

::: mathlib
`TendstoUniformly` · `Mathlib.Topology.UniformSpace.UniformConvergence`

`TendstoUniformly F f p` is `∀ u ∈ 𝓤 β, ∀ᶠ n in p, ∀ x, (f x, F n x) ∈ u`. The pair has the limit first. The source `α` is only a type: it needs no topology. For a metric target, `Metric.tendstoUniformly_iff` gives the $\varepsilon$ form. The relative form on a set is `TendstoUniformlyOn`, and `tendstoUniformlyOn_univ` relates the two. Pointwise convergence is `TendstoUniformly.tendsto_at`, and the rule for a uniformly continuous map is `UniformContinuous.comp_tendstoUniformly`.

<?decl TendstoUniformly?>
:::

**Definition (Local uniform convergence).** Let $X$ be a topological space. The family $(F_i)$ converges locally uniformly to $f$ along $p$ if for each entourage $V$ and each point $x \in X$ there is a neighbourhood $T$ of $x$ such that the set $\{i : (f(y), F_i(y)) \in V \text{ for all } y \in T\}$ is in $p$.

Uniform convergence implies local uniform convergence, with $T = X$. On a compact space the two notions agree. The theorems below show that local uniform convergence is enough for continuity, and the theorem of Dini gives local uniform convergence with no compactness.

### Theorems and proofs

The first theorem is the $\varepsilon/3$ argument of analysis, in the language of entourages. The idea: to compare $f(y)$ with $f(x)$, pass through $F(y)$ and $F(x)$ for a continuous $F$ close to $f$. Each of the three steps costs one small entourage. Axiom 3 of a uniform space, applied twice, gives for each entourage $V$ a symmetric entourage $W$ with $W \circ W \circ W \subseteq V$ (Section 1).

**Theorem (Uniform approximation).** Let $X$ be a topological space, $Y$ a uniform space and $f : X \to Y$ a function. Suppose that for each entourage $U$ of $Y$ there is a continuous $F : X \to Y$ with $(f(y), F(y)) \in U$ for all $y \in X$. Then $f$ is continuous.

*Proof.* Fix $x \in X$. The sets $V[f(x)]$, for $V$ an entourage, form a basis of the neighbourhoods of $f(x)$. So it suffices to find, for each entourage $V$, a neighbourhood $T$ of $x$ with $f(T) \subseteq V[f(x)]$.

Choose a symmetric entourage $W$ with $W \circ W \circ W \subseteq V$. By the hypothesis with $U = W$, choose a continuous $F$ with $(f(y), F(y)) \in W$ for all $y$. The set $W[F(x)]$ is a neighbourhood of $F(x)$. By continuity of $F$ at $x$, the set $T = F^{-1}(W[F(x)])$ is a neighbourhood of $x$.

Let $y \in T$. Then:

- $(f(x), F(x)) \in W$, by the choice of $F$;
- $(F(x), F(y)) \in W$, since $y \in T$;
- $(F(y), f(y)) \in W$, since $(f(y), F(y)) \in W$ and $W$ is symmetric.

So $(f(x), f(y)) \in W \circ W \circ W \subseteq V$, that is $f(y) \in V[f(x)]$. $\square$

::: mathlib
`continuous_of_uniform_approx_of_continuous` · `Mathlib.Topology.UniformSpace.UniformApproximation`

The theorem, with the hypothesis `∀ u ∈ 𝓤 β, ∃ F, Continuous F ∧ ∀ y, (f y, F y) ∈ u`. The local form at one point is `continuousAt_of_locally_uniform_approx_of_continuousAt`. The symmetric entourage of the proof comes from `comp_comp_symm_mem_uniformity_sets`.

<?decl continuous_of_uniform_approx_of_continuous?>
:::

**Corollary (Uniform limits are continuous).** Let $(F_i)$ converge uniformly to $f$ along a proper filter $p$, and let each $F_i$ be continuous. Then $f$ is continuous.

*Proof.* Let $U$ be an entourage. The set of $i$ with $(f(y), F_i(y)) \in U$ for all $y$ is in $p$. Since $p$ is proper, this set is nonempty. Any $i$ in it gives a continuous $F = F_i$ as in the theorem. $\square$

The same proof works on a neighbourhood of each point when the convergence is only local uniform. Continuity is a local property, so a local uniform limit of continuous functions is continuous.

::: mathlib
`TendstoUniformly.continuous` · `Mathlib.Topology.UniformSpace.UniformApproximation`

The corollary. It asks only that `F n` is continuous for frequently many `n`, as `∃ᶠ n in p, Continuous (F n)`. The local form is `TendstoLocallyUniformly.continuous`, and the form on a set is `TendstoUniformlyOn.continuousOn`.

<?decl TendstoUniformly.continuous?>
:::

**Corollary (Uniform limits on a set).** Let $s \subseteq X$, let $(F_i)$ converge uniformly to $f$ on $s$ along $p$, and let $F_i$ be continuous on $s$ for frequently many $i$. Then $f$ is continuous on $s$.

*Proof.* Uniform convergence on $s$ is uniform convergence of the restrictions to the subspace $s$, and continuity on $s$ is continuity of the restriction. So the corollary above, applied to the restrictions, gives the claim. $\square$

::: mathlib
`TendstoUniformlyOn.continuousOn` · `Mathlib.Topology.UniformSpace.UniformApproximation`

The form on a set, with the hypothesis `∃ᶠ n in p, ContinuousOn (F n) s`.

<?decl TendstoUniformlyOn.continuousOn?>
:::

**Proposition (Values at moving points).** Let $(F_i)$ converge uniformly to $f$ along $p$, let $f$ be continuous at $x$, and let $g_i \to x$ along $p$. Then $F_i(g_i) \to f(x)$ along $p$.

*Proof.* Let $V$ be an entourage, and $W$ an entourage with $W \circ W \subseteq V$. By uniform convergence, eventually $(f(g_i), F_i(g_i)) \in W$. By continuity of $f$ at $x$, eventually $(f(x), f(g_i)) \in W$. So eventually $(f(x), F_i(g_i)) \in W \circ W \subseteq V$. $\square$

With $g_i = x$ for all $i$, the proposition gives pointwise convergence. With $g_n = x + 1/n$ on $\mathbb{R}$, it gives $F_n(x + 1/n) \to f(x)$ when $F_n \to f$ uniformly and $f$ is continuous.

- `TendstoUniformly.tendsto_comp`: the proposition, with the conclusion `Tendsto (fun n ↦ F n (g n)) p (𝓝 (f x))`.
- `TendstoUniformlyOn.tendsto_comp`: the form on a set $s$, with $f$ continuous within $s$ at $x$ and $g_i \to x$ inside $s$.

The theorem of Dini is a converse in a special case. The idea of the proof: for an increasing sequence below its limit, the error $f - F_n$ decreases in $n$. So once the error is small at one index near a point, it stays small for all later indices, and continuity spreads the smallness to a neighbourhood.

**Theorem (Dini).** Let $X$ be a topological space, and let $F_n : X \to \mathbb{R}$ be continuous functions with $F_0 \le F_1 \le F_2 \le \cdots$ pointwise. Let $f : X \to \mathbb{R}$ be continuous, with $F_n(x) \to f(x)$ for each $x$. Then $F_n \to f$ locally uniformly. If $X$ is compact, then $F_n \to f$ uniformly.

*Proof.* Step 1: $F_n \le f$. Fix $x$ and $n$. For $m \ge n$, $F_n(x) \le F_m(x)$. Let $m \to \infty$: the closed set $[F_n(x), \infty)$ contains $F_m(x)$ for all $m \ge n$, so it contains the limit $f(x)$.

Step 2: local uniform convergence. Fix $x \in X$ and $\varepsilon > 0$. By pointwise convergence choose $N$ with $f(x) - F_N(x) < \varepsilon$. The function $f - F_N$ is continuous, so $T = \{y : f(y) - F_N(y) < \varepsilon\}$ is an open neighbourhood of $x$. For $y \in T$ and $n \ge N$, Step 1 and the monotony give

$$0 \le f(y) - F_n(y) \le f(y) - F_N(y) < \varepsilon.$$

So $|f(y) - F_n(y)| < \varepsilon$ for all $y \in T$ and $n \ge N$. The neighbourhood $T$ depends on $\varepsilon$, and the definition of local uniform convergence allows this.

Step 3: the compact case. Let $X$ be compact and $\varepsilon > 0$. The open sets $T_x = \{y : f(y) - F_{N_x}(y) < \varepsilon\}$ of Step 2 cover $X$. Choose a finite subcover $T_{x_1}, \dots, T_{x_k}$, and let $N = \max_j N_{x_j}$. Each $y$ lies in some $T_{x_j}$, and for $n \ge N \ge N_{x_j}$, Step 2 gives $|f(y) - F_n(y)| < \varepsilon$. So one $N$ works for all $y$. $\square$

Each hypothesis is needed. The examples below remove the continuity of the limit (the powers $x^n$, a decreasing sequence), the monotony and the compactness, one at a time.

::: mathlib
`Monotone.tendstoLocallyUniformly_of_forall_tendsto` · `Mathlib.Topology.UniformSpace.Dini`

The theorem for a monotone family `F : ι → α → G` over a preorder `ι`, with continuous terms, a continuous limit and pointwise convergence along `atTop`. The target `G` is any normed lattice ordered group with `HasSolidNorm G`, the condition $|a| \le |b| \Rightarrow \lVert a \rVert \le \lVert b \rVert$ that Step 2 uses for the inequality $|f - F_n| \le |f - F_N|$. The conclusion is `TendstoLocallyUniformly`. The compact form is `Monotone.tendstoUniformly_of_forall_tendsto`, the decreasing form is `Antitone.tendstoUniformly_of_forall_tendsto`, and the form for bundled maps is `ContinuousMap.tendsto_of_monotone_of_pointwise`.

<?decl Monotone.tendstoLocallyUniformly_of_forall_tendsto?>
:::

### Examples

**Example (Uniform and not uniform).** Let $F_n(x) = x / n$ on $\mathbb{R}$. For each $x$, $F_n(x) \to 0$. On $[0, 1]$ the convergence is uniform: $\sup_{x \in [0, 1]} |x / n| = 1/n \to 0$. On $\mathbb{R}$ it is not uniform: for each $n$, the point $x = n$ has $|F_n(x)| = 1$. So the convergence is uniform on each bounded set, and it is locally uniform on $\mathbb{R}$, but it is not uniform on $\mathbb{R}$.

**Example (The powers $x^n$).** Let $F_n(x) = x^n$ on $[0, 1]$. The pointwise limit $f$ is $0$ on $[0, 1)$ and $f(1) = 1$. The functions $F_n$ are continuous and $f$ is not, so the corollary shows that the convergence is not uniform. A direct check: $F_n(2^{-1/n}) = 1/2$, so $\sup_{x < 1} |F_n(x) - f(x)| \ge 1/2$ for each $n$. On $[0, a]$ with $a < 1$ the convergence is uniform, with $\sup = a^n \to 0$.

**Example (Dini for a sequence of polynomials).** Let $F_n(x) = \sum_{k = 0}^{n} x^k / k!$ on $[0, 1]$. Each term is nonnegative, so $F_0 \le F_1 \le \cdots$. The limit $e^x$ is continuous, and $[0, 1]$ is compact. By the theorem of Dini, $F_n \to e^x$ uniformly on $[0, 1]$. Here the uniform bound is also direct: $0 \le e^x - F_n(x) \le e - F_n(1)$. The theorem of Dini gives the same conclusion with no formula for the error.

**Counterexample (Monotony is needed).** Let $F_n$ on $[0, 1]$ be the tent function with $F_n(0) = 0$, $F_n(1/(2n)) = 1$, $F_n(1/n) = 0$ and $F_n = 0$ on $[1/n, 1]$, linear between these points. Each $F_n$ is continuous, the limit $0$ is continuous, and $[0, 1]$ is compact. For each $x > 0$, $F_n(x) = 0$ once $1/n < x$, and $F_n(0) = 0$. So $F_n \to 0$ pointwise. But $\sup F_n = 1$, so the convergence is not uniform. The sequence is not monotone.

**Counterexample (Compactness is needed for uniformity).** Let $F_n(x) = \min(x, n)$ on $[0, \infty)$, an increasing sequence of continuous functions with the continuous limit $f(x) = x$. The theorem of Dini gives local uniform convergence. The convergence is not uniform, since $f(2n) - F_n(2n) = n$.

### The library around it

The predicates of uniform convergence are in `Mathlib.Topology.UniformSpace.UniformConvergence`, the continuity of limits in `Mathlib.Topology.UniformSpace.UniformApproximation`, and the theorem of Dini in `Mathlib.Topology.UniformSpace.Dini`. Section 5 describes the larger library: the general form `TendstoUniformlyOnFilter`, the uniformly Cauchy families `UniformCauchySeqOn`, the local forms of `Mathlib.Topology.UniformSpace.LocallyUniformConvergence`, the spaces of functions with the uniformity of uniform convergence, and equicontinuity.

A uniform limit of uniformly continuous functions is uniformly continuous, `TendstoUniformly.uniformContinuous`. The proof is the same $\varepsilon/3$ argument as above, with pairs of points in place of a fixed point. On a compact space local uniform convergence is uniform convergence, `tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace`. Step 3 of the proof of the theorem of Dini is one instance of this lemma.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that $F_n(x) = \sin(nx)/n$ converges uniformly to $0$ on $\mathbb{R}$.
2. (A) Show that $F_n(x) = n x (1 - x)^n$ converges pointwise to $0$ on $[0, 1]$ and not uniformly. Hint: evaluate at $x = 1/n$.
3. (A) Show that if $F_n \to f$ uniformly and $G_n \to g$ uniformly, with values in $\mathbb{R}$, then $F_n + G_n \to f + g$ uniformly.
4. (B) Show that a uniform limit of bounded functions $X \to \mathbb{R}$ is bounded, and that the product of two uniformly convergent sequences of bounded functions converges uniformly.
5. (B) State and prove the theorem of Dini for a decreasing sequence of continuous functions on a compact space.
6. (B) Let $p_0 = 0$ and $p_{n+1}(t) = p_n(t) + \frac12 (t - p_n(t)^2)$ on $[0, 1]$. Show by induction that $0 \le p_n(t) \le p_{n+1}(t) \le \sqrt{t}$, and deduce from the theorem of Dini that $p_n \to \sqrt{t}$ uniformly.
7. (C) Prove the theorem of uniform approximation for a target that is only a topological group, with the left uniformity.

### Notes and history

The distinction between pointwise and uniform convergence arose in the nineteenth century, in the study of series of functions such as Fourier series. The example of the powers $x^n$ shows that a pointwise limit of continuous functions need not be continuous, and uniform convergence is the standard condition that repairs this. The theorem of Dini carries the name of Ulisse Dini. Exercise 6 is the standard step in the proof of the theorem of Stone and Weierstrass in Chapter 11.

### Reference

<?reference?>
