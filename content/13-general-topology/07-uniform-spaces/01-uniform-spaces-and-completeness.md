---
title: Uniform spaces, Cauchy filters and completeness
kind: theory
modules:
  - Mathlib.Topology.UniformSpace.Defs
  - Mathlib.Topology.UniformSpace.Cauchy
  - Mathlib.Topology.UniformSpace.HeineCantor
  - Mathlib.Topology.UniformSpace.Real
explains:
  E3: [UniformSpace, Cauchy, CauchySeq, CompleteSpace, IsComplete, CompactSpace.uniformContinuous_of_continuous, Real.instCompleteSpace]
  E2: [uniformity, UniformContinuous, Metric.mem_uniformity_dist, UniformContinuous.continuous, IsCompact.uniformContinuousOn_of_continuous, cauchy_nhds, Cauchy.mono, Cauchy.map, Filter.Tendsto.cauchySeq, le_nhds_of_cauchy_adhp, IsClosed.isComplete, IsComplete.isClosed, completeSpace_iff_isComplete_univ, UniformSpace.complete_of_cauchySeq_tendsto, UniformContinuousOn, nhds_basis_uniformity']
  E1: auto
lower:
  UniformContinuousOn: "the relative form of the definition UniformContinuous, equal to the uniform continuity of the restriction by uniformContinuousOn_iff_restrict"
  nhds_basis_uniformity': "a basic step that turns a basis of the uniformity into a basis of each neighbourhood filter; nhds_basis_uniformity is the same with the other side of the entourage"
families: []
requires: [V04, V13.C01, V13.C02, V13.C03, V13.C04, V13.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Uniform spaces, Cauchy filters and completeness

### Overview

In a metric space, the sets $V_\varepsilon = \{(x, y) : d(x, y) < \varepsilon\}$ say when two points are $\varepsilon$-close. A uniform space keeps only the filter that these sets generate on $X \times X$. This filter is enough to define uniform continuity, Cauchy filters and completeness, and it gives a topology. This section states the definitions, proves the theorem of Heine, and gives the basic facts on complete sets, with the example that $\mathbb{Q}$ is not complete.

### Definitions

For relations $V, W \subseteq X \times X$, write $V^{-1} = \{(y, x) : (x, y) \in V\}$ and $V \circ W = \{(x, z) : \exists y, (x, y) \in V, (y, z) \in W\}$. The diagonal is $\Delta = \{(x, x)\}$.

**Definition (Uniform space).** A uniform structure on $X$ is a filter $\mathcal{U}$ on $X \times X$, whose members are called entourages, such that:

1. each entourage contains $\Delta$;
2. if $V \in \mathcal{U}$, then $V^{-1} \in \mathcal{U}$;
3. for each $V \in \mathcal{U}$ there is $W \in \mathcal{U}$ with $W \circ W \subseteq V$.

Its topology has the neighbourhood filters $\mathcal{N}(x) = \{V[x] : V \in \mathcal{U}\}$, where $V[x] = \{y : (x, y) \in V\}$.

Axiom 3 is the triangle inequality in disguise: for a metric, $V_{\varepsilon/2} \circ V_{\varepsilon/2} \subseteq V_\varepsilon$.

::: mathlib
`UniformSpace` · `Mathlib.Topology.UniformSpace.Defs`

A class with the filter `uniformity α`, written `𝓤 α`, the three axioms in filter form, and a topology that must agree with the one above. Each metric space has this instance, and `Metric.mem_uniformity_dist` says that `s ∈ 𝓤 α` if and only if `s` contains some `{p | dist p.1 p.2 < ε}`.

<?decl UniformSpace?>
:::

**Definition (Uniform continuity).** A map $f : X \to Y$ of uniform spaces is uniformly continuous if for each entourage $W$ of $Y$, the set $\{(x, x') : (f(x), f(x')) \in W\}$ is an entourage of $X$. In filter language, $(f \times f)$ tends to $\mathcal{U}_Y$ along $\mathcal{U}_X$.

::: mathlib
`UniformContinuous` · `Mathlib.Topology.UniformSpace.Defs`

`Tendsto (fun x : α × α => (f x.1, f x.2)) (𝓤 α) (𝓤 β)`. For metric spaces, `Metric.uniformContinuous_iff` gives the $\varepsilon$-$\delta$ form with one $\delta$ for all points. Chapter 3, Section 1 proves it in full. `UniformContinuous.continuous` gives continuity.

<?decl UniformContinuous?>
:::

**Definition (Uniform continuity on a set).** Let $s \subseteq X$. A map $f : X \to Y$ is uniformly continuous on $s$ if for each entourage $W$ of $Y$ there is an entourage $V$ of $X$ such that $(f(x), f(x')) \in W$ for all $x, x' \in s$ with $(x, x') \in V$.

The definition is the form of uniform continuity that the theorem of Heine gives for a compact subset of a space that is not compact. It is equivalent to the uniform continuity of the restriction $f|_s$ for the induced uniform structure on $s$.

::: mathlib
`UniformContinuousOn` · `Mathlib.Topology.UniformSpace.Defs`

`Tendsto (fun x : α × α => (f x.1, f x.2)) (𝓤 α ⊓ 𝓟 (s ×ˢ s)) (𝓤 β)`. The lemma `uniformContinuousOn_iff_restrict` gives the form with the restriction, and `Metric.uniformContinuousOn_iff` gives the form with $\varepsilon$ and $\delta$.

<?decl UniformContinuousOn?>
:::

**Definition (Cauchy filter, complete).** A filter $F$ on $X$ is Cauchy if it is proper and $F \times F \le \mathcal{U}$: for each entourage $V$ there is $A \in F$ with $A \times A \subseteq V$. A sequence is Cauchy if its image filter of $\mathrm{atTop}$ is Cauchy. A set $K$ is complete if each Cauchy filter $F$ with $K \in F$ converges to a point of $K$. The space is complete if $X$ is a complete set.

For a metric, $A \times A \subseteq V_\varepsilon$ says that $A$ has diameter at most $\varepsilon$. So a sequence is Cauchy if and only if, for each $\varepsilon$, some tail has small diameter: the definition of Chapter 3.

::: mathlib
`Cauchy` · `Mathlib.Topology.UniformSpace.Cauchy`

`Cauchy f` is `NeBot f ∧ f ×ˢ f ≤ 𝓤 α`. The rules `Cauchy.mono` (a finer proper filter is Cauchy) and `Cauchy.map` (images under uniformly continuous maps) are the ones used most.

<?decl Cauchy?>
:::

::: mathlib
`CauchySeq` · `Mathlib.Topology.UniformSpace.Cauchy`

`Cauchy (atTop.map u)`. A convergent sequence is Cauchy by `Filter.Tendsto.cauchySeq`.

<?decl CauchySeq?>
:::

::: mathlib
`CompleteSpace` · `Mathlib.Topology.UniformSpace.Cauchy`

The class with the field `complete`: each Cauchy filter converges. `UniformSpace.complete_of_cauchySeq_tendsto` reduces it to sequences when the uniformity is countably generated, as for metric spaces. `Real.instCompleteSpace` is the instance for `ℝ`.

<?decl CompleteSpace?>
:::

::: mathlib
`IsComplete` · `Mathlib.Topology.UniformSpace.Cauchy`

A complete set: each Cauchy filter `f ≤ 𝓟 s` has a limit in `s`. `completeSpace_iff_isComplete_univ` relates it to the class.

<?decl IsComplete?>
:::

### Theorems and proofs

**Theorem (Convergent filters are Cauchy).** If $F$ is proper and $F \le \mathcal{N}(x)$, then $F$ is Cauchy. If a Cauchy filter $F$ has a cluster point $x$, then $F \to x$.

*Proof.* Let $V$ be an entourage, and $W$ a symmetric entourage with $W \circ W \subseteq V$. Then $W[x] \in F$, and for $y, z \in W[x]$, $(y, x) \in W$ and $(x, z) \in W$, so $(y, z) \in V$. This proves the first claim.

For the second, let $V$ be an entourage, and $W$ symmetric with $W \circ W \subseteq V$. Choose $A \in F$ with $A \times A \subseteq W$. Since $x$ is a cluster point, $A$ meets $W[x]$ at some $a$. For each $y \in A$, $(x, a) \in W$ and $(a, y) \in W$, so $y \in V[x]$. So $V[x] \in F$. $\square$

::: mathlib
`le_nhds_of_cauchy_adhp` · `Mathlib.Topology.UniformSpace.Cauchy`

The second claim. The first is `cauchy_nhds` for the filter `𝓝 a`, with `Cauchy.mono`.

<?decl le_nhds_of_cauchy_adhp?>
:::

**Proposition.** Let $(V_i)_{i \in I}$ be a basis of the uniformity of $X$. Then for each $x \in X$ the sets $V_i[x] = \{y : (x, y) \in V_i\}$ form a basis of the neighbourhood filter $\mathcal{N}(x)$.

*Proof.* Each $V_i[x]$ is a neighbourhood of $x$ by the definition of the topology. Let $N$ be a neighbourhood of $x$. Then $N \supseteq V[x]$ for some entourage $V$, and $V \supseteq V_i$ for some $i$, so $N \supseteq V_i[x]$. $\square$

So a basis of entourages gives a basis of neighbourhoods at each point. For a metric space, the entourages $\{d < 1/n\}$ give the balls $B(x, 1/n)$.

::: mathlib
`nhds_basis_uniformity'` · `Mathlib.Topology.UniformSpace.Defs`

The hypothesis is `(𝓤 α).HasBasis p s`, and the basis of `𝓝 x` is the ball `(s i).inv.ball x`, which is the set $V_i[x]$ above. The form without the prime, `nhds_basis_uniformity`, uses the other side, $\{y : (y, x) \in V_i\}$.

<?decl nhds_basis_uniformity'?>
:::

**Theorem (Complete and closed sets).** A closed subset of a complete space is complete. In a Hausdorff uniform space, a complete set is closed.

*Proof.* Let $K$ be closed in a complete space, and $F$ Cauchy with $K \in F$. Then $F \to x$ for some $x$. Each neighbourhood of $x$ is in $F$, so it meets $K$, and $x \in \overline{K} = K$.

Let $K$ be complete and $x \in \overline{K}$. The filter $F = \mathcal{N}(x) \sqcap \mathcal{P}(K)$ is proper and finer than $\mathcal{N}(x)$, so it is Cauchy. It contains $K$, so it converges to some $y \in K$. It also converges to $x$, and limits are unique in a Hausdorff space, so $x = y \in K$. $\square$

::: mathlib
`IsClosed.isComplete` · `Mathlib.Topology.UniformSpace.Cauchy`

The first claim. The second is `IsComplete.isClosed`, with a `T2Space` hypothesis.

<?decl IsClosed.isComplete?>
:::

**Theorem (Heine).** A continuous map $f : X \to Y$ from a compact uniform space is uniformly continuous.

*Proof.* Let $W$ be an entourage of $Y$, and $W'$ a symmetric entourage with $W' \circ W' \subseteq W$. Let $D = \{(x, x') : (f(x), f(x')) \in W\}$, and suppose that $D$ is not an entourage. Then each entourage $V$ meets the complement of $D$, so the filter $G = \mathcal{U}_X \sqcap \mathcal{P}((X \times X) \setminus D)$ is proper. Its image under the first projection is a proper filter on the compact space $X$, so it has a cluster point $a$.

By continuity at $a$, $P = f^{-1}(W'[f(a)])$ is a neighbourhood of $a$. Choose an entourage $V$ with $(V \circ V)[a] \subseteq P$. The set $V \setminus D$ is in $G$, so its first projection meets the neighbourhood $V[a]$. So there is $(x, x') \in V \setminus D$ with $(a, x) \in V$. Then $x \in P$, and $(a, x') \in V \circ V$, so $x' \in P$. Both $f(x)$ and $f(x')$ lie in $W'[f(a)]$, and since $W'$ is symmetric, $(f(x), f(x')) \in W' \circ W' \subseteq W$. So $(x, x') \in D$, a contradiction. $\square$

::: mathlib
`CompactSpace.uniformContinuous_of_continuous` · `Mathlib.Topology.UniformSpace.HeineCantor`

The theorem, with the class `CompactSpace α` on the source and any uniform space as the target. `IsCompact.uniformContinuousOn_of_continuous` is the version for a compact subset. For metric spaces, `Metric.uniformContinuous_iff` turns the conclusion into the form with one $\delta$ for each $\varepsilon$.

<?decl CompactSpace.uniformContinuous_of_continuous?>
:::

The compactness is needed. The counterexamples at the end of the section give continuous maps on $\mathbb{R}$ and on $(0, 1)$ that are not uniformly continuous.

**Theorem (Completeness of the real line).** The space $\mathbb{R}$, with the uniform structure of the metric $|x - y|$, is complete.

The proof uses one fact from outside the subject of the volume: each nonempty set of real numbers that is bounded above has a least upper bound. Volume 4 states it for conditionally complete lattices, and Volume 2 builds $\mathbb{R}$ with it. The proof first treats Cauchy sequences, and then reduces Cauchy filters to sequences.

*Proof.* Step 1: each Cauchy sequence $(a_n)$ converges. Choose $N_0$ with $|a_m - a_n| < 1$ for $m, n \ge N_0$. Then $|a_n| \le \max(|a_0|, \dots, |a_{N_0}|) + 1$ for all $n$, so the sequence is bounded. For each $n$ let $s_n = \sup \{a_k : k \ge n\}$. It exists by the least upper bound property. The sequence $(s_n)$ is decreasing and bounded below, so $L = \inf_n s_n$ exists.

Let $\varepsilon > 0$, and choose $N$ with $|a_m - a_n| < \varepsilon$ for $m, n \ge N$. For $n \ge N$, all $a_k$ with $k \ge n$ lie in $(a_N - \varepsilon, a_N + \varepsilon)$, so $a_N - \varepsilon \le s_n \le a_N + \varepsilon$. The sequence $(s_n)$ is decreasing, so $L = \inf_{n \ge N} s_n$, and then $a_N - \varepsilon \le L \le a_N + \varepsilon$. So for $n \ge N$, $|a_n - L| \le |a_n - a_N| + |a_N - L| < 2 \varepsilon$. Thus $a_n \to L$.

Step 2: each Cauchy filter $F$ converges. For each $n \ge 1$ choose $A_n \in F$ with $|x - y| < 1/n$ for $x, y \in A_n$. Replace $A_n$ by $A_1 \cap \dots \cap A_n$, which is still in $F$. Then $A_1 \supseteq A_2 \supseteq \cdots$. Each $A_n$ is nonempty, since $F$ is proper, so choose $x_n \in A_n$. For $m \ge n$, $x_m$ and $x_n$ lie in $A_n$, so $|x_m - x_n| < 1/n$. The sequence $(x_n)$ is Cauchy, and by Step 1 it has a limit $L$.

Let $\varepsilon > 0$. Choose $n$ with $1/n < \varepsilon/2$ and $|x_m - L| < \varepsilon / 2$ for $m \ge n$. For $y \in A_n$, $|y - L| \le |y - x_n| + |x_n - L| < \varepsilon$. So the interval $(L - \varepsilon, L + \varepsilon)$ contains $A_n$, and it is in $F$. The intervals around $L$ form a basis of $\mathcal{N}(L)$, so $F \le \mathcal{N}(L)$ and $F \to L$. $\square$

Step 2 works in each metric space: a space in which each Cauchy sequence converges is complete. This is the role of `UniformSpace.complete_of_cauchySeq_tendsto` in the library.

::: mathlib
`Real.instCompleteSpace` · `Mathlib.Topology.UniformSpace.Real`

The instance `CompleteSpace ℝ`. The proof in Mathlib has the same two steps. It reduces Cauchy filters to Cauchy sequences with `Metric.complete_of_cauchySeq_tendsto`. For a sequence it takes the limit `CauSeq.lim`, which comes from the construction of `ℝ` from Cauchy sequences of rationals, and not from suprema.

<?decl Real.instCompleteSpace?>
:::

### Examples

**Counterexample ($\mathbb{Q}$ is not complete).** Define rationals $a_0 = 1$, $b_0 = 2$, and bisect: with $m = (a_n + b_n)/2$, set $(a_{n+1}, b_{n+1}) = (m, b_n)$ if $m^2 < 2$ and $(a_n, m)$ otherwise. Since no rational has square $2$, the second case means $m^2 > 2$. By induction $a_n^2 < 2 < b_n^2$, $a_n \le a_{n+1} \le b_{n+1} \le b_n$, and $b_n - a_n = 2^{-n}$. For $m \ge n$, $|a_m - a_n| \le 2^{-n}$, so $(a_n)$ is Cauchy in $\mathbb{Q}$. Suppose $a_n \to q \in \mathbb{Q}$. Then $b_n = a_n + 2^{-n} \to q$ too. Squaring is continuous, so $a_n^2 \to q^2$ and $b_n^2 \to q^2$. From $a_n^2 < 2 < b_n^2$, $q^2 \le 2 \le q^2$, and $q^2 = 2$. This is impossible. So $\mathbb{Q}$ is not complete. The same sequence converges to $\sqrt{2}$ in $\mathbb{R}$, which is complete.

**Example (A uniform structure that is not from a metric).** Let $X = \mathbb{R}^{\mathbb{R}}$ with the entourages that contain a set $\{(f, g) : |f(t) - g(t)| < \varepsilon \text{ for } t \in T\}$, with $T$ finite and $\varepsilon > 0$. This is the uniformity of pointwise convergence. Its topology is the product topology, which is not first countable, so no metric gives it. It is complete: a Cauchy filter gives a Cauchy filter in each coordinate.

**Example (The square root on $[0, 1]$).** The map $f(x) = \sqrt{x}$ is continuous on the compact space $[0, 1]$, so the theorem of Heine says that it is uniformly continuous. Here an explicit $\delta$ exists. For $0 \le x \le y$, $(\sqrt{y} - \sqrt{x})^2 \le (\sqrt{y} - \sqrt{x})(\sqrt{y} + \sqrt{x}) = y - x$, so $|\sqrt{y} - \sqrt{x}| \le \sqrt{|y - x|}$. So $\delta = \varepsilon^2$ works for each $\varepsilon > 0$. The derivative $1/(2\sqrt{x})$ is not bounded near $0$, so the map is not Lipschitz. Uniform continuity is weaker than a Lipschitz bound, and the theorem of Heine gives only uniform continuity.

**Example (The decimal expansion converges).** Let $d_1, d_2, \dots$ be digits in $\{0, \dots, 9\}$, and $a_n = \sum_{k = 1}^{n} d_k 10^{-k}$. For $m \ge n$, $0 \le a_m - a_n \le \sum_{k > n} 9 \cdot 10^{-k} = 10^{-n}$. So $(a_n)$ is Cauchy, and by the completeness of $\mathbb{R}$ it converges. This is why each infinite decimal expansion names a real number. In $\mathbb{Q}$ the same sequence need not converge: the digits of $\sqrt{2}$ give a counterexample.

**Counterexample (Continuous but not uniformly continuous).** The map $x \mapsto x^2$ on $\mathbb{R}$ is continuous and not uniformly continuous: $(n + 1/n)^2 - n^2 > 2$ while the points are $1/n$ apart. On the compact set $[0, 1]$ the theorem of Heine applies.

### The library around it

The definitions are in `Mathlib.Topology.UniformSpace.Defs`, the Cauchy filters and complete sets in `Mathlib.Topology.UniformSpace.Cauchy`, and the theorem of Heine in `Mathlib.Topology.UniformSpace.HeineCantor`. The completeness of `ℝ` is in `Mathlib.Topology.UniformSpace.Real`. Each metric space carries a uniform structure, and all metric statements about Cauchy sequences, such as `Metric.cauchySeq_iff` of Chapter 3, are special cases. Topological groups also carry a uniform structure; the volume on topological algebra treats it.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that a uniformly continuous map sends Cauchy sequences to Cauchy sequences.
2. (A) Show that the discrete uniformity, with $\Delta$ as an entourage, makes each set complete.
3. (A) Show that $(0, 1)$ is not complete with the usual metric, although it is homeomorphic to the complete space $\mathbb{R}$.
4. (B) Show that a product of two complete uniform spaces is complete.
5. (B) Show that a compact uniform space is complete.
6. (B) Show that $x \mapsto 1/x$ is not uniformly continuous on $(0, 1)$ and is uniformly continuous on $[1, \infty)$.
7. (C) Show that on a compact Hausdorff space there is exactly one uniform structure that gives its topology.
8. (A) Show directly that $x \mapsto x^2$ is uniformly continuous on $[0, 1]$, with $\delta = \varepsilon / 2$.
9. (B) Show that a monotone bounded sequence of real numbers is Cauchy, and deduce the monotone convergence theorem from the completeness of $\mathbb{R}$.

### Notes and history

Weil introduced uniform spaces in 1937, and Bourbaki made them the basis of the general topology of analysis. Cauchy filters replace Cauchy sequences when the uniformity is not countably generated. Heine proved the theorem on uniform continuity for intervals in 1872; Cantor had used it before. Mathlib follows Bourbaki and defines completeness with filters, so the metric form is a theorem.

### Reference

<?reference?>
