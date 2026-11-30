---
title: The metrization of uniform spaces
kind: theory
modules:
  - Mathlib.Topology.Metrizable.Uniformity
  - Mathlib.Topology.Metrizable.Basic
explains:
  E3: [UniformSpace.metrizable_uniformity]
  E2: [PseudoMetricSpace.ofPreNNDist, UniformSpace.pseudoMetricSpace, UniformSpace.metricSpace, UniformSpace.metrizableSpace, UniformSpace.pseudoMetrizableSpace]
  E1: auto
lower:
  PseudoMetricSpace.ofPreNNDist: "a construction step of the main proof, treated as Lemma 1 of this section"
  UniformSpace.pseudoMetricSpace: "a choice of the pseudometric that the main theorem gives, with no new mathematics"
  UniformSpace.metricSpace: "the main theorem plus the T0 axiom, which turns a pseudometric into a metric"
  UniformSpace.metrizableSpace: "a direct corollary of the main theorem for T0 spaces"
  UniformSpace.pseudoMetrizableSpace: "immediate from the Mathlib definition of pseudometrizable spaces"
families: []
requires: [V13.C01, V13.C02, V13.C03, V13.C05, V13.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The metrization of uniform spaces

### Overview

A pseudometric space $(X, \rho)$ has a uniformity with a countable basis: the entourages $\{(x, y) : \rho(x, y) < 2^{-n}\}$ for $n \in \mathbb{N}$. This section proves the converse. If the filter $\mathcal{U}_X$ of entourages of a uniform space $X$ is countably generated, then a pseudometric on $X$ induces exactly this uniformity. If $X$ is also $T_0$, then the pseudometric is a metric.

The metrization theorem of Urysohn of Section 4 starts from a topology and builds a metric from continuous functions. The theorem of this section starts from a uniformity and builds the metric directly from the entourages. The idea is simple: give the pair $(x, y)$ the size $2^{-n}$ when the $n$-th entourage of a countable basis is the first one that does not contain $(x, y)$. This size is not a pseudometric in general, since the triangle inequality can fail. The proof replaces it by the largest pseudometric below it, and a chain lemma shows that this pseudometric is at least half of the size.

The section states the theorem, proves it in full in three lemmas, and gives examples. Mathlib follows the proof of Melikhov in the module `Mathlib.Topology.Metrizable.Uniformity`.

### Definitions

Let $X$ be a uniform space. The filter $\mathcal{U}_X$ is *countably generated* if it has a countable basis: a sequence $(V_n)$ of entourages such that each entourage contains some $V_n$. A uniform space is *pseudometrizable* if a pseudometric induces its uniformity, and *metrizable* if a metric does. For topological spaces the same words refer to the topology.

**Definition (Chain pseudometric).** Let $d : X \times X \to \mathbb{R}_{\ge 0}$ be a function with $d(x, x) = 0$ and $d(x, y) = d(y, x)$ for all $x, y \in X$. A *chain* from $x$ to $y$ is a finite sequence $x = x_0, x_1, \dots, x_k = y$ with $k \ge 0$. Its *length* is $k$ and its *$d$-sum* is $\sum_{i < k} d(x_i, x_{i+1})$. The *chain pseudometric* of $d$ is

$$\rho_d(x, y) = \inf \Big\{ \sum_{i < k} d(x_i, x_{i+1}) : x = x_0, \dots, x_k = y \text{ is a chain} \Big\}.$$

The function $d$ is a first measure of the size of a pair, with no triangle inequality. The chain pseudometric repairs the triangle inequality: it allows each path through intermediate points, and it takes the cheapest one.

::: mathlib
`PseudoMetricSpace.ofPreNNDist` · `Mathlib.Topology.Metrizable.Uniformity`

The pseudometric space structure with distance $\rho_d$, built from `d : X → X → ℝ≥0` and the two proofs `d x x = 0` and `d x y = d y x`. The formula is `PseudoMetricSpace.dist_ofPreNNDist`, and `PseudoMetricSpace.dist_ofPreNNDist_le` gives $\rho_d \le d$.

<?decl PseudoMetricSpace.ofPreNNDist?>
:::

### Theorems and proofs

**Theorem (Metrization of uniform spaces).** Let $X$ be a uniform space whose filter of entourages $\mathcal{U}_X$ is countably generated. Then there is a pseudometric $\rho$ on $X$ whose uniformity is $\mathcal{U}_X$.

::: mathlib
`UniformSpace.metrizable_uniformity` · `Mathlib.Topology.Metrizable.Uniformity`

The statement says that there is an instance `I : PseudoMetricSpace X` such that `I.toUniformSpace` is the given uniform structure of `X`, under `[IsCountablyGenerated (𝓤 X)]`. The docstring recommends `UniformSpace.pseudoMetricSpace` or `UniformSpace.metricSpace` for use in other proofs.

<?decl UniformSpace.metrizable_uniformity?>
:::

The proof has three lemmas. Lemma 1 gives the properties of the chain pseudometric. Lemma 2 is the chain lemma: under a weak form of the triangle inequality, $d \le 2 \rho_d$. Lemma 3 gives a countable basis of entourages that decreases fast. The proof of the theorem then defines $d$ from this basis.

**Lemma 1.** Let $d$ be as in the definition of the chain pseudometric. Then $\rho_d$ is a pseudometric with $\rho_d \le d$. Each pseudometric $p$ with $p \le d$ satisfies $p \le \rho_d$.

*Proof.* The chain $x$ of length $0$ has $d$-sum $0$, so $\rho_d(x, x) = 0$. The reverse of a chain from $x$ to $y$ is a chain from $y$ to $x$ with the same $d$-sum, since $d$ is symmetric, so $\rho_d(x, y) = \rho_d(y, x)$. The concatenation of a chain from $x$ to $y$ and a chain from $y$ to $z$ is a chain from $x$ to $z$, and its $d$-sum is the sum of the two $d$-sums. Take the infimum over both chains to get $\rho_d(x, z) \le \rho_d(x, y) + \rho_d(y, z)$. The chain $x, y$ of length $1$ gives $\rho_d(x, y) \le d(x, y)$. Last, let $p \le d$ be a pseudometric. For each chain from $x$ to $y$, the triangle inequality for $p$ gives $p(x, y) \le \sum_{i < k} p(x_i, x_{i+1}) \le \sum_{i < k} d(x_i, x_{i+1})$. Take the infimum to get $p(x, y) \le \rho_d(x, y)$. $\square$

**Lemma 2 (Chain lemma).** Let $d$ be as in the definition of the chain pseudometric, and suppose that $d$ satisfies the *weak triangle inequality*

$$d(x_1, x_4) \le 2 \max\big(d(x_1, x_2), d(x_2, x_3), d(x_3, x_4)\big) \quad \text{for all } x_1, x_2, x_3, x_4 \in X.$$

Then $d(x, y) \le 2 \rho_d(x, y)$ for all $x, y \in X$.

::: mathlib
`PseudoMetricSpace.le_two_mul_dist_ofPreNNDist` · `Mathlib.Topology.Metrizable.Uniformity`

The chain lemma for the pseudometric space `PseudoMetricSpace.ofPreNNDist d`. The hypothesis is the weak triangle inequality with `max`, and the result is `↑(d x y) ≤ 2 * dist x y`.

<?decl PseudoMetricSpace.le_two_mul_dist_ofPreNNDist?>
:::

*Proof.* It is sufficient to show that $d(x, y) \le 2L$ for each chain $x = x_0, \dots, x_k = y$ with $d$-sum $L$. The proof is by strong induction on the length $k$. If $k = 0$, then $x = y$ and $d(x, y) = 0$. If $k = 1$, then $d(x, y) = L \le 2L$.

Let $k \ge 2$, and suppose that the claim holds for all chains of length less than $k$. For $0 \le j \le k$, let $S_j = \sum_{i < j} d(x_i, x_{i+1})$ be the partial sums, so $S_0 = 0$ and $S_k = L$. Let $M$ be the largest index $j$ with $0 \le j \le k - 1$ and $2 S_j \le L$. It exists, since $j = 0$ is such an index. Split the chain into three parts.

1. The chain $x_0, \dots, x_M$ has length $M < k$ and $d$-sum $S_M$. By the induction hypothesis, $d(x, x_M) \le 2 S_M \le L$.
2. The single step satisfies $d(x_M, x_{M+1}) \le L$, since it is one term of the sum $L$.
3. The chain $x_{M+1}, \dots, x_k$ has length $k - M - 1 < k$ and $d$-sum $L - S_{M+1}$. By the induction hypothesis, $d(x_{M+1}, y) \le 2(L - S_{M+1})$. If $M + 1 \le k - 1$, then $2 S_{M+1} > L$ by the choice of $M$. If $M + 1 = k$, then $2 S_{M+1} = 2L \ge L$. In both cases $2(L - S_{M+1}) \le L$, so $d(x_{M+1}, y) \le L$.

The weak triangle inequality for the points $x, x_M, x_{M+1}, y$ now gives $d(x, y) \le 2 \max(L, L, L) = 2L$. $\square$

The constant $2$ in the weak triangle inequality is the important point: with it, the split at the middle of the chain closes the induction. Exercise 6 shows that the lemma fails for each constant larger than $3$.

**Lemma 3 (Fast basis).** Let $X$ be a uniform space with $\mathcal{U}_X$ countably generated. Then there is a decreasing sequence $(U_n)_{n \ge 0}$ of symmetric entourages that is a basis of $\mathcal{U}_X$, with

$$U_n \circ U_n \circ U_n \subseteq U_m \quad \text{for all } m < n.$$

*Proof.* Let $(W_n)$ be a countable basis of $\mathcal{U}_X$. The sets $V_n = W_0 \cap \dots \cap W_n$, made symmetric by intersection with their inverses, give a decreasing basis of symmetric entourages. This is `UniformSpace.has_seq_basis`. For each entourage $W$, the axioms of Chapter 7, Section 1 give an entourage $W'$ with $W' \circ W' \subseteq W$, and then an entourage $W''$ with $W'' \circ W'' \subseteq W'$. So $W'' \circ W'' \circ W'' \subseteq W$ when $W'' \subseteq W'$. Since $(V_n)$ is a decreasing basis, each entourage $W$ contains $V_j \circ V_j \circ V_j$ for all large $j$. So choose indices $\varphi(0) = 0 < \varphi(1) < \varphi(2) < \dots$ with $V_{\varphi(n+1)} \circ V_{\varphi(n+1)} \circ V_{\varphi(n+1)} \subseteq V_{\varphi(n)}$, and let $U_n = V_{\varphi(n)}$. A subsequence of a decreasing basis is again a decreasing basis. For $m < n$, the set $U_n$ is a subset of $U_{m+1}$, so $U_n \circ U_n \circ U_n \subseteq U_{m+1} \circ U_{m+1} \circ U_{m+1} \subseteq U_m$. $\square$

*Proof of the theorem.* Let $(U_n)$ be as in Lemma 3. For $x, y \in X$, define $d(x, y) = 2^{-n}$ if $n$ is the smallest index with $(x, y) \notin U_n$, and $d(x, y) = 0$ if $(x, y) \in U_n$ for all $n$. Each $U_n$ contains the diagonal, so $d(x, x) = 0$. Each $U_n$ is symmetric, so $d(x, y) = d(y, x)$.

First, for all $n$ and all $x, y \in X$,

$$2^{-n} \le d(x, y) \iff (x, y) \notin U_n. \qquad (\ast)$$

If $(x, y) \notin U_n$, then the smallest index $m$ with $(x, y) \notin U_m$ satisfies $m \le n$, so $d(x, y) = 2^{-m} \ge 2^{-n}$. If $(x, y) \in U_n$, then $(x, y) \in U_m$ for all $m \le n$, since the sequence decreases. So either $d(x, y) = 0$ or $d(x, y) = 2^{-m}$ with $m > n$, and in both cases $d(x, y) < 2^{-n}$.

Next, $d$ satisfies the weak triangle inequality. Let $x_1, x_2, x_3, x_4 \in X$. If $d(x_1, x_4) = 0$, there is nothing to prove. Otherwise $d(x_1, x_4) = 2^{-n}$ for some $n$, with $(x_1, x_4) \notin U_n$. Suppose that the three values $d(x_1, x_2)$, $d(x_2, x_3)$ and $d(x_3, x_4)$ are all less than $2^{-(n+1)}$. By $(\ast)$, the three pairs are in $U_{n+1}$. So $(x_1, x_4) \in U_{n+1} \circ U_{n+1} \circ U_{n+1} \subseteq U_n$, which is false. So one of the three values is at least $2^{-(n+1)}$, and two times the maximum is at least $2^{-n} = d(x_1, x_4)$.

Let $\rho = \rho_d$. By Lemma 1 and Lemma 2, $\rho$ is a pseudometric with $\rho \le d \le 2\rho$. It remains to compare the uniformity of $\rho$ with $\mathcal{U}_X$. The sets $B_n = \{(x, y) : \rho(x, y) < 2^{-n}\}$ form a basis of the uniformity of $\rho$, and the sets $U_n$ form a basis of $\mathcal{U}_X$.

- $U_n \subseteq B_n$. If $(x, y) \in U_n$, then $\rho(x, y) \le d(x, y) < 2^{-n}$ by $(\ast)$.
- $B_{n+1} \subseteq U_n$. If $\rho(x, y) < 2^{-(n+1)}$, then $d(x, y) \le 2\rho(x, y) < 2^{-n}$, so $(x, y) \in U_n$ by $(\ast)$.

So each set of one basis contains a set of the other basis, and the two filters are equal. $\square$

For a $T_0$ space, the pseudometric is a metric.

**Corollary (Metrizable uniform spaces).** Let $X$ be a $T_0$ uniform space with $\mathcal{U}_X$ countably generated. Then a metric on $X$ induces the uniformity $\mathcal{U}_X$. In particular, the topology of $X$ is metrizable.

*Proof.* Let $\rho$ be as in the theorem. If $\rho(x, y) = 0$, then $(x, y)$ is in each set $\{\rho < \varepsilon\}$ with $\varepsilon > 0$. These sets form a basis of $\mathcal{U}_X$, so $(x, y)$ is in each entourage. So $x$ and $y$ are inseparable, by `inseparable_iff_ker_uniformity`, and the $T_0$ axiom gives $x = y$. So $\rho$ is a metric. $\square$

::: mathlib
`UniformSpace.metricSpace` · `Mathlib.Topology.Metrizable.Uniformity`

A reducible definition, not an instance. It applies `MetricSpace.ofT0PseudoMetricSpace` to the pseudometric space `UniformSpace.pseudoMetricSpace X`. Write `letI := UniformSpace.metricSpace X` to use it in a proof.

<?decl UniformSpace.metricSpace?>
:::

- `UniformSpace.pseudoMetricSpace`: the pseudometric space structure that the theorem gives, chosen with the axiom of choice. Its uniformity is equal by definition to the given one, by `PseudoMetricSpace.replaceUniformity`, so no type class diamond appears.
- `UniformSpace.metrizableSpace`: the corollary for the topology. It is a theorem and not an instance, since an instance would make a loop with the uniformity of a metrizable space.
- `UniformSpace.pseudoMetrizableSpace`: an instance. Mathlib defines `TopologicalSpace.PseudoMetrizableSpace X` as the existence of a uniformity with a countably generated filter of entourages that induces the topology of $X$. So the instance is immediate, and the theorem of this section shows that the definition agrees with the existence of a pseudometric that induces the topology. The function `TopologicalSpace.pseudoMetrizableSpacePseudoMetric` chooses such a pseudometric.

### Examples

**Example 1 (The construction on the real line).** Let $X = \mathbb{R}$ and $U_n = \{(x, y) : |x - y| < 4^{-n}\}$. These sets are symmetric, they decrease, and they form a basis of the uniformity of $\mathbb{R}$. For $m < n$, a pair in $U_n \circ U_n \circ U_n$ satisfies $|x - y| < 3 \cdot 4^{-n} < 4^{-(n-1)} \le 4^{-m}$, so the condition of Lemma 3 holds. The function $d$ of the proof is $d(x, y) = 1$ if $|x - y| \ge 1$, and $d(x, y) = 2^{-n}$ if $4^{-n} \le |x - y| < 4^{-(n-1)}$ with $n \ge 1$. So $d(x, y) \le \sqrt{|x - y|} < 2 d(x, y)$ when $|x - y| < 1$. The function $d$ is not a pseudometric: $d(0, 1/4) = 1/2$, but $d(0, 15/64) = 1/4$ and $d(15/64, 1/4) = 1/8$. The chain pseudometric $\rho$ lies between $d/2$ and $d$. It induces the usual uniformity of $\mathbb{R}$, but it is not the usual metric: for small $|x - y|$ it is near $\sqrt{|x - y|}$ up to a factor $4$. So the theorem gives a compatible pseudometric, not a natural one.

**Example 2 (Countable products).** Let $X = \prod_{i \in \mathbb{N}} X_i$ be a product of pseudometric spaces $(X_i, \rho_i)$, with the product uniformity. The entourages $\{(x, y) : \rho_i(x_i, y_i) < 1/n \text{ for all } i < n\}$ with $n \ge 1$ form a countable basis. So the theorem gives a pseudometric that induces the product uniformity. Here a direct formula also works: $\sum_i 2^{-i} \min(\rho_i(x_i, y_i), 1)$.

**Example 3 (Compact convergence).** Let $C(\mathbb{R}, \mathbb{R})$ have the uniformity of compact convergence of Chapter 7, Section 9. Each compact set of $\mathbb{R}$ lies in some interval $[-n, n]$. So the entourages $E([-n, n], V_n)$ with $V_n = \{(s, t) : |s - t| < 1/n\}$ form a countable basis, and the space is metrizable by the corollary. The instance `ContinuousMap.instMetrizableSpace` applies this argument to $C(X, Y)$ for $X$ weakly locally compact and $\sigma$-compact and $Y$ metrizable, with a compact exhaustion of $X$ in place of the intervals $[-n, n]$.

**Counterexample (An uncountable product).** Let $X = \{0, 1\}^{\mathbb{R}}$ with the product uniformity of the discrete uniformity on $\{0, 1\}$. It is a compact Hausdorff space. Suppose that the entourages $V_n$ form a countable basis. Then the balls $V_n[x]$ form a countable neighbourhood basis at a point $x$. Each $V_n[x]$ contains a basic open set that restricts only the coordinates in a finite set $F_n \subseteq \mathbb{R}$. Choose $t \notin \bigcup_n F_n$. The neighbourhood $\{y : y_t = x_t\}$ contains no $V_n[x]$, since the basic set in $V_n[x]$ contains a point $y$ with $y_t \ne x_t$. This is false, so $\mathcal{U}_X$ is not countably generated, and $X$ is not metrizable.

### The library around it

Section 3 of this chapter lists the classes `TopologicalSpace.PseudoMetrizableSpace` and `TopologicalSpace.MetrizableSpace`. The theorem of this section connects them with uniform spaces. On a pseudometrizable topological space, `TopologicalSpace.pseudoMetrizableSpacePseudoMetric` chooses a compatible pseudometric, and `TopologicalSpace.metrizableSpaceMetric` chooses a compatible metric on a metrizable space. Both are reducible definitions for use with `letI`. An extended pseudometric space has the countable basis $\{\mathrm{edist} < 2^{-n}\}$ of entourages, so the instances `PseudoEMetricSpace.pseudoMetrizableSpace` and `EMetricSpace.metrizableSpace` follow.

The metrization theorem of Urysohn of Section 4 uses a different route in Mathlib, an embedding in the space of bounded real sequences. The two theorems are related: a second countable $T_3$ space carries a uniformity with a countable basis, and the theorem of this section then gives the metric. Exercise 5 gives the case of compact spaces.

### Exercises

1. (A) In the proof of the theorem, show that $d(x, y) = 0$ if and only if $(x, y) \in U_n$ for all $n$, and that this holds if and only if $x$ and $y$ are inseparable.
2. (A) In Example 1, check the values $d(0, 1/4) = 1/2$, $d(0, 15/64) = 1/4$ and $d(15/64, 1/4) = 1/8$, and deduce that $d$ does not satisfy the triangle inequality.
3. (B) Let $X = \mathbb{R}$ and $d(x, y) = (x - y)^2$. Show that $\rho_d = 0$, with chains of $k$ equal steps. Find four points at which the weak triangle inequality fails.
4. (B) Show that the uniformity of a pseudometric space is countably generated. Deduce that a uniform space is pseudometrizable if and only if its filter of entourages is countably generated.
5. (B) Let $X$ be a compact Hausdorff space with its unique uniformity, the neighbourhood filter $\mathcal{N}(\Delta)$ of the diagonal, from Chapter 7, Section 7. Show that $X$ is metrizable if and only if $\Delta$ has a countable basis of neighbourhoods in $X \times X$.
6. (C) Let $K > 3$. Find $p > 1$ with $3^p \le K$, and let $d(x, y) = |x - y|^p$ on $\mathbb{R}$. Show that $d(x_1, x_4) \le K \max(d(x_1, x_2), d(x_2, x_3), d(x_3, x_4))$ for all points, but $\rho_d = 0$. So the chain lemma fails with the constant $K$ in place of $2$.
7. (L) Let `X` be a uniform space with `[IsCountablyGenerated (𝓤 X)]` and `[T0Space X]`. State `TopologicalSpace.MetrizableSpace X` in Lean and prove it with `UniformSpace.metrizableSpace`. Then use `letI := UniformSpace.metricSpace X` to state that the distance is continuous.

### Notes and history

The chain pseudometric is the largest pseudometric below a given symmetric function, and the chain lemma with the constant $2$ is the core of the metrization lemma for uniform spaces. Kelley, *General topology*, Chapter 6, proves the theorem with a chain argument of the same kind, and Bourbaki, *General topology*, Chapter IX, gives it for uniformities defined by families of pseudometrics. Mathlib follows the note of Melikhov, *Metrizable uniform spaces*, where the weak triangle inequality has the form of Lemma 2.

### Reference

<?reference?>
