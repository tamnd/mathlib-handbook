---
title: Lipschitz maps, Hölder maps and uniform convergence
kind: theory
modules:
  - Mathlib.Topology.EMetricSpace.Lipschitz
  - Mathlib.Topology.MetricSpace.Holder
  - Mathlib.Topology.EMetricSpace.Basic
explains:
  E3: [LipschitzWith, HolderWith, EMetric.tendstoUniformlyOn_iff]
  E2: [LipschitzWith.edist_le_mul, HolderWith.edist_le, LipschitzWith.holderWith, HolderWith.continuous, HolderOnWith]
  E1: auto
lower:
  HolderOnWith: "the restriction of HolderWith to a set, a one line definition with the same theory as HolderWith, which has E3 here"
families: []
requires: [V04, V13.C01, V13.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lipschitz maps, Hölder maps and uniform convergence

### Overview

Continuity says that $f(x)$ is near $f(a)$ when $x$ is near $a$. It does not say how near. A Lipschitz map controls the distance between values by a constant times the distance between points. A Hölder map controls it by a constant times a power of the distance. Both conditions are global and quantitative, and both give uniform continuity at once. They are the usual hypotheses of the theorems of analysis on existence and approximation, for example the fixed point theorem of Banach in Chapter 9 and the theorem of Picard and Lindelöf on differential equations.

The second subject of the section is uniform convergence. A sequence of functions converges uniformly on a set if one index serves for each point of the set. Chapter 7 defines uniform convergence for each uniform space. This section proves its $\varepsilon$ form for an extended pseudometric space, and uses it on concrete sequences.

Mathlib states the three notions with the extended distance $e(x, y) \in [0, \infty]$ of Section 1, and with constants in $[0, \infty)$. A pseudometric space is an extended pseudometric space with $e(x, y) = d(x, y)$, so each statement below applies to metric spaces.

### Definitions

In this section $X$, $Y$ and $Z$ are extended pseudometric spaces, with extended distance $e$. The products $K \cdot e(x, y)$ and the powers $e(x, y)^r$ are computed in $[0, \infty]$, with $K \cdot \infty = \infty$ for $K > 0$, $0 \cdot \infty = 0$, $\infty^r = \infty$ for $r > 0$ and $t^0 = 1$ for each $t$.

**Definition (Lipschitz map).** Let $K \ge 0$ be a real number. A map $f : X \to Y$ is Lipschitz with constant $K$, or $K$-Lipschitz, if
$$e(f(x), f(y)) \le K \, e(x, y) \quad \text{for all } x, y \in X.$$

A Lipschitz map does not stretch distances by more than the factor $K$. The smallest such $K$, when one exists, measures how much $f$ can stretch. A map with $K < 1$ is a contraction, the subject of the fixed point theorem of Banach. The first properties are in the theorem on Lipschitz and Hölder maps below: the identity is $1$-Lipschitz, a constant map is $0$-Lipschitz, composites of Lipschitz maps are Lipschitz, and each Lipschitz map is uniformly continuous.

::: mathlib
`LipschitzWith` · `Mathlib.Topology.EMetricSpace.Lipschitz`

`LipschitzWith K f` is `∀ x y, edist (f x) (f y) ≤ K * edist x y`, with `K : ℝ≥0` and the product in `ℝ≥0∞`. The inequality is `LipschitzWith.edist_le_mul`. For pseudometric spaces, `lipschitzWith_iff_dist_le_mul` gives the form with `dist`, and `LipschitzWith.dist_le_mul` applies it.

<?decl LipschitzWith?>
:::

**Definition (Hölder map).** Let $C \ge 0$ and $r \ge 0$ be real numbers. A map $f : X \to Y$ is Hölder with constant $C$ and exponent $r$ if
$$e(f(x), f(y)) \le C \, e(x, y)^r \quad \text{for all } x, y \in X.$$

For $r = 1$ this is the Lipschitz condition. For $0 < r < 1$ it allows a map to stretch small distances by large factors, but only in a controlled way: the square root on $[0, \infty)$ is Hölder with exponent $1/2$ and not Lipschitz. For $r = 0$ the condition says only that $e(f(x), f(y)) \le C$, so it does not even give continuity. The first properties are in the theorem below: a Hölder map with exponent $r > 0$ is uniformly continuous, and a composite of Hölder maps is Hölder, with the product of the exponents.

::: mathlib
`HolderWith` · `Mathlib.Topology.MetricSpace.Holder`

`HolderWith C r f` is `∀ x y, edist (f x) (f y) ≤ C * edist x y ^ (r : ℝ)`, with `C r : ℝ≥0`. The inequality is `HolderWith.edist_le`, and `HolderWith.dist_le` is the form with `dist` for pseudometric spaces. The case `r = 1` is `holderWith_one`.

<?decl HolderWith?>
:::

**Definition (Hölder map on a set).** Let $s \subseteq X$. A map $f : X \to Y$ is Hölder on $s$ with constant $C$ and exponent $r$ if $e(f(x), f(y)) \le C \, e(x, y)^r$ for all $x, y \in s$.

The definition is the Hölder condition for the restriction of $f$ to $s$. Its purpose is the many maps that are Hölder only on a part of their domain: the map $x \mapsto x^2$ on $\mathbb{R}$ is Hölder with constant $2R$ and exponent $1$ on $[-R, R]$, but it is not Hölder with exponent $1$ on $\mathbb{R}$, because $|x^2 - y^2| = |x + y| \, |x - y|$. The Lean name is `HolderOnWith C r f s`. A Hölder map is Hölder on each set (`HolderWith.holderOnWith`), the condition passes to subsets (`HolderOnWith.mono`), and for $r > 0$ it gives continuity on $s$ (`HolderOnWith.continuousOn`), by the proof of part 4 of the theorem below.

**Definition (Uniform convergence on a set).** Let $S$ be a set, $(F_i)_{i \in I}$ a family of maps $S \to Y$, $f : S \to Y$, $s \subseteq S$ and $p$ a filter on $I$. The family $(F_i)$ converges to $f$ uniformly on $s$ along $p$ if for each entourage $V$ of the uniform structure of $Y$, the set of the $i$ with $(f(x), F_i(x)) \in V$ for all $x \in s$ is in $p$. Chapter 7, Section 6 gives the same definition on the whole space for each uniform space $Y$. The uniform structure of $Y$ is the filter on $Y \times Y$ whose members are the sets that contain $U_\varepsilon = \{(y, y') : e(y, y') < \varepsilon\}$ for some $\varepsilon > 0$.

For a sequence, $p = \mathrm{atTop}$. Pointwise convergence lets the index depend on the point; uniform convergence asks for one index for all points of $s$. This is what makes a uniform limit of continuous maps continuous, by the theorem on uniform approximation of Chapter 7, Section 6. The first property is the $\varepsilon$ form in the theorem on uniform convergence below.

::: mathlib
`TendstoUniformlyOn` · `Mathlib.Topology.UniformSpace.UniformConvergence`

`TendstoUniformlyOn F f p s` is the definition for any uniform space as target. The order of the pair is `(f x, F n x)`. The form on the whole space is `TendstoUniformly`.

<?decl TendstoUniformlyOn?>
:::

### Theorems and proofs

**Theorem (Lipschitz and Hölder maps).** Let $f : X \to Y$ and $g : Y \to Z$.

1. The identity of $X$ is $1$-Lipschitz, and each constant map is $0$-Lipschitz.
2. If $f$ is $K_f$-Lipschitz and $g$ is $K_g$-Lipschitz, then $g \circ f$ is $K_g K_f$-Lipschitz.
3. The map $f$ is $K$-Lipschitz if and only if it is Hölder with constant $K$ and exponent $1$.
4. If $f$ is Hölder with constant $C$ and exponent $r > 0$, then $f$ is uniformly continuous: for each $\varepsilon > 0$ there is a $\delta > 0$ with $e(f(x), f(y)) < \varepsilon$ whenever $e(x, y) < \delta$. In particular, each Lipschitz map is uniformly continuous, and so it is continuous.
5. If $f$ is Hölder with constant $C_f$ and exponent $r_f$, and $g$ is Hölder with constant $C_g$ and exponent $r_g$, then $g \circ f$ is Hölder with constant $C_g C_f^{r_g}$ and exponent $r_g r_f$.

*Proof.* 1. For the identity, $e(x, y) \le 1 \cdot e(x, y)$. For a constant map $c$, $e(c, c) = 0 \le 0 \cdot e(x, y)$.

2. For $x, y \in X$, $e(g(f(x)), g(f(y))) \le K_g \, e(f(x), f(y)) \le K_g K_f \, e(x, y)$. The second step multiplies the inequality for $f$ by $K_g \ge 0$, and multiplication by a constant is monotone on $[0, \infty]$.

3. The conditions are the same, since $t^1 = t$ for each $t \in [0, \infty]$.

4. Let $\varepsilon > 0$. If $C = 0$, then $e(f(x), f(y)) = 0 < \varepsilon$ for all $x, y$, and any $\delta$ serves. Let $C > 0$, and let $\delta = (\varepsilon / C)^{1/r}$, a positive real number. If $e(x, y) < \delta$, then $e(x, y)$ is finite and $e(x, y)^r < \delta^r = \varepsilon / C$, since $t \mapsto t^r$ is strictly increasing on $[0, \infty)$ for $r > 0$. So $e(f(x), f(y)) \le C \, e(x, y)^r < \varepsilon$. This $\varepsilon$-$\delta$ condition is uniform continuity: the proof of the theorem on uniform continuity in a pseudometric space of Section 1 applies word for word to the sets $U_\varepsilon$ of the extended distance. Uniform continuity gives continuity, with the same $\delta$ at each point and the $\varepsilon$-$\delta$ form of continuity of Section 1. By part 3, a $K$-Lipschitz map is Hölder with exponent $1 > 0$.

5. For $x, y \in X$, $e(g(f(x)), g(f(y))) \le C_g \, e(f(x), f(y))^{r_g} \le C_g \, (C_f \, e(x, y)^{r_f})^{r_g} = C_g C_f^{r_g} \, e(x, y)^{r_f r_g}$. The second step uses that $t \mapsto t^{r_g}$ is monotone on $[0, \infty]$. The last step uses the rules $(ab)^{r} = a^r b^r$ and $(t^{a})^{b} = t^{ab}$ in $[0, \infty]$. $\square$

::: mathlib
`LipschitzWith.uniformContinuous` · `Mathlib.Topology.EMetricSpace.Lipschitz`

Part 4 for Lipschitz maps. Parts 1 and 2 are `LipschitzWith.id`, `LipschitzWith.const` and `LipschitzWith.comp`, part 3 is `holderWith_one` with the direction `LipschitzWith.holderWith`, part 4 for Hölder maps is `HolderWith.uniformContinuous` and `HolderWith.continuous`, with the hypothesis `0 < r`, and part 5 is `HolderWith.comp`.

<?decl LipschitzWith.uniformContinuous?>
:::

**Theorem (Uniform convergence in an extended pseudometric space).** Let $(F_i)_{i \in I}$ be maps $S \to Y$, $f : S \to Y$, $s \subseteq S$ and $p$ a filter on $I$. Then $(F_i)$ converges to $f$ uniformly on $s$ along $p$ if and only if for each $\varepsilon > 0$,
$$\{i \in I : e(f(x), F_i(x)) < \varepsilon \text{ for all } x \in s\} \in p.$$

*Proof.* Write $A_V = \{i : (f(x), F_i(x)) \in V \text{ for all } x \in s\}$ for a set $V \subseteq Y \times Y$. The condition of the theorem says $A_{U_\varepsilon} \in p$ for each $\varepsilon > 0$. Assume uniform convergence, and let $\varepsilon > 0$. The set $U_\varepsilon$ is an entourage, so $A_{U_\varepsilon} \in p$. Conversely, assume the condition, and let $V$ be an entourage. Then $V \supseteq U_\varepsilon$ for some $\varepsilon > 0$. If $V \supseteq W$, then $A_V \supseteq A_W$. So $A_V \supseteq A_{U_\varepsilon}$, and $A_V \in p$ since $p$ is a filter. $\square$

For a sequence and $p = \mathrm{atTop}$, the condition reads: for each $\varepsilon > 0$ there is an $N$ with $e(f(x), F_n(x)) < \varepsilon$ for all $n \ge N$ and all $x \in s$. This is the definition of uniform convergence of analysis.

::: mathlib
`EMetric.tendstoUniformlyOn_iff` · `Mathlib.Topology.EMetricSpace.Basic`

The theorem: `TendstoUniformlyOn F f p s ↔ ∀ ε > 0, ∀ᶠ n in p, ∀ x ∈ s, edist (f x) (F n x) < ε`. The basis of the uniform structure by the sets $U_\varepsilon$ is `uniformity_basis_edist`. The form with `dist` is `Metric.tendstoUniformlyOn_iff`, and the form on the whole space is `EMetric.tendstoUniformly_iff`.

<?decl EMetric.tendstoUniformlyOn_iff?>
:::

### Examples

**Example (Lipschitz maps on $\mathbb{R}$).** The map $x \mapsto 3x + 1$ is $3$-Lipschitz, since $|(3x + 1) - (3y + 1)| = 3|x - y|$, and $3$ is the smallest constant. The absolute value is $1$-Lipschitz, by the inequality $||x| - |y|| \le |x - y|$. The square is $2$-Lipschitz on $[0, 1]$: $|x^2 - y^2| = |x + y| \, |x - y| \le 2|x - y|$. The square is not Lipschitz on $\mathbb{R}$. For each $K$, the points $x = K$ and $y = K + 1$ give $|x^2 - y^2| = 2K + 1 > K \cdot 1$. This agrees with Section 1, where the square is shown to be not uniformly continuous.

**Example (Distance functions are Lipschitz).** Let $X$ be a pseudometric space and $z \in X$. The map $x \mapsto d(x, z)$ from $X$ to $\mathbb{R}$ is $1$-Lipschitz, since $|d(x, z) - d(y, z)| \le d(x, y)$ by the triangle inequality (Exercise 1 of Section 1). So it is uniformly continuous, by part 4 of the theorem. The same holds for the distance to a nonempty set $A$, $x \mapsto \inf_{a \in A} d(x, a)$: for each $a$, $d(x, a) \le d(x, y) + d(y, a)$, so the infimum over $a$ gives the bound in one direction, and the symmetric argument gives the other.

**Example (The square root is Hölder and not Lipschitz).** Let $x \ge y \ge 0$. Then $\sqrt{x} - \sqrt{y} \ge 0$ and $\sqrt{x} - \sqrt{y} \le \sqrt{x} + \sqrt{y}$. So $(\sqrt{x} - \sqrt{y})^2 \le (\sqrt{x} - \sqrt{y})(\sqrt{x} + \sqrt{y}) = x - y$, and $|\sqrt{x} - \sqrt{y}| \le |x - y|^{1/2}$. By symmetry the inequality holds for all $x, y \ge 0$. So the square root is Hölder with constant $1$ and exponent $1/2$. It is not Lipschitz: for $x > 0$ and $y = 0$, $|\sqrt{x} - \sqrt{0}| / |x - 0| = 1/\sqrt{x}$, and this ratio is larger than each $K$ for small $x$. By part 5 of the theorem, the map $x \mapsto \sqrt{|x|}$ on $\mathbb{R}$ is Hölder with constant $1 \cdot 1^{1/2} = 1$ and exponent $1/2 \cdot 1 = 1/2$, as the composite of the absolute value and the square root.

**Example (Uniform and non-uniform convergence).** Let $F_n(x) = x^n$ and $f = 0$. On $s = [0, 1/2]$, $|F_n(x) - 0| \le 2^{-n}$ for all $x \in s$. Given $\varepsilon > 0$, choose $N$ with $2^{-N} < \varepsilon$. Then $|F_n(x)| < \varepsilon$ for all $n \ge N$ and $x \in s$. By the theorem on uniform convergence, $F_n \to 0$ uniformly on $[0, 1/2]$. On $s = [0, 1)$, the convergence is pointwise and not uniform. Take $\varepsilon = 1/2$. For each $n$, the point $x_n = 2^{-1/n} \in [0, 1)$ gives $F_n(x_n) = 1/2$, so the set of the $n$ in the condition of the theorem is empty, and the empty set is not in $\mathrm{atTop}$.

**Counterexample (A pointwise limit that is not continuous).** This example is also in Chapter 7, Section 6. On $[0, 1]$, $x^n \to 0$ for $x < 1$ and $1^n = 1$. The limit $f$ with $f(x) = 0$ for $x < 1$ and $f(1) = 1$ is not continuous at $1$. Each $F_n$ is continuous, so the convergence on $[0, 1]$ is not uniform: a uniform limit of continuous maps is continuous, by Chapter 7, Section 6. This gives a second proof of the failure of uniform convergence on $[0, 1)$, since uniform convergence on $[0, 1)$ would give uniform convergence on $[0, 1]$, the point $1$ adding nothing.

### The library around it

The definitions are in `Mathlib.Topology.EMetricSpace.Lipschitz` and `Mathlib.Topology.MetricSpace.Holder`, and the $\varepsilon$ forms of uniform convergence are in `Mathlib.Topology.EMetricSpace.Basic`. Section 5 of this chapter is a guide to the larger library: Lipschitz maps on a set (`LipschitzOnWith`), antilipschitz and bilipschitz maps, the extension of Lipschitz real functions, the iterates of a contraction and the Hölder norm. Chapter 7 treats uniform convergence for each uniform space, with equicontinuity and the theorem of Dini.

The constants of `LipschitzWith` and `HolderWith` are in `ℝ≥0`, the nonnegative real numbers. This choice avoids a hypothesis `0 ≤ K` in each lemma, at the cost of a coercion to `ℝ` in the forms with `dist`. The extended distance takes values in `ℝ≥0∞`, so the definitions apply to extended metric spaces such as $[0, \infty]$ itself.

The reference table at the end of the section lists the declarations of the modules.

### Exercises

1. (A) Show that $f(x) = 1/x$ is $1$-Lipschitz on $[1, \infty)$ and not Lipschitz on $(0, 1]$.
2. (A) Let $f, g : \mathbb{R} \to \mathbb{R}$ be $K_f$-Lipschitz and $K_g$-Lipschitz. Show that $f + g$ is $(K_f + K_g)$-Lipschitz, and give an example where $f g$ is not Lipschitz.
3. (A) Show with the theorem on uniform convergence that $\sin(nx)/n \to 0$ uniformly on $\mathbb{R}$, and that $x/n \to 0$ pointwise and not uniformly on $\mathbb{R}$.
4. (B) Show that each Hölder map $f : \mathbb{R} \to \mathbb{R}$ with exponent $r > 1$ is constant. (Hint: bound $|f(x) - f(y)|$ by a sum over $n$ equal steps from $x$ to $y$.)
5. (B) Show that $x \mapsto x^{1/3}$ is Hölder on $[0, \infty)$ with constant $1$ and exponent $1/3$.
6. (B) Let $F_n : X \to Y$ be $K$-Lipschitz and assume $F_n(x) \to f(x)$ for each $x$, in a metric space $Y$. Show that $f$ is $K$-Lipschitz. So no uniformity is needed here.
7. (C) Let $X$ and $Y$ be metric spaces, and let $F_n : X \to Y$ be uniformly continuous maps that converge uniformly on $X$ to $f$. Show that $f$ is uniformly continuous.

### Notes and history

The Lipschitz condition carries the name of Rudolf Lipschitz. The Hölder condition carries the name of Otto Hölder. Both conditions are standard in the books of analysis, for example in the existence theorem for ordinary differential equations and in the theory of elliptic equations. Uniform convergence is the central notion of the theory of sequences of functions in the books of analysis.

### Reference

<?reference?>
