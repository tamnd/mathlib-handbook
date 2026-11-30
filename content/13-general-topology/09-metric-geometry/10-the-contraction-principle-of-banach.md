---
title: The contraction principle of Banach
kind: theory
modules:
  - Mathlib.Topology.MetricSpace.Contracting
explains:
  E3: [ContractingWith.exists_fixedPoint]
  E2: [ContractingWith.fixedPoint, ContractingWith.efixedPoint]
  E1: auto
lower:
  ContractingWith.fixedPoint: "a choice of the point that ContractingWith.exists_fixedPoint gives, with no content beyond the theorem"
  ContractingWith.efixedPoint: "the extended metric form of ContractingWith.fixedPoint, a choice of the point of the theorem for one start point"
families: []
requires: [V04, V13.C01, V13.C02, V13.C03, V13.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The contraction principle of Banach

### Overview

Many equations have the form $x = f(x)$: a solution is a fixed point of $f$. The contraction principle of Banach gives a fixed point for a large class of maps. If $f$ shrinks all distances by a fixed factor $K < 1$, and the space is complete, then $f$ has exactly one fixed point. The proof is constructive: start at any point and apply $f$ again and again. The iterates converge to the fixed point, and the error after $n$ steps is at most a constant times $K^n$.

The theorem is the base of many existence results of analysis, such as the inverse function theorem and the theorem of Picard and Lindelöf on differential equations. Later volumes use it in this way. Section 8 of this chapter describes the library around contracting maps. This section proves the theorem in full, in the form of the library, and shows why each hypothesis is needed.

The library states the theorem for extended metric spaces, where the distance can be $\infty$. This form costs one extra hypothesis: the start point $x$ must have $d(x, f(x)) < \infty$.

### Definitions

Let $X$ be an extended metric space, with distance $d$ and values in $[0, \infty]$.

**Definition (Contraction).** Let $K \ge 0$ be real. A map $f : X \to X$ is $K$-Lipschitz if $d(f(x), f(y)) \le K \, d(x, y)$ for all $x, y \in X$. It is a contraction with constant $K$ if it is $K$-Lipschitz and $K < 1$. A point $p$ is a fixed point of $f$ if $f(p) = p$.

A $K$-Lipschitz map is continuous: if $d(x, y) < \varepsilon / (K + 1)$, then $d(f(x), f(y)) < \varepsilon$. The composite of a $K$-Lipschitz map and an $L$-Lipschitz map is $KL$-Lipschitz, so each iterate $f^n$ of a contraction is $K^n$-Lipschitz. The constant $K$ must be the same for all pairs of points. A map with $d(f(x), f(y)) < d(x, y)$ for all $x \ne y$ is not always a contraction, and the counterexamples below show that the theorem fails for such maps.

::: mathlib
`ContractingWith` · `Mathlib.Topology.MetricSpace.Contracting`

The predicate `ContractingWith K f`, for `K : ℝ≥0` and an `EMetricSpace`, is the conjunction of `K < 1` and `LipschitzWith K f`. The lemma `ContractingWith.toLipschitzWith` gives the second part. A fixed point is `Function.IsFixedPt f y`, which unfolds to `f y = y`.

<?decl ContractingWith?>
:::

### Theorems and proofs

**Theorem (Contraction principle of Banach).** Let $X$ be a complete extended metric space, let $f : X \to X$ be a contraction with constant $K$, and let $x \in X$ with $d(x, f(x)) < \infty$. There is a fixed point $y$ of $f$ such that $f^n(x) \to y$ as $n \to \infty$, and

$$d(f^n(x), y) \le \frac{d(x, f(x)) \, K^n}{1 - K} \quad \text{for all } n \ge 0.$$

::: mathlib
`ContractingWith.exists_fixedPoint` · `Mathlib.Topology.MetricSpace.Contracting`

The theorem as stated, with `[CompleteSpace α]`, the hypothesis `edist x (f x) ≠ ⊤`, and the conclusion `∃ y, Function.IsFixedPt f y ∧ Tendsto (fun n ↦ f^[n] x) atTop (𝓝 y) ∧ ∀ n, edist (f^[n] x) y ≤ edist x (f x) * K ^ n / (1 - K)`. In a metric space with `Nonempty α`, the definition `ContractingWith.fixedPoint` chooses the fixed point.

<?decl ContractingWith.exists_fixedPoint?>
:::

The idea of the proof is this. One step moves $x$ by $c = d(x, f(x))$. The next step moves it by at most $Kc$, the step after by at most $K^2 c$, and so on. The total length of all the steps is at most $c(1 + K + K^2 + \cdots) = c/(1 - K)$, a finite number. So the iterates form a Cauchy sequence, and completeness gives a limit. Continuity of $f$ makes the limit a fixed point. Write $x_n = f^n(x)$ and $c = d(x, f(x)) < \infty$.

**Lemma 1 (Size of the steps).** $d(x_n, x_{n+1}) \le K^n c$ for all $n \ge 0$.

*Proof.* By induction on $n$. For $n = 0$ the claim is $d(x, f(x)) \le c$, true by definition. Suppose the claim holds for $n$. Since $x_{n+1} = f(x_n)$ and $x_{n+2} = f(x_{n+1})$, and $f$ is $K$-Lipschitz, $d(x_{n+1}, x_{n+2}) \le K \, d(x_n, x_{n+1}) \le K \cdot K^n c = K^{n+1} c$. $\square$

**Lemma 2 (Cauchy bound).** $d(x_n, x_m) \le K^n c / (1 - K)$ for all $n \le m$.

*Proof.* By the triangle inequality and Lemma 1,

$$d(x_n, x_m) \le \sum_{k = n}^{m - 1} d(x_k, x_{k+1}) \le \sum_{k = n}^{m - 1} K^k c \le K^n c \sum_{j = 0}^{\infty} K^j = \frac{K^n c}{1 - K}.$$

The geometric series converges since $0 \le K < 1$. $\square$

**Lemma 3 (Convergence).** The sequence $(x_n)$ converges to a point $y \in X$, and $d(x_n, y) \le K^n c / (1 - K)$ for all $n$.

*Proof.* Let $\varepsilon > 0$. Since $c < \infty$ and $K^n \to 0$, there is $N$ with $K^N c / (1 - K) < \varepsilon$. For $N \le n \le m$, Lemma 2 gives $d(x_n, x_m) \le K^n c/(1 - K) \le K^N c / (1 - K) < \varepsilon$. So $(x_n)$ is a Cauchy sequence. The space is complete, so $(x_n)$ converges to some $y$ (Chapter 7, Section 1). Fix $n$. For each $m \ge n$, $d(x_n, y) \le d(x_n, x_m) + d(x_m, y) \le K^n c / (1 - K) + d(x_m, y)$. Let $m \to \infty$. Then $d(x_m, y) \to 0$, and the bound follows. $\square$

*Proof of the theorem.* Let $y$ be the limit of Lemma 3. The map $f$ is Lipschitz, so it is continuous, and $f(x_n) \to f(y)$. But $f(x_n) = x_{n+1}$, and $x_{n+1} \to y$. Limits in an extended metric space are unique, since such a space is Hausdorff. So $f(y) = y$. The convergence and the bound are Lemma 3. $\square$

The theorem gives one fixed point for each start point. The next theorem says that there are no others nearby.

**Theorem (Uniqueness of the fixed point).** Let $f$ be a contraction with constant $K$ on an extended metric space $X$. If $p$ and $q$ are fixed points of $f$ with $d(p, q) < \infty$, then $p = q$. In particular, on a complete metric space a contraction has exactly one fixed point, if the space is not empty.

*Proof.* Since $f(p) = p$ and $f(q) = q$, $d(p, q) = d(f(p), f(q)) \le K \, d(p, q)$. So $(1 - K) \, d(p, q) \le 0$, since $d(p, q)$ is finite. Since $1 - K > 0$, $d(p, q) = 0$, and $p = q$. In a metric space all distances are finite. The space is not empty, so the first theorem, applied at any point, gives a fixed point. Each other fixed point equals it, by the first part. $\square$

::: mathlib
`ContractingWith.fixedPoint_unique` · `Mathlib.Topology.MetricSpace.Contracting`

The metric form: each fixed point equals `ContractingWith.fixedPoint f hf`. The extended form is `ContractingWith.efixedPoint_eq_of_edist_lt_top`.

<?decl ContractingWith.fixedPoint_unique?>
:::

**Definition (The fixed point of a contraction).** Let $f$ be a contraction on a complete metric space $X \ne \emptyset$. The fixed point of $f$ is the unique point $p$ with $f(p) = p$. On a complete extended metric space, let $x$ satisfy $d(x, f(x)) < \infty$. The fixed point of $f$ at $x$ is the unique fixed point $y$ with $d(x, y) < \infty$.

*Proof that the definitions make sense.* In the metric case, the first theorem gives a fixed point and the second theorem gives uniqueness. In the extended case, the point $y$ of the first theorem satisfies $d(x, y) \le d(x, f(x)) / (1 - K) < \infty$ by the bound with $n = 0$. If $y'$ is another fixed point with $d(x, y') < \infty$, then $d(y, y') \le d(y, x) + d(x, y') < \infty$, and the uniqueness theorem gives $y = y'$. $\square$

- `ContractingWith.fixedPoint`: the fixed point, for `[Nonempty α] [CompleteSpace α]` on a `MetricSpace`, with `ContractingWith.fixedPoint_isFixedPt`.
- `ContractingWith.efixedPoint`: the fixed point at `x`, with the hypothesis `edist x (f x) ≠ ⊤`, defined by choice from `ContractingWith.exists_fixedPoint`.

Each hypothesis is needed. Without completeness the iterates can converge to a point outside the space. Without the uniform constant $K < 1$, the steps need not shrink fast enough. Without $d(x, f(x)) < \infty$, Lemma 2 gives no information. The counterexamples below show the first two cases, and Exercise 6 shows the third.

### Examples

**Example (An affine map).** Let $f(x) = x/2 + 1$ on $\mathbb{R}$. Then $|f(x) - f(y)| = |x - y| / 2$, so $f$ is a contraction with $K = 1/2$, and $\mathbb{R}$ is complete (Chapter 7, Section 1). The fixed point solves $y = y/2 + 1$, so $y = 2$. Start at $x = 0$. The iterates are $0, 1, 3/2, 7/4, \dots$, with $x_n = 2 - 2^{1-n}$. Here $c = d(0, f(0)) = 1$, and the bound of the theorem is $d(x_n, 2) \le 1 \cdot 2^{-n} / (1/2) = 2^{1-n}$. In this case the bound is an equality.

**Example (The square root of $2$).** Let $X = [1, 2]$, a closed subset of $\mathbb{R}$, so it is complete. Let $f(x) = x/2 + 1/x$. For $x \in [1, 2]$, the inequality of the arithmetic and geometric means gives $f(x) \ge 2 \sqrt{x/2 \cdot 1/x} = \sqrt{2} \ge 1$. Also $f(x) - 3/2 = (x - 1)(x - 2)/(2x) \le 0$, so $f(x) \le 3/2 \le 2$. So $f(X) \subseteq X$. For $x, y \in [1, 2]$,

$$f(x) - f(y) = (x - y) \Big( \frac{1}{2} - \frac{1}{xy} \Big),$$

and $xy \in [1, 4]$ gives $\frac12 - \frac{1}{xy} \in [-\frac12, \frac14]$. So $|f(x) - f(y)| \le \frac12 |x - y|$, and $f$ is a contraction with $K = 1/2$. Its fixed point solves $y = y/2 + 1/y$, so $y^2 = 2$ and $y = \sqrt{2}$. Start at $x = 1$: the iterates are $1, 3/2, 17/12, 577/408, \dots$, and the theorem gives $|x_n - \sqrt{2}| \le \frac12 \cdot 2^{-n} / \frac12 = 2^{-n}$. (The true error falls much faster: this is the method of Newton.)

**Counterexample (Completeness is needed).** Let $X = (0, 1]$ with the distance of $\mathbb{R}$, and $f(x) = x/2$. Then $f(X) \subseteq X$, and $f$ is a contraction with $K = 1/2$. A fixed point would solve $y = y/2$, so $y = 0$, which is not in $X$. The iterates $2^{-n}$ form a Cauchy sequence with no limit in $X$.

**Counterexample (A uniform constant is needed).** Let $X = [1, \infty)$, a closed subset of $\mathbb{R}$, so it is complete. Let $f(x) = x + 1/x$. For $1 \le x < y$, $f(y) - f(x) = (y - x)(1 - \frac{1}{xy})$, and $0 \le 1 - \frac{1}{xy} < 1$. So $|f(x) - f(y)| < |x - y|$ for all $x \ne y$. But $f(x) > x$ for all $x$, so $f$ has no fixed point. The factor $1 - \frac{1}{xy}$ tends to $1$ as $x, y \to \infty$, so no constant $K < 1$ works.

### The library around it

The module `Mathlib.Topology.MetricSpace.Contracting` contains the whole theory. In a metric space the chosen fixed point is `ContractingWith.fixedPoint f hf`, with `ContractingWith.fixedPoint_isFixedPt`, `ContractingWith.tendsto_iterate_fixedPoint` for each start point, and the bound `ContractingWith.dist_fixedPoint_le`: $d(x, p) \le d(x, f(x)) / (1 - K)$. In an extended metric space, `ContractingWith.efixedPoint` chooses the fixed point for a start point at finite distance from its image, with `ContractingWith.efixedPoint_isFixedPt` and `ContractingWith.edist_efixedPoint_le`. The primed form `ContractingWith.exists_fixedPoint'` needs only a complete subset $s$ with $f(s) \subseteq s$ on which $f$ contracts, as in the example of the square root.

Section 8 of this chapter lists the other bounds of the module: the a priori and a posteriori estimates, and the continuity of the fixed point in the map.

The reference table at the end of the section lists the declarations of the module.

### Exercises

1. (A) Show that $f(x) = \cos x$ maps $[0, 1]$ into itself and is a contraction there with $K = \sin 1$. (Use the mean value theorem.) Deduce that $\cos y = y$ has exactly one solution in $[0, 1]$.
2. (A) Let $f$ be a contraction with constant $K$ on a complete metric space, with fixed point $p$. Show that $d(x, p) \le d(x, f(x)) / (1 - K)$ for each $x$.
3. (B) Let $X$ be a complete metric space and $f : X \to X$ a map such that some iterate $f^m$ is a contraction. Show that $f$ has exactly one fixed point. (Apply the theorem to $f^m$, and show that $f$ maps the fixed point of $f^m$ to a fixed point of $f^m$.)
4. (B) Let $X$ be a compact metric space and $f : X \to X$ a map with $d(f(x), f(y)) < d(x, y)$ for all $x \ne y$. Show that $f$ has exactly one fixed point. (Minimize the continuous function $x \mapsto d(x, f(x))$.) Compare with the second counterexample.
5. (B) Let $a \in \mathbb{R}$ with $|a| < 1$ and $b \in \mathbb{R}^2$. Show that the map $x \mapsto a x + b$ on $\mathbb{R}^2$ is a contraction, and compute its fixed point.
6. (B) On $X = \mathbb{R} \times \{0, 1\}$, let $d((s, i), (t, j)) = |s - t|$ if $i = j$, and $\infty$ if $i \ne j$. Show that $d$ is a complete extended metric. Show that $f(s, i) = (s/2, i)$ is a contraction with two fixed points. Which hypothesis of the uniqueness theorem fails?
7. (C) Let $f$ be a contraction with constant $K$ on a complete metric space, and let $g$ be another map with $d(f(z), g(z)) \le C$ for all $z$. Show that each fixed point $q$ of $g$ has $d(q, p) \le C / (1 - K)$, where $p$ is the fixed point of $f$.

### Notes and history

The theorem is the contraction principle of Banach, or the fixed point theorem of Banach. The method of successive approximations behind it is older, and it is the method of Picard for differential equations. Standard references are Rudin, *Principles of mathematical analysis*, Chapter 9, and Kolmogorov and Fomin, *Introductory real analysis*, §8.

### Reference

<?reference?>
