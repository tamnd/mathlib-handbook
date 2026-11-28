---
title: The metrization theorem of Urysohn
kind: theory
modules:
  - Mathlib.Topology.Metrizable.Urysohn
explains:
  E3: [TopologicalSpace.metrizableSpace_of_t3_secondCountable]
  E1: auto
families: []
requires: [V13.C01, V13.C03, V13.C04, V13.C05, V13.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The metrization theorem of Urysohn

### Overview

A metric space is regular, and it is Hausdorff. A separable metric space is also second countable. The metrization theorem of Urysohn gives a converse: a regular $T_0$ space with a countable basis has a metric that induces its topology. So for second countable spaces, metrizability is a pure separation property.

The proof builds the metric from continuous functions. The lemma of Urysohn of Section 1 gives many continuous functions $X \to [0, 1]$ on a normal space. A countable basis lets a countable family of them separate the points from the closed sets. A weighted sum of the differences of these functions is then a metric, and the topology of this metric is the topology of $X$.

This section states the theorem, proves it in full in three lemmas, and gives examples that show why each hypothesis is needed.

### Definitions

The section uses three notions from earlier chapters. A space is second countable if its topology has a countable basis (Chapter 1, Section 2). A space is regular if a point and a closed set that does not contain it have disjoint open neighbourhoods, and a $T_3$ space is a regular $T_0$ space (Chapter 4, Section 2). A space $X$ is metrizable if there is a metric $d$ on $X$ such that the open sets of $d$ are exactly the open sets of $X$ (Section 3 of this chapter).

The proof uses one more family. Let $\mathcal{B}$ be a basis of $X$. A pair $(U, V)$ of sets of $\mathcal{B}$ is a good pair if $\overline{U} \subseteq V$. If $\mathcal{B}$ is countable, then the set of good pairs is countable, since it is a subset of $\mathcal{B} \times \mathcal{B}$.

### Theorems and proofs

**Theorem (Metrization theorem of Urysohn).** Each second countable $T_3$ space is metrizable.

::: mathlib
`TopologicalSpace.metrizableSpace_of_t3_secondCountable` · `Mathlib.Topology.Metrizable.Urysohn`

An instance: `[T3Space X] [SecondCountableTopology X]` give `TopologicalSpace.MetrizableSpace X`. So a proof can choose a compatible metric on such a space with no extra work. Mathlib does not use a sum of weighted differences: it embeds the space in the Banach space of bounded real sequences, with the sup norm, by `TopologicalSpace.exists_embedding_l_infty`.

<?decl TopologicalSpace.metrizableSpace_of_t3_secondCountable?>
:::

The idea of the proof is this. Choose a countable basis and enumerate the good pairs. For each good pair, the lemma of Urysohn gives a continuous function that is $1$ on the small set and $0$ off the large set. Use the sequence of these functions as coordinates, and measure the distance of two points with weights $2^{-n}$. Lemma 1 shows that this is a metric. Lemma 2 shows that each ball of this metric is open in $X$. Lemma 3 shows that each open set of $X$ is a union of balls.

Fix the setting for the three lemmas. Let $X$ be a second countable $T_3$ space, and let $\mathcal{B}$ be a countable basis of $X$. If $X$ is empty, then the empty metric induces the topology, so suppose that $X$ is not empty.

First, a good pair exists near each point. Let $x \in W$ with $W$ open. Since $\mathcal{B}$ is a basis, there is $V \in \mathcal{B}$ with $x \in V \subseteq W$. Since $X$ is regular, $x$ has a closed neighbourhood $N \subseteq V$, by the theorem on regularity by closed neighbourhoods of Chapter 4, Section 2. Since $\mathcal{B}$ is a basis, there is $U \in \mathcal{B}$ with $x \in U \subseteq N$. Then $\overline{U} \subseteq N \subseteq V$, since $N$ is closed. So $(U, V)$ is a good pair with $x \in U$ and $V \subseteq W$. Call this fact $(\ast)$.

By $(\ast)$ and $X \ne \emptyset$, the set of good pairs is not empty. It is countable, so there is a sequence $(U_n, V_n)_{n \ge 0}$ whose terms are exactly the good pairs. (Repetitions are allowed.)

The space $X$ is regular and second countable, so it is normal, by the theorem on regular second countable spaces of Chapter 4, Section 2. For each $n$, the closed sets $\overline{U_n}$ and $X \setminus V_n$ are disjoint, since $\overline{U_n} \subseteq V_n$. By the lemma of Urysohn of Section 1, there is a continuous $f_n : X \to [0, 1]$ with $f_n = 0$ on $X \setminus V_n$ and $f_n = 1$ on $\overline{U_n}$. Define

$$d(x, y) = \sum_{n = 0}^{\infty} 2^{-n} \, |f_n(x) - f_n(y)|.$$

Each term is at most $2^{-n}$, so the series converges and $0 \le d(x, y) \le 2$.

**Lemma 1.** The function $d$ is a metric on $X$.

*Proof.* Each term of the series is symmetric in $x$ and $y$, and is $0$ for $x = y$. So $d(x, y) = d(y, x)$ and $d(x, x) = 0$. For each $n$, $|f_n(x) - f_n(z)| \le |f_n(x) - f_n(y)| + |f_n(y) - f_n(z)|$. Multiply by $2^{-n}$ and add over $n$. This gives $d(x, z) \le d(x, y) + d(y, z)$.

It remains to show that $x \ne y$ implies $d(x, y) > 0$. Let $x \ne y$. Since $X$ is $T_0$, there is an open set that contains one of the two points and not the other. Name the points so that $x \in W$ and $y \notin W$ for an open $W$. By $(\ast)$ there is a good pair $(U_n, V_n)$ with $x \in U_n$ and $V_n \subseteq W$. Then $f_n(x) = 1$, since $x \in \overline{U_n}$, and $f_n(y) = 0$, since $y \notin V_n$. So $d(x, y) \ge 2^{-n} > 0$. $\square$

**Lemma 2.** For each $x \in X$ and $r > 0$, the ball $B_d(x, r) = \{y : d(x, y) < r\}$ is open in $X$.

*Proof.* Fix $x$ and let $g(y) = d(x, y)$. Show that $g : X \to \mathbb{R}$ is continuous. For $N \ge 0$, let $g_N(y) = \sum_{n < N} 2^{-n} |f_n(x) - f_n(y)|$. Each $g_N$ is a finite sum of continuous functions, so it is continuous. For each $y$,

$$|g(y) - g_N(y)| = \sum_{n \ge N} 2^{-n} |f_n(x) - f_n(y)| \le \sum_{n \ge N} 2^{-n} = 2^{1 - N}.$$

The bound does not depend on $y$, so $g_N \to g$ uniformly on $X$. A uniform limit of continuous functions is continuous, by the theorem on uniform approximation of Chapter 7, Section 6. So $g$ is continuous, and $B_d(x, r) = g^{-1}((-\infty, r))$ is open in $X$. $\square$

**Lemma 3.** Let $W$ be open in $X$ and $x \in W$. There is $r > 0$ with $B_d(x, r) \subseteq W$.

*Proof.* By $(\ast)$ there is a good pair $(U_n, V_n)$ with $x \in U_n$ and $V_n \subseteq W$. Let $r = 2^{-n}$, and let $d(x, y) < r$. The $n$-th term of the series is at most the sum, so $2^{-n} |f_n(x) - f_n(y)| < 2^{-n}$, and $|f_n(x) - f_n(y)| < 1$. Since $f_n(x) = 1$, this gives $f_n(y) > 0$. Since $f_n = 0$ off $V_n$, the point $y$ is in $V_n$, so $y \in W$. $\square$

*Proof of the theorem.* By Lemma 1, $d$ is a metric. A set is open for $d$ if it contains a ball around each of its points. Let $W$ be open in $X$. By Lemma 3, $W$ contains a ball around each of its points, so $W$ is open for $d$. Conversely, let $W$ be open for $d$. Then $W$ is a union of balls $B_d(x, r)$, and each ball is open in $X$ by Lemma 2. So $W$ is open in $X$. The two topologies are equal, and $X$ is metrizable. $\square$

Each hypothesis is needed. Without $T_0$, Lemma 1 fails: $d$ is only a pseudometric. Without regularity, the good pairs do not reach each point, and $(\ast)$ fails. Without a countable basis, the sum has too many terms. The examples below show each case.

### Examples

**Example (The Hilbert cube).** Let $Q = [0, 1]^{\mathbb{N}}$ with the product topology. It is compact Hausdorff by the theorem of Tychonoff, so it is regular, and it is second countable: the products of finitely many open intervals with rational end points, times copies of $[0, 1]$, form a countable basis. So $Q$ is metrizable. Here the metric of the proof has a direct analogue, with the coordinates in place of the Urysohn functions: $d(x, y) = \sum_n 2^{-n} |x_n - y_n|$. The argument of Lemma 2 shows that the balls of this $d$ are open in the product topology. Conversely, a basic open set restricts only the coordinates $n < N$, and if $d(x, y) < 2^{-N} \delta$, then $|x_n - y_n| < \delta$ for each $n < N$. So the topology of $d$ is the product topology.

**Example (A subspace of the plane).** Let $X = \{(t, \sin(1/t)) : t > 0\} \cup (\{0\} \times [-1, 1])$, the closed topologist's sine curve in $\mathbb{R}^2$. The theorem is not needed here, since the metric of $\mathbb{R}^2$ restricts to $X$. It still gives a check: $X$ is a subspace of a second countable $T_3$ space, so it is second countable and $T_3$, and the theorem confirms that it is metrizable.

**Counterexample (No $T_0$).** Let $X = \{a, b\}$ with the indiscrete topology, with the open sets $\emptyset$ and $X$. It is second countable and regular, since the only closed sets are $\emptyset$ and $X$. It is not $T_0$. The pseudometric $d = 0$ induces its topology. No metric does: a metric has $d(a, b) > 0$, and then the ball $B_d(a, d(a, b))$ is $\{a\}$, which is not open. So the hypothesis $T_0$ is needed.

**Counterexample (No countable basis).** The Sorgenfrey line $\mathbb{R}_\ell$ of Chapter 1, Section 2 is regular and Hausdorff (Exercise 5). It is separable and not second countable, by Chapter 1, Section 2. It is not metrizable. Suppose that a metric $d$ induces its topology, and let $D$ be a countable dense set. The balls $B_d(q, 1/m)$ with $q \in D$ and $m \ge 1$ form a countable family. They form a basis: if $x \in W$ with $W$ open, take $m$ with $B_d(x, 2/m) \subseteq W$ and $q \in D$ with $d(x, q) < 1/m$, and then $x \in B_d(q, 1/m) \subseteq B_d(x, 2/m) \subseteq W$. So $\mathbb{R}_\ell$ would be second countable, which is false. So the theorem needs a countable basis, and separability is not enough.

### The library around it

The module `Mathlib.Topology.Metrizable.Urysohn` proves the theorem in two forms. The pseudometric form is `TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology`, an instance for each `RegularSpace` with `SecondCountableTopology`. The form of this section adds `T3Space`. Both forms go through an embedding into the space of bounded real sequences, `TopologicalSpace.exists_isInducing_l_infty` and `TopologicalSpace.exists_embedding_l_infty`. The coordinates of the embedding are Urysohn functions scaled by factors that tend to $0$, as in the weights $2^{-n}$ above. Normality comes from `NormalSpace.of_regularSpace_secondCountableTopology` of Chapter 4.

The classes `TopologicalSpace.MetrizableSpace` and `TopologicalSpace.PseudoMetrizableSpace`, and their closure properties, are in Section 3 of this chapter. The reference table at the end of the section lists the declarations of the module.

### Exercises

1. (A) Show that a $T_3$ space is Hausdorff. Use the $T_0$ axiom and regularity, as in the proof of Lemma 1.
2. (A) Show that the metric $d$ of the proof satisfies $d \le 2$, and that the metric $\min(d, 1)$ induces the same topology.
3. (B) Let $X$ be a compact Hausdorff space. Show that $X$ is metrizable if and only if $X$ is second countable. For one direction, show that a compact metric space is separable, and use the argument of the last counterexample.
4. (B) In the setting of the proof, show that the map $F : X \to [0, 1]^{\mathbb{N}}$, $F(x) = (f_n(x))_n$, is a homeomorphism onto its image. So each second countable $T_3$ space is a subspace of the Hilbert cube.
5. (B) Show that the Sorgenfrey line is regular. (A basic set $[a, b)$ is also closed.)
6. (B) Show that each subspace of a second countable $T_3$ space is second countable and $T_3$. Deduce from the theorem that each subspace of a separable metric space is metrizable, and compare with the direct proof by restriction of the metric.
7. (C) Let $X$ be a regular second countable space that is not $T_0$. Show that the function $d$ of the proof is a pseudometric that induces the topology of $X$. Find the steps of the proof that do not use $T_0$.

### Notes and history

The theorem is the metrization theorem of Urysohn. The textbooks prove it in two ways: by an embedding in the Hilbert cube, as in Exercise 4, or by a metric built from countably many Urysohn functions, as in this section. The general metrization theorems of Nagata and Smirnov, and of Bing, remove the countable basis and characterize all metrizable spaces: a space is metrizable if and only if it is regular, $T_0$ and has a basis that is a countable union of locally finite families. Standard references are Munkres, *Topology*, §34, and Kelley, *General topology*, Chapter 4.

### Reference

<?reference?>
