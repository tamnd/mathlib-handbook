---
title: Von Neumann bounded sets
kind: theory
modules:
  - Mathlib.Analysis.LocallyConvex.Bounded
explains:
  E3: [Bornology.IsVonNBounded, Bornology.isVonNBounded_iff_smul_tendsto_zero]
  E2: [Bornology.vonNBornology, Bornology.IsVonNBounded.of_topologicalSpace_le, Bornology.IsVonNBounded.image]
  E1: auto
lower:
  Bornology.vonNBornology: "the packaging of the bounded sets as a bornology, from four closure properties with short proofs"
  Bornology.IsVonNBounded.of_topologicalSpace_le: "a one line consequence of the definition, since a coarser topology has fewer neighborhoods of zero"
  Bornology.IsVonNBounded.image: "a short consequence of the continuity of a linear map at zero"
families: []
requires: [V07, V13, V14, V16.C01, V16.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Von Neumann bounded sets

### Overview

In a normed space, a set is bounded when it is in some ball. A topological vector space has no norm in general, but it has a notion of boundedness that uses only the neighborhoods of $0$: a set $S$ is bounded when each neighborhood $V$ of $0$ absorbs it, that is, $S \subseteq c V$ for all scalars $c$ of large norm. This is the boundedness of von Neumann. In a normed space it agrees with the boundedness of the norm, and in a space with a family of seminorms it states that each seminorm is bounded on $S$.

This section proves the first properties of bounded sets: they form a bornology, a coarser topology has more bounded sets, and a continuous linear map sends bounded sets to bounded sets. The main result describes the bounded sets by sequences: a set $S$ is bounded if and only if $\varepsilon_n x_n \to 0$ for each sequence $(x_n)$ in $S$, where $(\varepsilon_n)$ is one fixed sequence of nonzero scalars with limit $0$. This fact is the key step in the proof that a sequentially continuous linear map on a metrizable space is continuous.

Section 3 of this chapter lists the library around bounded sets, Montel spaces and spaces of operators. This section proves the main facts in full.

### Definitions

In this section, $\mathbb{K}$ is a nontrivially normed field and $E$ is a topological vector space over $\mathbb{K}$.

**Definition (absorption).** A set $V \subseteq E$ absorbs a set $S \subseteq E$ if there is $\rho > 0$ such that $S \subseteq c V$ for all scalars $c$ with $|c| \ge \rho$.

If $V$ absorbs $S$ and $V \subseteq W$, then $W$ absorbs $S$. If $V$ absorbs $S$ and $T \subseteq S$, then $V$ absorbs $T$. If $V$ absorbs $S$ and $T$, then it absorbs $S \cup T$, with the larger of the two values of $\rho$.

**Definition (von Neumann bounded set).** A set $S \subseteq E$ is bounded, in the sense of von Neumann, if each neighborhood of $0$ absorbs $S$.

By the first remark above, it is enough to check the condition for the sets of one basis of neighborhoods of $0$. By Section 6 of this chapter, the balanced neighborhoods of $0$ form such a basis, so $S$ is bounded if and only if each balanced neighborhood of $0$ absorbs it.

::: mathlib
`Bornology.IsVonNBounded` · `Mathlib.Analysis.LocallyConvex.Bounded`

The predicate `Bornology.IsVonNBounded 𝕜 s` is defined for a seminormed ring `𝕜` acting on `E`, as `∀ ⦃V⦄, V ∈ 𝓝 0 → Absorbs 𝕜 V s`, and `Bornology.isVonNBounded_iff` gives this form. The predicate `Absorbs 𝕜 V s` states that `s ⊆ c • V` for all `c` in the filter of sets of large norm, and `absorbs_iff_norm` gives the form with a bound $\rho$. The lemma `Filter.HasBasis.isVonNBounded_iff` reduces the condition to a basis of neighborhoods.

<?decl Bornology.IsVonNBounded?>
:::

**Definition (bornology).** A bornology on a set $X$ is a family $\mathcal{B}$ of subsets of $X$ that contains each singleton, contains each subset of each of its sets, and contains the union of two of its sets. The sets of $\mathcal{B}$ are the bounded sets of the bornology.

The bounded sets of a metric space form a bornology. The proposition below shows that the von Neumann bounded sets form one too.

### Theorems and proofs

**Proposition (bornology of bounded sets).** The empty set and each singleton are bounded. A subset of a bounded set is bounded, and the union of two bounded sets is bounded. So the von Neumann bounded sets of $E$ form a bornology.

*Proof.* Let $V$ be a neighborhood of $0$. The empty set is in $c V$ for each $c$. For a singleton $\{x\}$, the map $a \mapsto a x$ is continuous and sends $0$ to $0$, so there is $\delta > 0$ with $a x \in V$ for $|a| < \delta$. For $|c| > 1 / \delta$, the scalar $c^{-1}$ has norm less than $\delta$, so $c^{-1} x \in V$ and $x \in c V$. The claims on subsets and unions are the remarks after the definition of absorption, applied to each neighborhood $V$. $\square$

::: mathlib
`Bornology.vonNBornology` · `Mathlib.Analysis.LocallyConvex.Bounded`

The bornology `Bornology.vonNBornology 𝕜 E` is built with `Bornology.ofBounded` from `Bornology.isVonNBounded_empty`, `Bornology.IsVonNBounded.subset`, `Bornology.IsVonNBounded.union` and `Bornology.isVonNBounded_singleton`. It is not an instance, so that it does not conflict with the bornology of a metric on a normed space. The lemma `Bornology.isBounded_iff_isVonNBounded` states that its bounded sets are the von Neumann bounded sets.

<?decl Bornology.vonNBornology?>
:::

**Proposition (coarser topologies).** Let $\tau$ and $\tau'$ be two topologies on $E$ such that $\tau'$ is coarser than $\tau$. If $S$ is bounded for $\tau$, then $S$ is bounded for $\tau'$.

*Proof.* Each neighborhood of $0$ for $\tau'$ is a neighborhood of $0$ for $\tau$, so it absorbs $S$. $\square$

So a set that is bounded for the norm of a normed space is bounded for the weak topology of Section 4.

::: mathlib
`Bornology.IsVonNBounded.of_topologicalSpace_le` · `Mathlib.Analysis.LocallyConvex.Bounded`

In the order of Mathlib on topologies, `t ≤ t'` states that `t` is finer than `t'`: it has more open sets. The statement takes `t ≤ t'` and a set bounded for `t`, and gives that the set is bounded for `t'`.

<?decl Bornology.IsVonNBounded.of_topologicalSpace_le?>
:::

**Proposition (images).** Let $F$ be a topological vector space over $\mathbb{K}$ and $f : E \to F$ a continuous linear map. If $S \subseteq E$ is bounded, then $f(S)$ is bounded.

*Proof.* Let $W$ be a neighborhood of $0$ in $F$. Since $f$ is continuous and $f(0) = 0$, the set $f^{-1}(W)$ is a neighborhood of $0$ in $E$. So there is $\rho$ with $S \subseteq c f^{-1}(W)$ for $|c| \ge \rho$. For such $c$, each $x \in S$ is $c y$ with $f(y) \in W$, so $f(x) = c f(y) \in c W$. So $f(S) \subseteq c W$. $\square$

::: mathlib
`Bornology.IsVonNBounded.image` · `Mathlib.Analysis.LocallyConvex.Bounded`

The statement is for a continuous semilinear map `f : E →SL[σ] F` along a ring homomorphism `σ` that is surjective and preserves the norm. Then $f(c y) = \sigma(c) f(y)$ and $|\sigma(c)| = |c|$, so the proof above applies with $\sigma(c)$ in place of $c$.

<?decl Bornology.IsVonNBounded.image?>
:::

**Theorem (bounded sets and sequences).** Let $(\varepsilon_n)$ be a sequence of nonzero scalars with $\varepsilon_n \to 0$. A set $S \subseteq E$ is bounded if and only if $\varepsilon_n x_n \to 0$ for each sequence $(x_n)$ of points of $S$.

*Proof.* Assume that $S$ is bounded, and let $(x_n)$ be a sequence in $S$ and $V$ a neighborhood of $0$. There is $\rho$ with $S \subseteq c V$ for $|c| \ge \rho$. Since $\varepsilon_n \to 0$, there is $N$ with $|\varepsilon_n^{-1}| \ge \rho$ for $n \ge N$. For such $n$, $x_n \in \varepsilon_n^{-1} V$, so $\varepsilon_n x_n \in V$. So $\varepsilon_n x_n \to 0$.

Conversely, assume that $S$ is not bounded. By the remark after the definition, there is a balanced neighborhood $V$ of $0$ that does not absorb $S$. So for each $\rho > 0$ there is a scalar $c$ with $|c| \ge \rho$, and $S$ is not a subset of $c V$. For each $n$, apply this with $\rho = |\varepsilon_n|^{-1}$: there are $c_n$ with $|c_n| \ge |\varepsilon_n|^{-1}$ and $x_n \in S$ with $x_n \notin c_n V$. Then $\varepsilon_n x_n \notin V$. Indeed, if $\varepsilon_n x_n \in V$, then
$$x_n \in \varepsilon_n^{-1} V = c_n \big( (c_n \varepsilon_n)^{-1} V \big) \subseteq c_n V,$$
since $|(c_n \varepsilon_n)^{-1}| \le 1$ and $V$ is balanced. So the sequence $(x_n)$ of points of $S$ has $\varepsilon_n x_n \notin V$ for all $n$, and $\varepsilon_n x_n$ does not tend to $0$. $\square$

The first half needs only $\varepsilon_n \to 0$. The second half uses the balanced neighborhoods of Section 6, and so the continuity of the scalar multiplication. With $\varepsilon_n = 1 / n$: a set $S$ is bounded if and only if $x_n / n \to 0$ for each sequence $(x_n)$ in $S$. So the bounded sets depend only on the convergent sequences of $E$. For this reason a linear map that sends convergent sequences to convergent sequences sends bounded sets to bounded sets, and on a metrizable space such a map is continuous by `LinearMap.continuous_of_locally_bounded`.

::: mathlib
`Bornology.isVonNBounded_iff_smul_tendsto_zero` · `Mathlib.Analysis.LocallyConvex.Bounded`

The statement uses a family `ε : ι → 𝕜` along a filter `l` that is not trivial, with `Tendsto ε l (𝓝[≠] 0)`, the filter of punctured neighborhoods of $0$. It gives `IsVonNBounded 𝕜 S ↔ ∀ x : ι → E, (∀ n, x n ∈ S) → Tendsto (ε • x) l (𝓝 0)`. The two halves are `Bornology.IsVonNBounded.smul_tendsto_zero`, which needs only `Tendsto ε l (𝓝 0)`, and `Bornology.isVonNBounded_of_smul_tendsto_zero`. The proof of the second half in the library uses `nhds_basis_balanced`, as above.

<?decl Bornology.isVonNBounded_iff_smul_tendsto_zero?>
:::

### Examples

**Example (normed spaces).** In a normed space, a set is von Neumann bounded if and only if it is in some ball $\{x \mid \|x\| \le R\}$. If $S$ is in this ball and $V$ contains the ball of radius $r > 0$ at $0$, then $S \subseteq c V$ for $|c| \ge R / r$. Conversely, if the unit ball absorbs $S$, then $S \subseteq c \cdot \{x \mid \|x\| < 1\}$ for some $c$, and this is the ball of radius $|c|$. The library states this as `NormedSpace.isVonNBounded_iff`.

**Example (families of seminorms).** Let the topology of $E$ be given by a family $(p_i)_{i \in I}$, as in Section 7. A set $S$ is bounded if and only if each $p_i$ is bounded on $S$. The basis sets $B_{p_s}(0, r)$ are a basis at $0$, and $c B_{p_s}(0, r) = B_{p_s}(0, |c| r)$ for $c \ne 0$. So $B_{p_s}(0, r)$ absorbs $S$ if and only if $p_s$ is bounded on $S$, and $p_s = \max_{i \in s} p_i$ is bounded on $S$ if and only if each $p_i$ with $i \in s$ is. The library states this as `WithSeminorms.isVonNBounded_iff_seminorm_bounded`.

**Example (continuous functions).** On $C(\mathbb{R})$ with the seminorms $p_n(f) = \sup_{|t| \le n} |f(t)|$, a set of functions is bounded if and only if it is uniformly bounded on each interval $[-n, n]$. The set of the functions $t \mapsto \sin(k t)$, $k \in \mathbb{N}$, is bounded. The set of the functions $f_k(t) = k t$ is not. The theorem shows this too: with $\varepsilon_k = 1 / k$, the sequence $\varepsilon_k f_k$ is the constant function $t \mapsto t$, which does not tend to $0$.

**Example (lines).** If $E$ is Hausdorff and $x \ne 0$, then the line $\{a x \mid a \in \mathbb{K}\}$ is not bounded. Let $V$ be a neighborhood of $0$ with $x \notin V$. The points $x_n = \varepsilon_n^{-1} x$ are on the line, and $\varepsilon_n x_n = x \notin V$ for all $n$. So the theorem shows that the line is not bounded.

### The library around it

Section 3 of this chapter lists the library around bounded sets. Some lemmas of the module that complete this section:

- `Bornology.IsVonNBounded.add`: the sum of two bounded sets is bounded.
- `Bornology.IsVonNBounded.closure`: the closure of a bounded set is bounded, in a regular space.
- `IsCompact.isVonNBounded` and `TotallyBounded.isVonNBounded`: compact sets and totally bounded sets are bounded.
- `Filter.Tendsto.isVonNBounded_range`: the range of a convergent sequence is bounded.
- `Bornology.isVonNBounded_iff_tendsto_smallSets_nhds`: a set $S$ is bounded if and only if $c S \to 0$ as $c \to 0$, in the sense of the filter of small sets.

### Exercises

1. (A) Show that each finite set is bounded, from the proposition on the bornology.
2. (A) Show that the sum of two bounded sets is bounded. Use a neighborhood $W$ of $0$ with $W + W \subseteq V$.
3. (B) Show that a compact set is bounded. For a balanced neighborhood $V$ of $0$, cover the set by the open sets $n U$, $n \ge 1$, where $U$ is the interior of $V$.
4. (B) Show that the range of a convergent sequence is bounded, with the theorem on sequences and $\varepsilon_n = 1 / n$.
5. (B) Let $E$ be a real locally convex space in which some neighborhood of $0$ is bounded. Show that one seminorm gives the topology of $E$. Use the gauge of a convex balanced bounded neighborhood of $0$.
6. (C) Let $E$ be the space of all sequences of real numbers, with the product topology. Show that $S$ is bounded if and only if each coordinate is bounded on $S$, and that no neighborhood of $0$ is bounded.

### Notes and history

The bounded sets of this section carry the name of von Neumann. The condition with absorption replaces the balls of a norm. The bounded sets lead to the bornological spaces, in which each linear map that sends bounded sets to bounded sets is continuous, and to the strong topologies on spaces of operators of Section 3.

### Reference

<?reference?>
