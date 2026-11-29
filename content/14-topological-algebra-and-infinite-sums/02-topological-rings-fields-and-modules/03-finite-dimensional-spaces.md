---
title: Finite-dimensional topological vector spaces
kind: theory
modules:
  - Mathlib.Topology.Algebra.Module.FiniteDimension
  - Mathlib.Topology.Algebra.Module.ModuleTopology
  - Mathlib.Topology.Instances.RealVectorSpace
explains:
  E3: [LinearMap.continuous_of_finiteDimensional, FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq, LinearMap.continuous_iff_isClosed_ker, LinearEquiv.toContinuousLinearEquiv, Submodule.isComplete_of_finiteDimensional]
  E2: [unique_topology_of_t2, Submodule.isClosed_of_finiteDimensional, FiniteDimensional.completeSpace, LinearMap.toContinuousLinearMap, continuous_equivFun_basis, LinearMap.continuous_of_isClosed_ker, LinearMap.continuous_of_ne_zero_on_open, FiniteDimensional.of_locallyCompactSpace, isModuleTopologyOfFiniteDimensional, IsModuleTopology, moduleTopology, IsModuleTopology.continuous_of_linearMap, map_real_smul, AddMonoidHom.toRealLinearMap]
  E1: auto
families: []
requires: [V07, V13.C02, V13.C04, V13.C07, V14.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Finite-dimensional topological vector spaces

### Overview

On $\mathbb{R}^n$ all norms are equivalent. This section proves a stronger statement: a finite-dimensional vector space $E$ over a complete nontrivially normed field $\Bbbk$ has only one Hausdorff topology that makes it a topological vector space. So each linear map out of $E$ is continuous, each finite-dimensional subspace of a Hausdorff topological vector space is closed, two such spaces of the same dimension are isomorphic as topological vector spaces, each linear bijection between them is a homeomorphism, and each finite-dimensional subspace is complete for a compatible uniform structure. The proof is an induction on the dimension, through the criterion that a linear functional is continuous if and only if its kernel is closed. Two counterexamples show that the Hausdorff property and the completeness of $\Bbbk$ are both needed.

Throughout, $\Bbbk$ is a nontrivially normed field: a field with an absolute value $|\cdot|$ for which some $c \in \Bbbk$ has $0 < |c| \ne 1$. Then $|c^n|$ or $|c^{-n}|$ tends to $0$, so $\Bbbk$ has nonzero elements of arbitrarily small absolute value. The fields $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$ and $\mathbb{Q}_p$ are examples, and the first two and the last are complete.

### Definitions

**Definition (Balanced set).** A subset $V$ of a vector space over $\Bbbk$ is balanced if $aV \subseteq V$ for each $a \in \Bbbk$ with $|a| \le 1$.

**Definition (Finite-dimensional topological vector space).** A finite-dimensional topological vector space over $\Bbbk$ is a topological vector space $E$ over $\Bbbk$, in the sense of Section 2, whose dimension $\dim_\Bbbk E$ is finite.

**Definition (The continuous form of a linear equivalence).** Let $\Bbbk$ be complete, and let $E$ and $F$ be Hausdorff topological vector spaces over $\Bbbk$, with $E$ finite-dimensional. For a linear bijection $e : E \to F$, the continuous form of $e$ is the continuous linear equivalence with the same map $e$. It exists because $e$ and $e^{-1}$ are continuous, by the proposition on linear bijections below.

In linear algebra a linear bijection is often given by a formula, for example by a basis. The definition says that in finite dimension such a bijection is at once an isomorphism of topological vector spaces, with no estimate to check. The map of the continuous form is $e$ and its inverse is $e^{-1}$, so it adds no new data, only the two proofs of continuity.

::: mathlib
`LinearEquiv.toContinuousLinearEquiv` · `Mathlib.Topology.Algebra.Module.FiniteDimension`

For `e : E ≃ₗ[𝕜] F` it gives `E ≃L[𝕜] F`, under `[CompleteSpace 𝕜] [T2Space E] [T2Space F] [FiniteDimensional 𝕜 E]` and the classes `IsTopologicalAddGroup` and `ContinuousSMul 𝕜` on both sides. Only `E` needs the instance `FiniteDimensional`, since $F$ is the image of $E$. The lemma `LinearEquiv.coe_toContinuousLinearEquiv` says that the map is `e`.

<?decl LinearEquiv.toContinuousLinearEquiv?>
:::

### Theorems and proofs

**Lemma (Balanced neighbourhoods).** In a topological vector space over $\Bbbk$, each neighbourhood $W$ of $0$ contains a balanced neighbourhood of $0$.

*Proof.* The scalar multiplication is continuous at $(0, 0)$ and $0 \cdot 0 = 0$. So there are $\delta > 0$ and a neighbourhood $U$ of $0$ with $cU \subseteq W$ whenever $|c| < \delta$. Let $V = \bigcup_{0 < |c| < \delta} cU$. Then $V \subseteq W$. Choose $c_0$ with $0 < |c_0| < \delta$. For $c \ne 0$, the map $x \mapsto cx$ is a homeomorphism with inverse $x \mapsto c^{-1}x$, so $c_0 U$ is a neighbourhood of $0$, and so is $V$. For $|a| \le 1$ and $0 < |c| < \delta$, either $a = 0$ and $a(cU) = \{0\} \subseteq V$, or $0 < |ac| < \delta$ and $a(cU) = (ac)U \subseteq V$. $\square$

**Theorem (Closed kernels).** Let $E$ be a topological vector space over $\Bbbk$ and $\ell : E \to \Bbbk$ a linear functional. Then $\ell$ is continuous if and only if $\ker \ell$ is closed.

*Proof.* If $\ell$ is continuous, $\ker \ell = \ell^{-1}(\{0\})$ is closed. Conversely let $\ker \ell$ be closed and $\ell \ne 0$. Choose $x_0$ with $\ell(x_0) = 1$. The set $A = \ell^{-1}(1) = x_0 + \ker \ell$ is closed, as a translate of a closed set, and $0 \notin A$. So $E \setminus A$ is a neighbourhood of $0$, and by the lemma it contains a balanced neighbourhood $V$ of $0$. Then $|\ell(v)| < 1$ for $v \in V$: if $|\ell(v)| \ge 1$, then $a = \ell(v)^{-1}$ has $|a| \le 1$, so $av \in V$, and $\ell(av) = 1$, which contradicts $V \cap A = \emptyset$. Now let $\varepsilon > 0$ and choose $c \in \Bbbk$ with $0 < |c| < \varepsilon$. The set $cV$ is a neighbourhood of $0$, and $|\ell(cv)| = |c||\ell(v)| < \varepsilon$ for $v \in V$. So $\ell$ is continuous at $0$, and by Section 2 it is continuous. $\square$

The proof does not use the completeness of $\Bbbk$ or the dimension of $E$.

::: mathlib
`LinearMap.continuous_iff_isClosed_ker` · `Mathlib.Topology.Algebra.Module.FiniteDimension`

For `l : E →ₗ[𝕜] 𝕜` with `[NontriviallyNormedField 𝕜] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]`: `Continuous l ↔ IsClosed (ker l)`. The direction used in the induction is `LinearMap.continuous_of_isClosed_ker`. A variant, `LinearMap.continuous_of_ne_zero_on_open`, needs only a nonempty open set on which `l` has no zero.

<?decl LinearMap.continuous_iff_isClosed_ker?>
:::

**Lemma (Subspaces that look like $\Bbbk^m$ are closed).** Let $\Bbbk$ be complete and $E$ a Hausdorff topological vector space over $\Bbbk$. Let $F \le E$ be a subspace and $\psi : \Bbbk^m \to F$ a linear bijection that is a homeomorphism for the subspace topology on $F$. Then $F$ is closed in $E$.

*Proof.* Let $x \in \overline{F}$. The sets $(x + U) \cap F$, for $U$ a neighbourhood of $0$ in $E$, are nonempty and form a filter base $\mathcal{G}$ on $F$. Give $\Bbbk^m$ the norm $\|y\| = \max_i |y_i|$. The filter $\psi^{-1}(\mathcal{G})$ is Cauchy for this norm. Indeed, let $W$ be a ball around $0$ in $\Bbbk^m$. Since $\psi$ is a homeomorphism onto $F$, there is an open $U \ni 0$ in $E$ with $\psi(W) \supseteq U \cap F$. Choose $U'$ with $U' - U' \subseteq U$. For $a, b \in (x + U') \cap F$, $a - b \in U \cap F \subseteq \psi(W)$, so $\psi^{-1}(a) - \psi^{-1}(b) \in W$. The space $\Bbbk^m$ is complete because $\Bbbk$ is, so $\psi^{-1}(\mathcal{G})$ converges to some $y$ (Volume 13, Chapter 7). Since $\psi$ is continuous, $\mathcal{G}$ converges to $\psi(y)$ in $E$. But $\mathcal{G}$ also converges to $x$. Limits are unique in a Hausdorff space, so $x = \psi(y) \in F$. $\square$

**Theorem (Uniqueness of the topology).** Let $\Bbbk$ be complete and $E$ a Hausdorff topological vector space over $\Bbbk$ of finite dimension $n$. Then each linear bijection $\varphi : \Bbbk^n \to E$ is a homeomorphism.

*Proof.* By induction on $n$. For $n = 0$ both spaces are a point. Let $n \ge 1$ and assume the theorem for dimension $n - 1$. By Section 2, $\varphi$ is continuous. Let $\ell : E \to \Bbbk$ be a nonzero linear functional. Its kernel $K$ has dimension $n - 1$, and it is a Hausdorff topological vector space with the subspace topology. By the hypothesis of induction, a linear bijection $\Bbbk^{n-1} \to K$ is a homeomorphism. By the lemma on subspaces, $K$ is closed in $E$, and by the theorem on closed kernels, $\ell$ is continuous. So each linear functional on $E$ is continuous. The coordinates of $\varphi^{-1}$ are linear functionals, so $\varphi^{-1} : E \to \Bbbk^n$ is continuous. $\square$

**Corollary.** Let $\Bbbk$ be complete and $E$ a finite-dimensional Hausdorff topological vector space over $\Bbbk$. (a) Each linear map from $E$ to a topological vector space is continuous. (b) Two such spaces of the same dimension are isomorphic as topological vector spaces. (c) A finite-dimensional subspace of a Hausdorff topological vector space is closed.

*Proof.* (a) Write $f = (f \circ \varphi) \circ \varphi^{-1}$. The map $f \circ \varphi$ is continuous by Section 2 and $\varphi^{-1}$ by the theorem. (b) Compose two homeomorphisms $\Bbbk^n \to E$ and $\Bbbk^n \to E'$. (c) Apply the theorem to the subspace and then the lemma on subspaces. $\square$

::: mathlib
`LinearMap.continuous_of_finiteDimensional` · `Mathlib.Topology.Algebra.Module.FiniteDimension`

Part (a), for `f : E →ₗ[𝕜] F'` under `[CompleteSpace 𝕜] [T2Space E] [FiniteDimensional 𝕜 E]`. The target needs no Hausdorff property. The bundled form `LinearMap.toContinuousLinearMap` is a linear equivalence `(E →ₗ[𝕜] F') ≃ₗ[𝕜] (E →L[𝕜] F')`. For a basis `ξ`, `continuous_equivFun_basis` gives the continuity of the coordinates.

<?decl LinearMap.continuous_of_finiteDimensional?>
:::

::: mathlib
`FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq` · `Mathlib.Topology.Algebra.Module.FiniteDimension`

Part (b): from `finrank 𝕜 E = finrank 𝕜 F` it gives `Nonempty (E ≃L[𝕜] F)`, with `T2Space` on both sides. `LinearEquiv.toContinuousLinearEquiv` upgrades a given linear equivalence, as the definition above says. Part (c) is `Submodule.isClosed_of_finiteDimensional`. The theorem on complete subspaces below states completeness. The older names `Submodule.closed_of_finiteDimensional` and `FiniteDimensional.complete` are deprecated.

<?decl FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq?>
:::

**Proposition (Linear bijections).** Let $\Bbbk$ be complete, let $E$ and $F$ be Hausdorff topological vector spaces over $\Bbbk$, with $E$ finite-dimensional, and let $e : E \to F$ be a linear bijection. Then $e$ and $e^{-1}$ are continuous, so $e$ is an isomorphism of topological vector spaces.

*Proof.* The map $e$ is continuous by part (a) of the corollary. A linear bijection maps a basis to a basis, so $\dim F = \dim E$ is finite. The space $F$ is Hausdorff, so part (a) applies to the linear map $e^{-1} : F \to E$, and $e^{-1}$ is continuous. $\square$

The Hausdorff property of $F$ is needed. Let $F$ be $\mathbb{R}^2$ with the topology of the counterexample below, whose open sets are the sets $U \times \mathbb{R}$. The identity $\mathbb{R}^2 \to F$ is a linear bijection and it is continuous, but its inverse is not, since the open set $\mathbb{R} \times (0, 1)$ of $\mathbb{R}^2$ is not open in $F$.

A uniform additive group is an additive group with a uniform structure for which the map $(x, y) \mapsto x - y$ is uniformly continuous. Chapter 3 shows that each commutative topological group has such a structure; here only the definition is used.

**Theorem (Finite-dimensional subspaces are complete).** Let $\Bbbk$ be complete and let $E$ be a Hausdorff topological vector space over $\Bbbk$ whose topology comes from a uniform structure that makes $E$ a uniform additive group. Each finite-dimensional subspace $S \le E$ is complete.

*Proof.* First, for each neighbourhood $U$ of $0$ in $E$ there is an entourage $V$ with $b - a \in U$ for each $(a, b) \in V$. Indeed, there is an entourage $V_0$ with $\{y : (0, y) \in V_0\} \subseteq U$, because these sets form a basis of the neighbourhoods of $0$ (Volume 13, Chapter 7). Since $(x, y) \mapsto x - y$ is uniformly continuous, there is an entourage $V$ such that $(x, x') \in V$ and $(y, y') \in V$ give $(x - y, x' - y') \in V_0$. For $(a, b) \in V$ take $x = y = y' = a$ and $x' = b$, with $(a, a) \in V$. Then $(0, b - a) \in V_0$, so $b - a \in U$.

Let $m = \dim S$. The subspace $S$ is a Hausdorff topological vector space, so a linear bijection $\psi : \Bbbk^m \to S$ is a homeomorphism by the theorem on uniqueness. Give $\Bbbk^m$ the norm $\|y\| = \max_i |y_i|$. Let $\mathcal{F}$ be a Cauchy filter on $E$ with $S \in \mathcal{F}$. The sets $\psi^{-1}(A \cap S)$, for $A \in \mathcal{F}$, are nonempty and form the base of a filter $\mathcal{G}$ on $\Bbbk^m$. The filter $\mathcal{G}$ is Cauchy. Let $r > 0$ and let $W$ be the open ball of radius $r$ around $0$. The set $\psi(W)$ is open in $S$, so $\psi(W) = U \cap S$ for an open set $U \ni 0$ of $E$. Take $V$ for $U$ as in the first step, and $A \in \mathcal{F}$ with $A \subseteq S$ and $A \times A \subseteq V$. For $a, b \in A$, $b - a \in U \cap S = \psi(W)$, so $\|\psi^{-1}(b) - \psi^{-1}(a)\| < r$. The space $\Bbbk^m$ is complete because $\Bbbk$ is, so $\mathcal{G}$ converges to a point $y$. Let $N$ be a neighbourhood of $\psi(y)$ in $E$. Since $\psi$ is continuous into $E$, $\psi^{-1}(N)$ is a neighbourhood of $y$, so it contains a set $\psi^{-1}(A \cap S)$ of $\mathcal{G}$. Then $A \cap S \subseteq N$, so $N \in \mathcal{F}$. So $\mathcal{F}$ converges to $\psi(y) \in S$. $\square$

The theorem gives part (c) of the corollary again in this setting, since a complete set in a Hausdorff uniform space is closed (Volume 13, Chapter 7).

::: mathlib
`Submodule.isComplete_of_finiteDimensional` · `Mathlib.Topology.Algebra.Module.FiniteDimension`

For `s : Submodule 𝕜 E` with `[FiniteDimensional 𝕜 s]`, under `[CompleteSpace 𝕜] [UniformSpace E] [T2Space E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]`, the statement is `IsComplete (s : Set E)`. The class `IsUniformAddGroup E` is the uniform additive group of the text. The form for the whole space is `FiniteDimensional.completeSpace`.

<?decl Submodule.isComplete_of_finiteDimensional?>
:::

**Proposition (Additive maps of real spaces).** Let $E, F$ be topological vector spaces over $\mathbb{R}$, $F$ Hausdorff, and $f : E \to F$ a continuous additive map. Then $f$ is $\mathbb{R}$-linear.

*Proof.* Additivity gives $f(nx) = nf(x)$ for $n \in \mathbb{Z}$, and then $m f(x/m) = f(x)$ gives $f(qx) = qf(x)$ for $q \in \mathbb{Q}$. Fix $x$. The maps $c \mapsto f(cx)$ and $c \mapsto cf(x)$ from $\mathbb{R}$ to $F$ are continuous and agree on the dense set $\mathbb{Q}$. Two continuous maps into a Hausdorff space that agree on a dense set are equal. $\square$

This is `map_real_smul`, and `AddMonoidHom.toRealLinearMap` gives the continuous linear map.

### Examples

**Example (Norms on $\mathbb{R}^2$).** Let $\|x\|_1 = |x_1| + |x_2|$ and $\|x\|_\infty = \max(|x_1|, |x_2|)$. Then $\|x\|_\infty \le \|x\|_1 \le 2\|x\|_\infty$, so the two norms give the same topology. The theorem says more: each Hausdorff vector space topology on $\mathbb{R}^2$ is this one, for example the topology of the norm $\|x\| = |x_1 + 3x_2| + |x_2|$, which comes from the linear bijection $(x_1, x_2) \mapsto (x_1 + 3x_2, x_2)$.

**Example (Polynomials of degree at most $1$).** Let $P_1$ be the real polynomials $p = a + bx$, with $\|p\| = \sup_{[0,1]} |p|$. The functional $p \mapsto b = p'(0)$ is continuous by the corollary. A bound comes from $b = p(1) - p(0)$: $|b| \le 2\|p\|$. Compare the counterexample of Section 2, where differentiation on all polynomials is not continuous.

**Example (Polynomials of degree at most $1$ as $\mathbb{R}^2$).** Let $e : \mathbb{R}^2 \to P_1$, $e(a, b) = a + bx$, with the norm $\|p\| = \sup_{[0,1]} |p|$ on $P_1$. Its continuous form is a homeomorphism. The proof gives no constants, but they are easy to find here. On one side $\|a + bx\| \le |a| + |b|$. On the other side $a = p(0)$ and $b = p(1) - p(0)$, so $\max(|a|, |b|) \le 2\|p\|$.

**Example (The complex plane as $\mathbb{R}^2$).** As a real vector space, $\mathbb{C}$ is Hausdorff and of dimension $2$. The map $e : \mathbb{R}^2 \to \mathbb{C}$, $e(x, y) = x + iy$, is a real linear bijection, so its continuous form is a homeomorphism. Directly, $\max(|x|, |y|) \le |x + iy| \le |x| + |y|$.

**Example (Polynomials of degree at most $1$ are complete).** In $C[0,1]$ with the norm $\|\cdot\|_\infty$, the theorem says that $P_1$ is complete. Directly, let $p_n = a_n + b_n x$ be a Cauchy sequence. Then $a_n = p_n(0)$ and $b_n = p_n(1) - p_n(0)$ are Cauchy, so $a_n \to a$ and $b_n \to b$. Then $\|p_n - (a + bx)\|_\infty \le |a_n - a| + |b_n - b| \to 0$.

**Counterexample (Infinite dimension).** The space $P$ of all real polynomials in $C[0,1]$ is not complete. The partial sums $s_n = \sum_{k \le n} x^k/k!$ satisfy $\|s_m - s_n\|_\infty \le \sum_{k > n} 1/k!$ for $m > n$, so they form a Cauchy sequence. Their uniform limit $e^x$ is not a polynomial, because each derivative of $e^x$ is $e^x \ne 0$.

**Counterexample (The Hausdorff property).** Give $\mathbb{R}^2$ the topology whose open sets are $U \times \mathbb{R}$ with $U \subseteq \mathbb{R}$ open. Addition and scalar multiplication are continuous, because the topology is induced by the linear map $(x_1, x_2) \mapsto x_1$. The functional $\ell(x) = x_2$ is not continuous: $\ell^{-1}((0, 1))$ is $\mathbb{R} \times (0, 1)$, which is not open. The space is not Hausdorff, and its kernel $\ker \ell = \mathbb{R} \times \{0\}$ is not closed: its closure is $\mathbb{R}^2$.

**Counterexample (The completeness of the field).** Let $\Bbbk = \mathbb{Q}$ and $E = \mathbb{Q}(\sqrt 2) = \{a + b\sqrt 2 : a, b \in \mathbb{Q}\} \subseteq \mathbb{R}$, with the subspace topology. It is a Hausdorff topological vector space over $\mathbb{Q}$ of dimension $2$. The functional $\ell(a + b\sqrt 2) = b$ is not continuous. Choose rationals $a_n \to -\sqrt 2$, and let $x_n = a_n + \sqrt 2$. Then $x_n \to 0$ in $E$, but $\ell(x_n) = 1$ for all $n$. So $E$ is not homeomorphic to $\mathbb{Q}^2$ by a linear map, and the lemma on subspaces fails: the line $\mathbb{Q} \subseteq E$ is dense in $E$, not closed.

**Remark (Common errors).** A learner often applies the theorem with no Hausdorff hypothesis, or over $\mathbb{Q}$. A second error is to think that the theorem needs a norm on $E$. It does not: $E$ is any topological vector space, and the norm appears only on $\Bbbk^n$. A third error, in Lean, is to call `LinearMap.continuous_of_finiteDimensional` when the instance `FiniteDimensional 𝕜 E` is missing.

::: mathlib
`IsModuleTopology` · `Mathlib.Topology.Algebra.Module.ModuleTopology`

`IsModuleTopology R A` states that the topology on `A` is `moduleTopology R A`, the finest topology that makes addition and scalar multiplication continuous. For such a module each linear map to a topological module is continuous, `IsModuleTopology.continuous_of_linearMap`. The theorem `isModuleTopologyOfFiniteDimensional` states that a finite-dimensional Hausdorff space over a complete field has this property. The definition makes sense over any topological ring.

<?decl IsModuleTopology?>
:::

### The library around it

All results of the section are in `Mathlib.Topology.Algebra.Module.FiniteDimension`, stated for a `NontriviallyNormedField 𝕜`. The norm of `𝕜` is needed for the balanced neighbourhoods and for the completeness of `𝕜^n`. The module `Mathlib.Topology.Algebra.Module.ModuleTopology` gives the other approach through `IsModuleTopology`, and `Mathlib.Topology.Instances.RealVectorSpace` holds the result on additive maps of real spaces. The only Hausdorff topology on `𝕜` that makes it a topological vector space over itself is the norm topology, `unique_topology_of_t2`.

### Exercises

1. (A) Show that on $\mathbb{C}^n$ the norms $\|z\|_1$, $\|z\|_2$ and $\|z\|_\infty$ give the same topology, with explicit constants.
2. (A) Show that a finite-dimensional subspace of $C[0,1]$ is closed for the norm $\|\cdot\|_\infty$.
3. (A) Let $E$ be a Hausdorff topological vector space over $\mathbb{R}$ of finite dimension. Show that $E$ is locally compact. *Hint:* $\mathbb{R}^n$ is.
4. (B) Let $P_d$ be the real polynomials of degree at most $d$, with $\|p\| = \sup_{[0,1]} |p|$. Show that there is a constant $C_d$ with $|p'(0)| \le C_d\|p\|$, and that no constant works for all $d$.
5. (A) Show that each balanced set $V$ with $0 \in V$ satisfies $cV = V$ for $|c| = 1$.
6. (B) Let $\Bbbk$ be complete and $E$ a Hausdorff topological vector space over $\Bbbk$. Let $F \le E$ be closed and $G \le E$ finite-dimensional. Show that $F + G$ is closed. *Hint:* pass to $E/F$, which is Hausdorff by Section 2.
7. (C) Let $E = \mathbb{Q}(\sqrt 2)$ as in the counterexample. Show that each nonzero $\mathbb{Q}$-linear functional on $E$ is discontinuous. *Hint:* a continuous one is uniformly continuous, so it extends to a continuous additive map $\mathbb{R} \to \mathbb{R}$, which is $\mathbb{R}$-linear by the proposition on additive maps.
8. (B) Let $e : \mathbb{R}^3 \to P_2$, $e(a, b, c) = a + bx + cx^2$, with $\|p\| = \sup_{[0,1]} |p|$. Use the values $p(0)$, $p(1/2)$ and $p(1)$ to find a constant $C$ with $\max(|a|, |b|, |c|) \le C\|p\|$.
9. (A) Let $\Bbbk = \mathbb{Q}$ and $E = \mathbb{R}$, a Hausdorff topological vector space over $\mathbb{Q}$ with the uniform structure of $|x - y|$. Show that the subspace $\mathbb{Q}$ of dimension $1$ is not complete, and say which hypothesis of the theorem on complete subspaces fails.

### Notes and history

The uniqueness of the topology of a finite-dimensional Hausdorff topological vector space over $\mathbb{R}$ or $\mathbb{C}$ is due to Tychonoff, in his paper of 1935 on fixed points. The theorem of Riesz, in its general form, states that a locally compact Hausdorff topological vector space over a complete nontrivially normed field is finite-dimensional; Mathlib has it as `FiniteDimensional.of_locallyCompactSpace`. With the axiom of choice, a basis of $\mathbb{R}$ over $\mathbb{Q}$ gives a discontinuous additive map $\mathbb{R} \to \mathbb{R}$.

### Reference

<?reference?>
