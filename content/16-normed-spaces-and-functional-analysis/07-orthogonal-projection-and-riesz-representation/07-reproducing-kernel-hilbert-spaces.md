---
title: Reproducing kernel Hilbert spaces
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.Reproducing
  - Mathlib.Analysis.InnerProductSpace.Reproducing.Operations
explains:
  E3: [RKHS, RKHS.OfKernel]
  E2: [RKHS.eval, RKHS.posSemidef_kernel, RKHS.kerFun_dense, RKHS.kerFun_submodule, RKHS.kernel_submodule, RKHS.outerKernel, "RKHS.Add'.generator", "RKHS.Add'.projection", "RKHS.Add'.OfKernelAddEquiv"]
  E1: auto
lower:
  RKHS.eval: "the evaluation at a point as a continuous linear map, a composition of RKHS.coeCLM with a projection"
  RKHS.posSemidef_kernel: "the easy half of the theorem of Moore, a norm of a finite sum"
  RKHS.kerFun_dense: "a step in the uniqueness part of the theorem of Moore, from the reproducing property"
  RKHS.kerFun_submodule: "the kernel functions of a closed subspace, by the reproducing property and orthogonal projection"
  RKHS.kernel_submodule: "the kernel of a closed subspace, a direct consequence of RKHS.kerFun_submodule"
  RKHS.outerKernel: "the rank one kernel of one function, an example of a positive semidefinite kernel"
  RKHS.Add'.generator: "the map from pairs of functions to their sum, an auxiliary map for the sum of two kernels"
  RKHS.Add'.projection: "the choice of the pair of smallest norm, an orthogonal projection onto the complement of a kernel"
  RKHS.Add'.OfKernelAddEquiv: "the space of a sum of kernels, an application of the uniqueness part of the theorem of Moore"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C03, V16.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Reproducing kernel Hilbert spaces

### Overview

Many Hilbert spaces are spaces of functions: power series with square summable coefficients, polynomials of bounded degree, functions with a square integrable derivative. In a good space of functions, the value $f(x)$ depends continuously on $f$. The Riesz representation theorem of Section 2 then gives, for each point $x$, a vector $k_x$ with $f(x) = \langle k_x, f \rangle$. All the information of the space is in the function $K(x, y) = k_y(x)$, the reproducing kernel.

A kernel is a positive semidefinite matrix indexed by the points of a set. The theorem of Moore says that each positive semidefinite kernel comes from exactly one Hilbert space of functions. So a kernel and a Hilbert space of functions are two views of the same object.

Section 5 of this chapter lists the library around reproducing kernels. This section proves the theorem of Moore in full, and then the facts on subspaces and on sums of kernels.

### Definitions

In this section, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $X$ is a set, and $V$ is a Hilbert space over $\mathbb{K}$. The inner product is linear in the second variable and conjugate linear in the first. The space $X \to V$ of all functions has the product topology, the topology of pointwise convergence.

**Definition (reproducing kernel Hilbert space).** A reproducing kernel Hilbert space, or RKHS, of functions $X \to V$ is an inner product space $H$ over $\mathbb{K}$ with an injective continuous linear map $H \to (X \to V)$.

The map identifies each element of $H$ with a function, so $f(x)$ makes sense for $f \in H$. The map is continuous for the product topology exactly when each evaluation $f \mapsto f(x)$ is a continuous linear map $H \to V$. Two elements of $H$ are equal when they take the same values, and the algebra of $H$ is the algebra of functions. In this section, $H$ is complete.

::: mathlib
`RKHS` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

The class `RKHS 𝕜 H X V` has two fields: the continuous linear map `RKHS.coeCLM 𝕜 : H →L[𝕜] X → V` and the proof `RKHS.coeCLM_injective`. The class is data on a type `H` that already has an inner product, and it gives `H` a coercion to functions. The variables `𝕜`, `X` and `V` are out parameters, so `H` determines them. The lemma `RKHS.ext` says that two elements with the same values are equal.

<?decl RKHS?>
:::

**Definition (evaluation, kernel functions, kernel).** Let $H$ be an RKHS of functions $X \to V$. For $x \in X$, the evaluation $e_x : H \to V$ is the map $f \mapsto f(x)$. The kernel function at $x$ is its adjoint $k_x = e_x^* : V \to H$. The kernel of $H$ is the matrix $K$ indexed by $X \times X$ with the bounded operators on $V$ as entries,
$$K(x, y) = k_x^* k_y = e_x k_y, \qquad \text{so} \qquad K(x, y) v = (k_y v)(x).$$

The definition of the adjoint gives the reproducing property: for $f \in H$, $x \in X$ and $v \in V$,
$$\langle k_x v, f \rangle = \langle v, f(x) \rangle.$$
For $V = \mathbb{K}$, the vector $k_x 1$ is the function $y \mapsto K(y, x)$, and the reproducing property is $f(x) = \langle K(\cdot, x), f \rangle$. The evaluation is the library map `RKHS.eval H x`, the composition of `RKHS.coeCLM 𝕜` with the projection at `x`. Section 5 of this chapter lists the library names of $k_x$ and $K$.

**Definition (positive semidefinite kernel).** A matrix $K$ indexed by $X \times X$ with entries in the bounded operators on $V$ is positive semidefinite if $K(y, x) = K(x, y)^*$ for all $x, y$, and, for all points $x_1, \dots, x_n \in X$ and all vectors $v_1, \dots, v_n \in V$,
$$\sum_{i, j} \langle v_i, K(x_i, x_j) v_j \rangle \ge 0.$$

For $V = \mathbb{K}$ this says that each finite matrix $(K(x_i, x_j))_{i, j}$ is a positive semidefinite matrix in the sense of Volume 7.

**Definition (RKHS of a kernel).** Let $K$ be a positive semidefinite kernel. Let $H_0$ be the vector space of finitely supported functions $X \times V \to \mathbb{K}$, with basis vectors $[x, v]$, the function equal to $1$ at $(x, v)$ and $0$ elsewhere. On $H_0$, put the sesquilinear form with
$$\langle [y, u], [x, v] \rangle = \langle K(x, y) u, v \rangle.$$
The RKHS of $K$ is the completion of $H_0$ for this form.

The form is a semi inner product on $H_0$, the theorem of Moore below proves it, and the completion is the completion of the quotient by the vectors of norm $0$. Note that $[x, v]$ is not linear in $v$ in $H_0$. It becomes linear in the completion, where $[x, u + v] - [x, u] - [x, v]$ has norm $0$.

::: mathlib
`RKHS.OfKernel` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

The definition `RKHS.OfKernel K` is `UniformSpace.Completion (RKHS.H₀ K)`, where `RKHS.H₀ K` is `X × V →₀ 𝕜` with the semi inner product of the definition. It needs the instance `Fact K.PosSemidef`. The instance `RKHS.OfKernel.instRKHS` gives the structure of an RKHS, and `RKHS.OfKernel.kernel_ofKernel` says that the kernel of `RKHS.OfKernel K` is `K`.

<?decl RKHS.OfKernel?>
:::

### Theorems and proofs

**Proposition (the kernel is positive semidefinite).** The kernel $K$ of an RKHS is positive semidefinite.

*Proof.* The adjoint of $K(x, y) = k_x^* k_y$ is $k_y^* k_x = K(y, x)$. For points $x_i$ and vectors $v_i$,
$$\sum_{i, j} \langle v_i, k_{x_i}^* k_{x_j} v_j \rangle = \sum_{i, j} \langle k_{x_i} v_i, k_{x_j} v_j \rangle = \Big\| \sum_i k_{x_i} v_i \Big\|^2 \ge 0. \qquad \square$$

::: mathlib
`RKHS.posSemidef_kernel` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

The statement is `(RKHS.kernel H).PosSemidef`, with `Matrix.PosSemidef` for a matrix with entries in the C* algebra `V →L[𝕜] V`. The lemma `RKHS.posSemidef_iff_re_sum_kernel'` translates this into the sum condition of the definition.

<?decl RKHS.posSemidef_kernel?>
:::

**Proposition (the kernel functions are dense).** The linear span of the vectors $k_x v$, for $x \in X$ and $v \in V$, is dense in $H$.

*Proof.* Let $f$ be orthogonal to all $k_x v$. Then $\langle v, f(x) \rangle = \langle k_x v, f \rangle = 0$ for all $v$, so $f(x) = 0$ for each $x$, and $f = 0$ because $H$ is a space of functions. A subspace whose orthogonal complement is $0$ is dense, by Section 1 of this chapter. $\square$

::: mathlib
`RKHS.kerFun_dense` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

The statement is `topologicalClosure (span 𝕜 {kerFun H x v | (x) (v)}) = ⊤`, with `RKHS.kerFun H x v` for $k_x v$.

<?decl RKHS.kerFun_dense?>
:::

**Theorem (Moore).** Let $K$ be a positive semidefinite kernel on $X$ with entries in the bounded operators on $V$.

1. The RKHS of $K$ is an RKHS of functions $X \to V$, and its kernel is $K$.
2. If $H$ and $H'$ are two complete RKHS of functions $X \to V$ with the same kernel, then there is a linear isometry $T$ of $H$ onto $H'$ such that $T f$ and $f$ are the same function, for each $f \in H$.

*Proof.* Step 1: the form on $H_0$ is a semi inner product. It is sesquilinear by definition. It is Hermitian, because
$$\langle [x, v], [y, u] \rangle = \langle K(y, x) v, u \rangle = \langle v, K(x, y) u \rangle = \overline{\langle K(x, y) u, v \rangle} = \overline{\langle [y, u], [x, v] \rangle}.$$
For $a = \sum_i c_i [x_i, v_i]$, put $w_i = c_i v_i$. Then
$$\langle a, a \rangle = \sum_{i, j} \langle K(x_j, x_i) w_i, w_j \rangle = \overline{\sum_{i, j} \langle w_j, K(x_j, x_i) w_i \rangle},$$
and the last sum is a real number $\ge 0$ because $K$ is positive semidefinite.

Step 2: the kernel functions. Let $H$ be the completion and $\iota : H_0 \to H$ the canonical map, whose range is dense. Put $k_x v = \iota [x, v]$. The vector $k_x(u + v) - k_x u - k_x v$ is orthogonal to each $\iota [y, w]$, because the form is linear in its second variable and $\langle [y, w], [x, v] \rangle = \langle K(x, y) w, v \rangle$ is linear in $v$. So this vector is $0$, and in the same way $k_x(c v) = c \, k_x v$. Also
$$\|k_x v\|^2 = \langle K(x, x) v, v \rangle \le \|K(x, x)\| \, \|v\|^2,$$
so $k_x : V \to H$ is a bounded linear map.

Step 3: $H$ is an RKHS with kernel $K$. For $h \in H$, let $\Phi(h)$ be the function $x \mapsto k_x^* h$. The map $\Phi : H \to (X \to V)$ is linear, and it is continuous because each coordinate $k_x^*$ is continuous. If $\Phi(h) = 0$, then $\langle k_x v, h \rangle = \langle v, k_x^* h \rangle = 0$ for all $x$ and $v$. The vectors $k_x v$ span $\iota(H_0)$, which is dense, so $h = 0$. So $\Phi$ is injective and $H$ is an RKHS. Its evaluation at $x$ is $k_x^*$, so its kernel functions are the maps $k_x$. For $u, v \in V$,
$$\langle u, k_x^* k_y v \rangle = \langle k_x u, k_y v \rangle = \langle K(y, x) u, v \rangle = \langle u, K(x, y) v \rangle,$$
so the kernel of $H$ is $K$.

Step 4: uniqueness. Let $k_x$ and $k'_x$ be the kernel functions of $H$ and $H'$. For points $x_i$ and vectors $v_i$, the proposition on positivity above gives
$$\Big\| \sum_i k_{x_i} v_i \Big\|^2 = \sum_{i, j} \langle v_i, K(x_i, x_j) v_j \rangle = \Big\| \sum_i k'_{x_i} v_i \Big\|^2.$$
Apply this to a difference of two sums: if two sums $\sum_i k_{x_i} v_i$ are equal in $H$, then the two sums with $k'$ are equal in $H'$. So $T_0(\sum_i k_{x_i} v_i) = \sum_i k'_{x_i} v_i$ is a well defined linear isometry from the span $D$ of the vectors $k_x v$ to $H'$. The set $D$ is dense by the proposition on density, and $H'$ is complete, so $T_0$ extends to a linear isometry $T : H \to H'$. The range of $T$ is complete, so it is closed, and it contains the span of the vectors $k'_x v$, which is dense. So $T$ is onto. Last, for $f \in H$, $x \in X$ and $v \in V$,
$$\langle v, (T f)(x) \rangle = \langle k'_x v, T f \rangle = \langle T k_x v, T f \rangle = \langle k_x v, f \rangle = \langle v, f(x) \rangle,$$
so $(T f)(x) = f(x)$. $\square$

::: mathlib
`RKHS.equiv` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

Part 1 is `RKHS.OfKernel.kernel_ofKernel : RKHS.kernel (RKHS.OfKernel K) = K`. Part 2 is `RKHS.equiv (h : RKHS.kernel H = RKHS.kernel H') : H ≃ₗᵢ[𝕜] H'`, with `RKHS.coe_equiv`, which says that `⇑(RKHS.equiv h f) = ⇑f`, and `RKHS.equiv_kerFun`, which says that the isometry sends $k_x v$ to $k'_x v$.

<?decl RKHS.equiv?>
:::

**Proposition (closed subspaces).** Let $M$ be a closed subspace of $H$ and $P$ the orthogonal projection onto $M$. Then $M$ is an RKHS, its kernel functions are the maps $P k_x$, and its kernel is
$$K_M(x, y) = k_x^* P k_y.$$

*Proof.* The map from $M$ to functions is the restriction of the map of $H$, so it is continuous and injective. For $f \in M$, $\langle P k_x v, f \rangle = \langle k_x v, P f \rangle = \langle k_x v, f \rangle = \langle v, f(x) \rangle$, and $P k_x v \in M$. The kernel function of $M$ at $x$ has the same property, and a vector of $M$ is determined by its inner products with all $f \in M$. So the kernel function of $M$ at $x$ is $P k_x$. Then $K_M(x, y) v = (P k_y v)(x) = k_x^* P k_y v$. $\square$

::: mathlib
`RKHS.kerFun_submodule` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

For a submodule `H₀` with `[CompleteSpace H₀]`, the instance `RKHS.instRKHSSubmodule` makes `H₀` an RKHS. The lemma `RKHS.kerFun_submodule` writes the kernel function of `H₀` with `H₀.orthogonalProjectionOnto`, and `RKHS.kernel_submodule` writes the kernel with `H₀.starProjection`, the projection as an operator on `H`. The lemma `RKHS.kernel_orthogonal` gives the kernel of the orthogonal complement as `RKHS.kernel H - RKHS.kernel H₀`.

<?decl RKHS.kerFun_submodule?>
<?decl RKHS.kernel_submodule?>
:::

**Proposition (rank one kernels).** Let $g : X \to V$ be a function. The kernel $K_g$ with $K_g(x, y) u = \langle g(y), u \rangle \, g(x)$ is positive semidefinite.

*Proof.* For $w, u \in V$, $\langle K_g(x, y) w, u \rangle = \langle w, g(y) \rangle \langle g(x), u \rangle = \langle w, K_g(y, x) u \rangle$, so $K_g(y, x) = K_g(x, y)^*$. For points $x_i$ and vectors $v_i$, put $s = \sum_j \langle g(x_j), v_j \rangle$. Then
$$\sum_{i, j} \langle v_i, K_g(x_i, x_j) v_j \rangle = \sum_{i, j} \langle g(x_j), v_j \rangle \, \overline{\langle g(x_i), v_i \rangle} = s \, \overline{s} = |s|^2 \ge 0. \qquad \square$$

::: mathlib
`RKHS.outerKernel` · `Mathlib.Analysis.InnerProductSpace.Reproducing`

The definition `RKHS.outerKernel 𝕜 g` has the entries `rankOne 𝕜 (g x) (g y)`, and `RKHS.posSemidef_outerKernel` is the proposition. The lemma `RKHS.kernel_span_singleton` says that, for `f : H`, the kernel of the line `𝕜 ∙ f` is `(‖f‖⁻¹ : 𝕜) ^ 2 • RKHS.outerKernel 𝕜 f`.

<?decl RKHS.outerKernel?>
:::

**Proposition (sum of two kernels).** Let $H$ and $H'$ be complete RKHS of functions $X \to V$, with kernels $K$ and $K'$. Let $H + H'$ be the space of functions $f_1 + f_2$ with $f_1 \in H$ and $f_2 \in H'$, with the norm
$$\|f\|^2 = \min \{ \|f_1\|^2 + \|f_2\|^2 : f = f_1 + f_2 \}.$$
Then the minimum exists, $H + H'$ is an RKHS, and its kernel is $K + K'$.

*Proof.* Let $G(f_1, f_2) = f_1 + f_2$, a continuous linear map from the Hilbert direct sum $H \oplus H'$ to functions, and let $N$ be its kernel, a closed subspace. The map $G$ is a bijection of $N^\perp$ onto $H + H'$. For $f = G(p)$ with $p \in N^\perp$, the pairs $(f_1, f_2)$ with sum $f$ are the vectors $p + n$ with $n \in N$, and $\|p + n\|^2 = \|p\|^2 + \|n\|^2$. So the minimum exists and is $\|p\|^2$, and $G$ is an isometry of $N^\perp$ onto $H + H'$. So $H + H'$ is a complete RKHS. The pair $q = (k_x v, k'_x v)$ satisfies $\langle q, (f_1, f_2) \rangle = \langle v, f_1(x) + f_2(x) \rangle$. So $q \in N^\perp$, and $q$ is the kernel function of $H + H'$ at $x$, applied to $v$. Its value at $y$ is $K(y, x) v + K'(y, x) v$. $\square$

With the uniqueness part of the theorem of Moore, the RKHS of $K + K'$ is the sum of the RKHS of $K$ and the RKHS of $K'$.

::: mathlib
`RKHS.Add'.OfKernelAddEquiv` · `Mathlib.Analysis.InnerProductSpace.Reproducing.Operations`

The map $G$ is `RKHS.Add'.generator H H' : WithLp 2 (H × H') →L[𝕜] (X → V)`. The space `RKHS.Add'.sumSpace H H'`, with the scoped notation `H + H'`, is the quotient of `WithLp 2 (H × H')` by the kernel of `RKHS.Add'.generator`, which is isometric to $N^\perp$. The isometry `RKHS.Add'.projection H H'` sends `f` to the pair $p$ of the proof, and `RKHS.Add'.range_projection` says that its range is $N^\perp$. The definition `RKHS.Add'.OfKernelAddEquiv K K'` is the isometry from `RKHS.OfKernel (K + K')` onto the sum space.

<?decl RKHS.Add'.generator?>
<?decl RKHS.Add'.projection?>
<?decl RKHS.Add'.OfKernelAddEquiv?>
:::

### Examples

**Example (a finite set).** Let $X = \{1, \dots, n\}$, $V = \mathbb{K}$, and let $A$ be a positive definite $n \times n$ matrix. The space $H = \mathbb{K}^n$ of all functions on $X$, with $\langle f, g \rangle = f^* A g$, is an RKHS. The reproducing property $\langle k_x, f \rangle = f(x)$ for all $f$ says that $A k_x = e_x$, the standard basis vector. So $k_x = A^{-1} e_x$, and the kernel is $K(x, y) = k_y(x) = (A^{-1})_{x y}$. For $A = I$, the kernel is the identity matrix. Conversely, each positive definite matrix $K$ is the kernel of $\mathbb{K}^n$ with $A = K^{-1}$.

**Example (the Hardy space).** Let $X$ be the open unit disc $D$ in $\mathbb{C}$ and $V = \mathbb{C}$. Let $H$ be the space of functions $f(z) = \sum_{n \ge 0} a_n z^n$ with $\sum_n |a_n|^2 < \infty$, with $\|f\|^2 = \sum_n |a_n|^2$. This is a copy of $\ell^2(\mathbb{N})$. By the inequality of Cauchy and Schwarz,
$$|f(z)| \le \Big( \sum_n |a_n|^2 \Big)^{1/2} \Big( \sum_n |z|^{2 n} \Big)^{1/2} = \frac{\|f\|}{\sqrt{1 - |z|^2}},$$
so $H$ is an RKHS. The kernel function at $w$ has coefficients $\overline{w}^n$, so $k_w(z) = \sum_n \overline{w}^n z^n = 1 / (1 - \overline{w} z)$, and the kernel is $K(z, w) = 1 / (1 - z \overline{w})$.

**Example (a line).** Let $f \ne 0$ in an RKHS $H$, and let $M$ be the line spanned by $f$. The proposition on closed subspaces, with $P g = \langle f, g \rangle f / \|f\|^2$, gives $K_M(x, y) u = \langle f(y), u \rangle f(x) / \|f\|^2$. So $K_M$ is the rank one kernel of $f$, divided by $\|f\|^2$.

**Counterexample.** The space $L^2([0, 1])$ is not an RKHS of functions on $[0, 1]$: its elements are classes of functions, and $f \mapsto f(x)$ is not defined on classes. The continuous functions on $[0, 1]$ with the inner product of $L^2$ are functions, but the evaluation at $x$ is not continuous: the functions $f_n(t) = \max(0, 1 - n |t - x|)$ tend to $0$ in this norm, and $f_n(x) = 1$.

### The library around it

- `RKHS.eval`: the evaluation `H →L[𝕜] V` at a point, and `RKHS.eval_apply` gives its value.
- `RKHS.posSemidef_iff_re_sum_kernel`: positive semidefinite, written with finitely supported functions on `X × V`.
- `RKHS.norm_apply_le`: the bound $\|f(x)\| \le \|f\| \sqrt{\|K(x, x)\|}$, which the Hardy space example computes.
- `RKHS.continuous_kernel_tfae`: on a topological space `X`, a continuous kernel and continuous kernel functions are equivalent conditions.
- `RKHS.Add'.norm_sq_le` and `RKHS.Add'.exists_eq_add_and_norm_sq_eq_add`: the norm of the sum space as a minimum.

### Exercises

1. (A) Prove that $\|k_x v - k_y v\|^2 = \langle v, K(x, x) v \rangle - 2 \, \mathrm{Re} \langle v, K(x, y) v \rangle + \langle v, K(y, y) v \rangle$, and compare with `RKHS.norm_kerFun_sub_kerFun_sq`.
2. (A) In the finite example with $n = 2$ and $A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$, compute the kernel and check that it is positive definite.
3. (B) Prove that $|K(x, y)|^2 \le K(x, x) K(y, y)$ for a scalar kernel, from the positivity of the $2 \times 2$ matrices of $K$.
4. (B) Let $M$ be a closed subspace of an RKHS $H$. Prove that the kernel of $M^\perp$ is $K - K_M$, the statement of `RKHS.kernel_orthogonal`.
5. (B) Let $K$ be a scalar kernel on $X$ and $c > 0$. Describe the RKHS of $c K$ in terms of the RKHS of $K$.
6. (C) Prove that a function $f : X \to \mathbb{K}$ is in the RKHS of a scalar kernel $K$ with $\|f\| \le c$ if and only if $c^2 K - K_f$ is positive semidefinite, where $K_f$ is the rank one kernel of $f$. The library has one direction as `RKHS.posSemidef_norm_sq_smul_kernel_sub_outerKernel`.

### Notes and history

The theorem carries the name of E. H. Moore, who studied positive Hermitian matrices on general index sets. N. Aronszajn wrote the systematic theory of reproducing kernels, with the constructions of this section: subspaces, sums and the bound on the norm in Exercise 6. The Hardy space, the Bergman space and the Sobolev spaces of one variable are classic examples. In machine learning, kernel methods work in a space of functions that is given only by its kernel, and the representer theorem of Section 5 reduces a problem of fitting to a finite system.

### Reference

<?reference?>
