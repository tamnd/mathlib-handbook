---
title: Tensor products, exterior powers and the norm determinant
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.TensorProduct
  - Mathlib.Analysis.InnerProductSpace.ExteriorPower
  - Mathlib.Analysis.InnerProductSpace.NormDet
explains:
  E2: [TensorProduct.instNormedAddCommGroup, TensorProduct.instInnerProductSpace, TensorProduct.mapIsometry, TensorProduct.congrIsometry, TensorProduct.mapInclIsometry, TensorProduct.commIsometry, TensorProduct.lidIsometry, TensorProduct.assocIsometry, TensorProduct.mapL, exteriorPower.inner_ιMulti_ιMulti, exteriorPower.inner_ιMulti_self, OrthonormalBasis.exteriorPower, LinearMap.normDet_sq_eq_det_gram, LinearMap.normDet_eq_prod_singularValues, LinearMap.hausdorffMeasure_image, ContinuousLinearMap.normDet_sq]
  E1: auto
lower:
  TensorProduct.instNormedAddCommGroup: "the norm of TensorProduct.instInnerProductSpace as a separate instance"
  TensorProduct.instInnerProductSpace: "a construction whose content is the formula TensorProduct.inner_tmul and a positivity proof"
  TensorProduct.mapIsometry: "the tensor product of two linear isometries, a direct consequence of TensorProduct.inner_tmul"
  TensorProduct.congrIsometry: "the form of TensorProduct.mapIsometry for linear isometric equivalences"
  TensorProduct.mapInclIsometry: "the special case of TensorProduct.mapIsometry for the inclusions of two submodules"
  TensorProduct.commIsometry: "the algebraic commutativity map, an isometry by TensorProduct.inner_tmul"
  TensorProduct.lidIsometry: "the algebraic left unit map, an isometry by TensorProduct.inner_tmul"
  TensorProduct.assocIsometry: "the algebraic associativity map, an isometry by TensorProduct.inner_tmul"
  TensorProduct.mapL: "the bounded form of TensorProduct.map, with the bound TensorProduct.norm_mapL_le"
  exteriorPower.inner_ιMulti_ιMulti: "the defining formula of the inner product on exterior powers"
  exteriorPower.inner_ιMulti_self: "the diagonal case of exteriorPower.inner_ιMulti_ιMulti"
  OrthonormalBasis.exteriorPower: "a computation with exteriorPower.inner_ιMulti_ιMulti"
  LinearMap.normDet_sq_eq_det_gram: "a formula for LinearMap.normDet through Matrix.gram"
  LinearMap.normDet_eq_prod_singularValues: "a formula for LinearMap.normDet through LinearMap.singularValues"
  LinearMap.hausdorffMeasure_image: "LinearMap.normDet as a volume factor, from the scaling of Haar measure"
  ContinuousLinearMap.normDet_sq: "the form of LinearMap.normDet_sq for a bounded operator into a complete space"
families: []
requires: [V07, V08, V13, V16.C01, V16.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Tensor products, exterior powers and the norm determinant

### Overview

Section 4 of this chapter lists the inner products that the library puts on a tensor product $E \otimes F$ and on an exterior power $\Lambda^n E$, and the Gram matrix of a family of vectors. Section 6 defines the norm determinant of a linear map. This section gives the proofs behind these constructions. All of them come from one formula: an inner product of two products is a product or a determinant of inner products.

On a tensor product, $\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$. The first result proves that this formula gives a positive definite form. The algebraic maps of tensor products then become isometries, and a tensor product $f \otimes g$ of bounded operators is bounded with $\lVert f \otimes g \rVert \le \lVert f \rVert \lVert g \rVert$.

On an exterior power, $\langle v_1 \wedge \dots \wedge v_n, w_1 \wedge \dots \wedge w_n \rangle$ is the determinant of the matrix of the inner products $\langle v_i, w_j \rangle$. An orthonormal basis of $E$ gives an orthonormal basis of $\Lambda^n E$.

The norm determinant of a linear map $f : U \to V$ with $U$ of finite dimension $m$ is the $m$-dimensional volume factor of $f$. Its square is the determinant of the Gram matrix of the images of an orthonormal basis, and also $\det(f^* f)$. It is the product of the singular values, and it is the factor by which $f$ changes the $m$-dimensional Hausdorff measure.

### Definitions

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $E, F, G, H$ be inner product spaces over $\mathbb{K}$. The tensor product $E \otimes F$ is the algebraic tensor product of Volume 7. Each element is a finite sum of pure tensors $x \otimes y$.

**Definition (inner product on a tensor product).** The inner product on $E \otimes F$ is the unique map, conjugate linear in the first argument and linear in the second, with
$$\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$$
for all $x, x' \in E$ and $y, y' \in F$. The norm is $\lVert t \rVert = \sqrt{\langle t, t \rangle}$.

The map exists by the universal property of the tensor product, applied twice. The proposition on positivity below proves that it is an inner product. The space $E \otimes F$ is not complete in general: it is the algebraic tensor product, not the Hilbert tensor product.

::: mathlib
`TensorProduct.instInnerProductSpace` · `Mathlib.Analysis.InnerProductSpace.TensorProduct`

The instance puts the inner product on `TensorProduct 𝕜 E F` for inner product spaces over an `RCLike` field. The formula on pure tensors is `TensorProduct.inner_tmul`. The norm comes as the separate instance `TensorProduct.instNormedAddCommGroup`, so that the two structures do not form a diamond.

<?decl TensorProduct.instInnerProductSpace?>
:::

**Definition (tensor product of bounded operators).** Let $f : E \to F$ and $g : G \to H$ be bounded linear maps. Their tensor product is the linear map $f \otimes g : E \otimes G \to F \otimes H$ with $(f \otimes g)(x \otimes y) = f x \otimes g y$. It is the composite $(f \otimes 1_H) \circ (1_E \otimes g)$.

The proposition on the norm of a tensor product below proves that $f \otimes g$ is bounded.

::: mathlib
`TensorProduct.mapL` · `Mathlib.Analysis.InnerProductSpace.TensorProduct`

The definition `TensorProduct.mapL f g` is a continuous linear map, defined as `(f.rTensor H).comp (g.lTensor E)`. The value on pure tensors is `TensorProduct.mapL_tmul`, and the adjoint is `TensorProduct.adjoint_mapL`.

<?decl TensorProduct.mapL?>
:::

Now let $E$ be a real inner product space of finite dimension. The exterior power $\Lambda^n E$ of Volume 8 is spanned by the decomposable elements $v_1 \wedge \dots \wedge v_n$.

**Definition (inner product on an exterior power).** The inner product on $\Lambda^n E$ is the unique bilinear map with
$$\langle v_1 \wedge \dots \wedge v_n, w_1 \wedge \dots \wedge w_n \rangle = \det \big( \langle v_i, w_j \rangle \big)_{i, j}.$$

The right side is multilinear and alternating in $(v_1, \dots, v_n)$, and also in $(w_1, \dots, w_n)$, because the determinant is multilinear and alternating in the rows and in the columns. So the universal property of the exterior power gives the map. For $w = v$ the matrix is the Gram matrix $G(v)$ of Section 4, so $\lVert v_1 \wedge \dots \wedge v_n \rVert^2 = \det G(v)$.

::: mathlib
`exteriorPower.inner_ιMulti_ιMulti` · `Mathlib.Analysis.InnerProductSpace.ExteriorPower`

The library defines the instance on `⋀[ℝ]^n E` for a real space with `FiniteDimensional ℝ E`. The lemma states the formula for `exteriorPower.ιMulti ℝ n x`, with the matrix of entries `⟪x j, y i⟫`, the transpose of the matrix above. The two determinants are equal. The diagonal case is `exteriorPower.inner_ιMulti_self`.

<?decl exteriorPower.inner_ιMulti_ιMulti?>
:::

**Definition (exterior power of an orthonormal basis).** Let $(e_i)_{i \in I}$ be an orthonormal basis of $E$, with $I$ finite and totally ordered. For a subset $S = \{ i_1 < \dots < i_n \}$ of $I$ with $n$ elements, put $e_S = e_{i_1} \wedge \dots \wedge e_{i_n}$. The proposition on the basis of an exterior power below proves that $(e_S)$ is an orthonormal basis of $\Lambda^n E$, indexed by the subsets of $I$ with $n$ elements.

::: mathlib
`OrthonormalBasis.exteriorPower` · `Mathlib.Analysis.InnerProductSpace.ExteriorPower`

The definition takes `b : OrthonormalBasis I ℝ E` with `[Fintype I] [LinearOrder I]` and returns an orthonormal basis indexed by `Set.powersetCard I n`, the subsets of `I` with `n` elements.

<?decl OrthonormalBasis.exteriorPower?>
:::

Last, let $U$ and $V$ be inner product spaces over $\mathbb{K}$, with $U$ of finite dimension $m$. Section 6 defines the norm determinant $\operatorname{normDet}(f)$ of a linear map $f : U \to V$. When $f$ is injective, choose orthonormal bases of $U$ and of the range $f(U)$, which has dimension $m$. Then $\operatorname{normDet}(f)$ is the absolute value of the determinant of the $m \times m$ matrix of $f : U \to f(U)$ in these bases. When $f$ is not injective, $\operatorname{normDet}(f) = 0$. A change of orthonormal basis multiplies the matrix by unitary matrices, whose determinants have absolute value $1$, so the value does not depend on the choice.

### Theorems and proofs

**Proposition (positivity of the tensor inner product).** For each $t \in E \otimes F$ with $t \ne 0$, $\langle t, t \rangle > 0$. So the form of the definition is an inner product on $E \otimes F$.

*Proof.* The element $t$ is a finite sum $\sum_k x_k \otimes y_k$. Let $E'$ be the span of the $x_k$ and $F'$ the span of the $y_k$. These are subspaces of finite dimension, and $t$ is the image of $s = \sum_k x_k \otimes y_k \in E' \otimes F'$ under the map $\iota$ induced by the two inclusions. The map $\iota$ preserves the inner product, because both sides of the formula of the definition are the same for $E', F'$ and for $E, F$. Choose orthonormal bases $(e_i)$ of $E'$ and $(f_j)$ of $F'$. The elements $e_i \otimes f_j$ form a basis of $E' \otimes F'$ by Volume 7, and they are orthonormal, since $\langle e_i \otimes f_j, e_k \otimes f_l \rangle = \langle e_i, e_k \rangle \langle f_j, f_l \rangle$. Write $s = \sum_{i, j} c_{ij} \, e_i \otimes f_j$. Then $\langle t, t \rangle = \langle s, s \rangle = \sum_{i, j} |c_{ij}|^2$, and this is positive because $s \ne 0$ (else $t = \iota(s) = 0$). The symmetry $\langle t', t \rangle = \overline{\langle t, t' \rangle}$ holds on pure tensors, so it holds everywhere by sesquilinearity. $\square$

The proof shows a general method: a statement about finitely many tensors reduces to finite dimensional subspaces, where orthonormal bases exist.

**Proposition (tensor products of isometries).** Let $f : E \to G$ and $g : F \to H$ be linear isometries. Then $f \otimes g : E \otimes F \to G \otimes H$ is a linear isometry. If $f$ and $g$ are linear isometric equivalences, then so is $f \otimes g$, with inverse $f^{-1} \otimes g^{-1}$. In particular, for subspaces $E' \subseteq E$ and $F' \subseteq F$, the map $E' \otimes F' \to E \otimes F$ induced by the inclusions is a linear isometry.

*Proof.* The two maps $(t, t') \mapsto \langle (f \otimes g) t, (f \otimes g) t' \rangle$ and $(t, t') \mapsto \langle t, t' \rangle$ are sesquilinear. On pure tensors they agree: $\langle f x \otimes g y, f x' \otimes g y' \rangle = \langle f x, f x' \rangle \langle g y, g y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$. Pure tensors span $E \otimes F$, so the two maps are equal. A linear map that preserves the inner product preserves the norm, so it is an isometry. For equivalences, $f^{-1} \otimes g^{-1}$ is an inverse on pure tensors, hence everywhere. The inclusions of subspaces are linear isometries, which gives the last claim. $\square$

::: mathlib
`TensorProduct.mapIsometry` · `Mathlib.Analysis.InnerProductSpace.TensorProduct`

The definition takes `f : E →ₗᵢ[𝕜] G` and `g : F →ₗᵢ[𝕜] H` and returns a linear isometry of the tensor products. The equivalence form is `TensorProduct.congrIsometry`, and the case of two submodules `E'` and `F'` is `TensorProduct.mapInclIsometry`.

<?decl TensorProduct.mapIsometry?>
:::

**Proposition (the canonical isometries).** The algebraic isomorphisms $E \otimes F \cong F \otimes E$, $\mathbb{K} \otimes E \cong E$ and $(E \otimes F) \otimes G \cong E \otimes (F \otimes G)$ of Volume 7 are linear isometric equivalences.

*Proof.* As in the last proof, it is enough to check that each map preserves the inner product of two pure tensors. For the swap, $\langle y \otimes x, y' \otimes x' \rangle = \langle y, y' \rangle \langle x, x' \rangle = \langle x \otimes y, x' \otimes y' \rangle$, because $\mathbb{K}$ is commutative. For the unit, $\langle a \otimes x, b \otimes y \rangle = \bar a b \langle x, y \rangle = \langle a x, b y \rangle$ for $a, b \in \mathbb{K}$. For the associativity, both sides give $\langle x, x' \rangle \langle y, y' \rangle \langle z, z' \rangle$ on $(x \otimes y) \otimes z$ and $(x' \otimes y') \otimes z'$, and these elements span. $\square$

**Proposition (norm of a tensor product of operators).** Let $f : E \to F$ and $g : G \to H$ be bounded linear maps. Then $f \otimes g$ is bounded, and $\lVert f \otimes g \rVert \le \lVert f \rVert \lVert g \rVert$.

*Proof.* Since $f \otimes g = (f \otimes 1_H) \circ (1_E \otimes g)$, it is enough to prove $\lVert (f \otimes 1_H) t \rVert \le \lVert f \rVert \lVert t \rVert$ for $t \in E \otimes H$, and the same bound for $1_E \otimes g$. Write $t = \sum_k x_k \otimes y_k$. Let $(h_j)$ be an orthonormal basis of the finite dimensional span of the $y_k$. Expand each $y_k$ in this basis and collect the terms: $t = \sum_j u_j \otimes h_j$ with $u_j \in E$. By the formula of the definition, $\langle u_j \otimes h_j, u_l \otimes h_l \rangle = \langle u_j, u_l \rangle \langle h_j, h_l \rangle$, which is $0$ for $j \ne l$. So $\lVert t \rVert^2 = \sum_j \lVert u_j \rVert^2$. The same computation for $(f \otimes 1_H) t = \sum_j f u_j \otimes h_j$ gives
$$\lVert (f \otimes 1_H) t \rVert^2 = \sum_j \lVert f u_j \rVert^2 \le \lVert f \rVert^2 \sum_j \lVert u_j \rVert^2 = \lVert f \rVert^2 \lVert t \rVert^2.$$
The case of $1_E \otimes g$ is symmetric. $\square$

The lemma `TensorProduct.norm_mapL_le` states the bound, and `ContinuousLinearMap.norm_rTensor_le` states the bound for $f \otimes 1$.

**Proposition (basis of an exterior power).** Let $E$ be a real inner product space of finite dimension, and let $(e_i)_{i \in I}$ be an orthonormal basis with $I$ totally ordered. Then $(e_S)$, for the subsets $S$ of $I$ with $n$ elements, is an orthonormal basis of $\Lambda^n E$.

*Proof.* The family $(e_S)$ is a basis of $\Lambda^n E$ by Volume 8. Let $S = \{ s_1 < \dots < s_n \}$ and $T = \{ t_1 < \dots < t_n \}$. By the definition, $\langle e_S, e_T \rangle = \det (\langle e_{s_i}, e_{t_j} \rangle)_{i, j}$. If $S = T$, the matrix is the identity, and the determinant is $1$. If $S \ne T$, some $s_i$ is not in $T$, so row $i$ of the matrix is zero, and the determinant is $0$. $\square$

The same computation proves that the bilinear form of the definition is positive definite: in the basis $(e_S)$ it has the identity matrix. With this, the formula `exteriorPower.inner_ιMulti_self` gives $\det G(v) \ge 0$ for each family $v$ of $n$ vectors, with equality exactly when $v_1 \wedge \dots \wedge v_n = 0$, that is, when $v$ is linearly dependent.

**Proposition (norm determinant and Gram matrix).** Let $f : U \to V$ be linear and let $(b_1, \dots, b_m)$ be an orthonormal basis of $U$. Then $\operatorname{normDet}(f)^2 = \det G(f b_1, \dots, f b_m)$.

*Proof.* First let $f$ be injective. Choose an orthonormal basis $(c_1, \dots, c_m)$ of $f(U)$, and let $M$ be the matrix with $f b_j = \sum_i M_{ij} c_i$. Then $\langle f b_j, f b_k \rangle = \sum_i \overline{M_{ij}} M_{ik}$, so $G(f b) = M^* M$, and $\det G(f b) = \overline{\det M} \det M = |\det M|^2 = \operatorname{normDet}(f)^2$. Now let $f$ be not injective. Then $\operatorname{normDet}(f) = 0$, and the vectors $f b_j$ are linearly dependent, so $\det G(f b) = 0$ by the lemma `Matrix.det_gram_ne_zero_iff_linearIndependent` of Section 4. $\square$

::: mathlib
`LinearMap.normDet_sq_eq_det_gram` · `Mathlib.Analysis.InnerProductSpace.NormDet`

The statement is an equality in `𝕜`: the cast of `f.normDet ^ 2` equals `(Matrix.gram 𝕜 (f <| b ·)).det` for `b : OrthonormalBasis ι 𝕜 U`. The proof uses `Matrix.gram_eq_conjTranspose_mul`, the identity $G = M^* M$ of the proof above.

<?decl LinearMap.normDet_sq_eq_det_gram?>
:::

**Proposition (norm determinant and adjoint).** Let $f : U \to V$ be bounded and let $V$ be complete. Then $\operatorname{normDet}(f)^2 = \det(f^* f)$, where $f^* : V \to U$ is the adjoint, with $\langle f^* y, x \rangle = \langle y, f x \rangle$.

*Proof.* With an orthonormal basis $(b_j)$ of $U$, the adjoint is $f^* y = \sum_j \langle f b_j, y \rangle b_j$. The entry $(j, k)$ of the matrix of $f^* f$ in the basis $(b_j)$ is $\langle b_j, f^* f b_k \rangle = \langle f b_j, f b_k \rangle$. So this matrix is $G(f b)$, and the last proposition gives the claim. $\square$

The lemma `ContinuousLinearMap.normDet_sq` states this for `f : U →L[𝕜] V` with `[CompleteSpace V]`. When $V$ also has finite dimension, the form for a linear map is `LinearMap.normDet_sq` of Section 6. Chapter 7 treats the adjoint of a bounded operator in general.

**Proposition (norm determinant and singular values).** Let $V$ have finite dimension. Let $\sigma_0 \ge \sigma_1 \ge \dots$ be the singular values of $f$, the square roots of the eigenvalues of $f^* f$ in decreasing order, followed by zeros. Then $\operatorname{normDet}(f) = \sigma_0 \sigma_1 \cdots \sigma_{m-1}$.

*Proof idea.* The map $f^* f$ on $U$ is symmetric and positive semidefinite. By the spectral theorem in finite dimension, which Chapter 7, Section 3 proves, it is diagonal in an orthonormal basis, with the diagonal entries $\sigma_0^2, \dots, \sigma_{m-1}^2$. So $\det(f^* f) = \prod_{i < m} \sigma_i^2$. The last proposition gives $\operatorname{normDet}(f)^2 = \prod_{i < m} \sigma_i^2$, and both sides of the claim are nonnegative. $\square$

::: mathlib
`LinearMap.normDet_eq_prod_singularValues` · `Mathlib.Analysis.InnerProductSpace.NormDet`

The singular values are `LinearMap.singularValues f : ℕ →₀ ℝ`, a sequence with finite support, indexed from $0$. The statement is `f.normDet = ∏ i ∈ Finset.range (finrank 𝕜 U), f.singularValues i` and needs `[FiniteDimensional 𝕜 V]`.

<?decl LinearMap.normDet_eq_prod_singularValues?>
:::

**Proposition (norm determinant as a volume factor).** Let $U$ and $V$ be real, with $U$ of dimension $m$, and let $\mu_H^m$ be the $m$-dimensional Hausdorff measure of Volume 13. For each linear map $f : U \to V$ and each set $s \subseteq U$, $\mu_H^m(f(s)) = \operatorname{normDet}(f) \, \mu_H^m(s)$.

*Proof idea.* If $f$ is not injective, then $f(s)$ lies in the subspace $f(U)$ of dimension less than $m$, so $\mu_H^m(f(s)) = 0$, and $\operatorname{normDet}(f) = 0$. If $f$ is injective, choose a linear isometric equivalence $\varphi : U \to f(U)$ from two orthonormal bases. Then $f = \varphi \circ h$ with $h = \varphi^{-1} \circ f : U \to U$, and $\operatorname{normDet}(f) = |\det h|$. An isometry preserves Hausdorff measure, and on $U$ the measure $\mu_H^m$ is an additive Haar measure, which a linear map $h$ multiplies by $|\det h|$. The scaling of a Haar measure is a standard result of measure theory, which Volume 18 treats. $\square$

::: mathlib
`LinearMap.hausdorffMeasure_image` · `Mathlib.Analysis.InnerProductSpace.NormDet`

The statement is `μH[finrank ℝ U] (f '' s) = ENNReal.ofReal f.normDet * μH[finrank ℝ U] s`, for Borel spaces $U$ and $V$ and any set `s`, measurable or not. The proof uses `Isometry.hausdorffMeasure_image` and `MeasureTheory.Measure.addHaar_image_linearMap`.

<?decl LinearMap.hausdorffMeasure_image?>
:::

### Examples

**Example.** In $\mathbb{R}^2 \otimes \mathbb{R}^2$, let $t = e_1 \otimes e_1 + e_2 \otimes e_2$. The four tensors $e_i \otimes e_j$ are orthonormal, so $\lVert t \rVert^2 = 1 + 1 = 2$. The tensor $t$ is not pure: in the basis $(e_i \otimes e_j)$, a pure tensor $x \otimes y$ has the coefficient matrix $(x_i y_j)$ of rank at most $1$, and $t$ has the identity matrix.

**Example.** Let $f : \mathbb{R}^2 \to \mathbb{R}^3$, $f(x, y) = (x, y, x + y)$. Then $f e_1 = (1, 0, 1)$ and $f e_2 = (0, 1, 1)$, so $G(f e) = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $\operatorname{normDet}(f) = \sqrt{3}$. The image of the unit square is a parallelogram in a plane of $\mathbb{R}^3$. Its area is the length of the cross product $(1, 0, 1) \times (0, 1, 1) = (-1, -1, 1)$, which is $\sqrt{3}$, as the volume factor predicts.

**Example.** In $\Lambda^2 \mathbb{R}^3$, let $v = (1, 0, 0)$ and $w = (1, 1, 0)$. Then $\lVert v \wedge w \rVert^2 = \det \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} = 1$. This is the squared area of the parallelogram on $v$ and $w$, with base $1$ and height $1$.

### The library around it

- `TensorProduct.instNormedAddCommGroup`: the norm $\sqrt{\langle t, t \rangle}$ on $E \otimes F$.
- `TensorProduct.commIsometry`: the isometric equivalence $E \otimes F \cong F \otimes E$.
- `TensorProduct.lidIsometry`: the isometric equivalence $\mathbb{K} \otimes E \cong E$.
- `TensorProduct.assocIsometry`: the isometric equivalence $(E \otimes F) \otimes G \cong E \otimes (F \otimes G)$.
- `exteriorPower.inner_ιMulti_self`: $\langle v_1 \wedge \dots \wedge v_n, v_1 \wedge \dots \wedge v_n \rangle = \det G(v)$.
- `ContinuousLinearMap.normDet_sq`: the cast of $\operatorname{normDet}(f)^2$ is $\det(f^* f)$ for a bounded $f$ into a complete space.

### Exercises

1. (A) Prove $\lVert x \otimes y \rVert = \lVert x \rVert \lVert y \rVert$ from the formula of the definition.
2. (B) Prove $\lVert f \otimes g \rVert = \lVert f \rVert \lVert g \rVert$. Hint: evaluate $f \otimes g$ on pure tensors.
3. (B) On $E \otimes E$, let $\tau$ be the swap. Prove that $\tau$ is self-adjoint with $\tau^2 = 1$, and that the symmetric and the antisymmetric tensors are orthogonal.
4. (A) Prove $\operatorname{normDet}(f) = 1$ for a linear isometry $f$ with the Gram matrix formula.
5. (B) Prove $\lVert v \wedge w \rVert \le \lVert v \rVert \lVert w \rVert$ in $\Lambda^2 E$, with equality exactly when $v \perp w$ or one vector is $0$.

### Notes and history

The determinant $\det G(v)$ is the Gram determinant. The tensor product here is not complete; its completion is the Hilbert tensor product. In geometric measure theory, the norm determinant is the Jacobian of the area formula.

### Reference

<?reference?>
