---
title: The tensoriality criterion
kind: theory
modules:
  - Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
explains:
  E3: [TensorialAt, TensorialAt.mkHom]
  E2: [TensorialAt.mkHom₂]
  E1: auto
lower:
  TensorialAt.mkHom₂: "the bilinear form of TensorialAt.mkHom, from TensorialAt.pointwise applied in each argument"
families: []
requires: [V23.C03, V23.C04, V23.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The tensoriality criterion

### Overview

Many objects of differential geometry are first defined as operations on sections. The difference of two covariant derivatives, the torsion and the derivative of a metric are examples from Section 4. Each of them is computed from derivatives of sections, so a priori its value at a point $x$ depends on the sections near $x$. The next step is always the same: one proves that the value depends only on the values of the sections at $x$. Then the operation is a field of linear maps, or of bilinear maps, on the fibers. Such a field is a tensor.

The tensoriality criterion does this step once for all cases. An operation that is additive and that commutes with the multiplication by functions depends only on the value of the section at the point. This section proves the criterion and constructs the linear map that the operation defines. Mathlib states the criterion at one point $x$. It asks for differentiability at $x$ only, and the values can lie in any vector space.

Throughout, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, $M$ is a manifold over $\mathbb{K}$ modelled on $(E, H, I)$, and $V \to M$ is a vector bundle with model fiber $F$ (Chapter 5). A *section* of $V$ is any map $\sigma$ with $\sigma(y) \in V_y$ for each $y \in M$, with no condition of continuity. The section $\sigma$ is *differentiable at $x$* if the map $y \mapsto (y, \sigma(y))$ into the total space is differentiable at $x$. A function $g : M \to \mathbb{K}$ acts on sections by $(g\sigma)(y) = g(y)\,\sigma(y)$. Let $A$ be a vector space over $\mathbb{K}$.

### Definitions

**Definition (Tensorial operation).** Let $\Phi$ be a map from the sections of $V$ to $A$, and let $x \in M$. The map $\Phi$ is *tensorial at $x$* if, for all sections $\sigma, \sigma'$ that are differentiable at $x$ and each function $g : M \to \mathbb{K}$ that is differentiable at $x$:

1. $\Phi(g\sigma) = g(x)\,\Phi(\sigma)$;
2. $\Phi(\sigma + \sigma') = \Phi(\sigma) + \Phi(\sigma')$.

The definition is the abstract form of the two rules that a difference of covariant derivatives satisfies. The rules ask nothing about sections that are not differentiable at $x$, because a covariant derivative gives no information about them.

The first properties follow from the two rules. The zero section and the constant function $0$ are differentiable, so $\Phi(0) = \Phi(0 \cdot 0) = 0 \cdot \Phi(0) = 0$. By induction on the number of terms, $\Phi(\sigma_1 + \dots + \sigma_k) = \Phi(\sigma_1) + \dots + \Phi(\sigma_k)$ for sections that are differentiable at $x$, because a sum of such sections is again differentiable at $x$. With a constant function $a$, rule 1 gives $\Phi(a\sigma) = a\,\Phi(\sigma)$.

::: mathlib
`TensorialAt` · `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`

`TensorialAt I F Φ x` is a structure in `Prop` with the fields `smul` and `add`. The map `Φ` has the type `(Π x : M, V x) → A`, and differentiability of a section `σ` at `x` is `MDiffAt (T% σ) x`, notation for `MDifferentiableAt` of the map into the total space. No topology on `A` is needed. `TensorialAt.zero` and `TensorialAt.sum` are the first properties, under `[VectorBundle 𝕜 F V]`.

<?decl TensorialAt?>
<?decl TensorialAt.zero?>
<?decl TensorialAt.sum?>
:::

To pass from vectors to sections, the construction needs a section with a given value. Let $t$ be the trivialization of $V$ at $x$, and let $v \in V_x$. Write $t(x, v) = (x, w)$ with $w \in F$. The *extension* of $v$ is the section $\tilde v(y) = t^{-1}(y, w)$ for $y$ in the base set of $t$, and $\tilde v(y) = 0$ elsewhere. Then $\tilde v(x) = v$, and $\tilde v$ is constant in the trivialization $t$ near $x$, so it is differentiable at $x$.

**Definition (The linear map of a tensorial operation).** Let $\Phi$ be tensorial at $x$. The map $L_\Phi : V_x \to A$ is $L_\Phi(v) = \Phi(\tilde v)$.

The value $L_\Phi(v)$ uses one particular section with the value $v$ at $x$. The theorem below shows that every other differentiable section with this value gives the same result. So $L_\Phi$ does not depend on the choice of the extension, and it is the field of linear maps that $\Phi$ defines at $x$.

::: mathlib
`TensorialAt.mkHom` · `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`

`TensorialAt.mkHom Φ x hΦ` is a continuous linear map `V x →L[𝕜] A`. It needs `[CompleteSpace 𝕜]`, `[FiniteDimensional 𝕜 F]`, `[ContMDiffVectorBundle 1 F V I]`, and a topology on `A` with `[IsTopologicalAddGroup A]` and `[ContinuousSMul 𝕜 A]`. The extension $\tilde v$ is `FiberBundle.extend F v`, and `TensorialAt.mkHom_apply_eq_extend` is the definition. `TensorialAt.mkHom_apply` is the main property: `mkHom Φ x hΦ (σ x) = Φ σ` for each `σ` that is differentiable at `x`.

<?decl TensorialAt.mkHom?>
<?decl TensorialAt.mkHom_apply?>
<?decl TensorialAt.mkHom_apply_eq_extend?>
<?decl FiberBundle.extend?>
:::

**Definition (The bilinear map of a tensorial operation).** Let $V'$ be a second vector bundle over $M$ with fiber $F'$. Let $\Phi$ be a map from pairs of sections to $A$ that is tensorial at $x$ in each argument when the other argument is differentiable at $x$. The map $B_\Phi : V_x \times V'_x \to A$ is $B_\Phi(v, w) = \Phi(\tilde v, \tilde w)$. It is the form of the construction for operations with two arguments, such as the torsion.

### Theorems and proofs

The proof has two steps. The first step shows that $\Phi(\sigma)$ depends only on the germ of $\sigma$ at $x$. The second step writes $\sigma$ near $x$ in a local frame and uses the two rules to reduce $\Phi(\sigma)$ to the coefficients at $x$.

**Lemma (Locality).** Let $\Phi$ be tensorial at $x$, and let $\sigma, \sigma'$ be differentiable at $x$ with $\sigma = \sigma'$ on a neighbourhood of $x$. Then $\Phi(\sigma) = \Phi(\sigma')$.

*Proof.* Let $\chi(y) = 1$ if $\sigma(y) = \sigma'(y)$, and $\chi(y) = 0$ otherwise. Then $\chi = 1$ on a neighbourhood of $x$, so $\chi$ is differentiable at $x$ with $\chi(x) = 1$. At each point $y$, $\chi(y)\,\sigma(y) = \chi(y)\,\sigma'(y)$: both sides are $\sigma(y) = \sigma'(y)$ if $\chi(y) = 1$, and both are $0$ if $\chi(y) = 0$. So $\chi\sigma = \chi\sigma'$, and by rule 1,
$$\Phi(\sigma) = \chi(x)\,\Phi(\sigma) = \Phi(\chi\sigma) = \Phi(\chi\sigma') = \chi(x)\,\Phi(\sigma') = \Phi(\sigma'). \qquad \square$$

The function $\chi$ need not be continuous away from $x$. A textbook proof uses a smooth bump function in its place. The definition of tensoriality asks for differentiability at $x$ only, so the indicator function is enough, and no partition of unity is needed.

**Lemma (Pointwise dependence).** Let $\mathbb{K}$ be complete, let $F$ have finite dimension, and let $V$ be a $C^1$ vector bundle. Let $\Phi$ be tensorial at $x$, and let $\sigma, \sigma'$ be differentiable at $x$ with $\sigma(x) = \sigma'(x)$. Then $\Phi(\sigma) = \Phi(\sigma')$.

*Proof.* Let $t$ be the trivialization at $x$, with base set $U$, and let $b_1, \dots, b_r$ be a basis of $F$. The *local frame* of $t$ is the family of sections $s_i(y) = t^{-1}(y, b_i)$ for $y \in U$, and $s_i(y) = 0$ elsewhere. For $y \in U$ the vectors $s_1(y), \dots, s_r(y)$ form a basis of $V_y$. Let $c_i(y) : V_y \to \mathbb{K}$ be the $i$-th coordinate in this basis, and $c_i(y) = 0$ for $y \notin U$. Three facts hold.

1. Each $s_i$ is differentiable at $x$. The charts of the total space over points near $x$ are built from $t$ (Chapter 5, Section 3), and in $t$ the section $s_i$ reads $y \mapsto (y, b_i)$ on $U$.
2. If $\sigma$ is differentiable at $x$, then the function $y \mapsto c_i(y)(\sigma(y))$ is differentiable at $x$. In the same charts, $\sigma$ reads $y \mapsto (y, \sigma_t(y))$ with $\sigma_t : U \to F$ differentiable at $x$, and $c_i(y)(\sigma(y))$ is the $i$-th coordinate of $\sigma_t(y)$ in the basis $(b_i)$, a continuous linear function of $\sigma_t(y)$.
3. On $U$, $\sigma = \sum_i c_i(\sigma)\, s_i$, where $c_i(\sigma)$ is the function $y \mapsto c_i(y)(\sigma(y))$. This is the expansion of $\sigma(y)$ in the basis $(s_i(y))$.

By 1 and 2, each term $c_i(\sigma)\,s_i$ is differentiable at $x$, and so is their sum. By 3 and the lemma on locality, then by the sum property and rule 1,
$$\Phi(\sigma) = \Phi\Bigl(\sum_i c_i(\sigma)\, s_i\Bigr) = \sum_i \Phi\bigl(c_i(\sigma)\, s_i\bigr) = \sum_i c_i(x)(\sigma(x))\, \Phi(s_i).$$
The same computation for $\sigma'$ gives $\sum_i c_i(x)(\sigma'(x))\,\Phi(s_i)$. The two sums are equal because $\sigma(x) = \sigma'(x)$. $\square$

The finite dimension of $F$ enters in fact 3: the proof needs a finite frame, so that the sum property applies. Mathlib proves facts 1 and 2 for every trivialization of the atlas, not only for the trivialization at $x$, and for this it asks for a $C^1$ bundle.

**Theorem (Tensor characterization lemma).** Let $\mathbb{K}$ be complete, let $F$ have finite dimension, let $V$ be a $C^1$ vector bundle, and let $A$ be a topological vector space. Let $\Phi$ be tensorial at $x$. Then $L_\Phi : V_x \to A$ is a continuous linear map, and
$$L_\Phi(\sigma(x)) = \Phi(\sigma)$$
for each section $\sigma$ that is differentiable at $x$. It is the only map $V_x \to A$ with this property.

*Proof.* Let $\sigma$ be differentiable at $x$. The extension $\widetilde{\sigma(x)}$ is differentiable at $x$ and has the value $\sigma(x)$ at $x$. By the lemma on pointwise dependence, $L_\Phi(\sigma(x)) = \Phi(\widetilde{\sigma(x)}) = \Phi(\sigma)$.

Linearity. Let $v_1, v_2 \in V_x$. The sections $\tilde v_1 + \tilde v_2$ and $\widetilde{v_1 + v_2}$ are differentiable at $x$ and have the same value $v_1 + v_2$ at $x$. By pointwise dependence and rule 2,
$$L_\Phi(v_1 + v_2) = \Phi(\tilde v_1 + \tilde v_2) = \Phi(\tilde v_1) + \Phi(\tilde v_2) = L_\Phi(v_1) + L_\Phi(v_2).$$
For $a \in \mathbb{K}$, the sections $a\tilde v$ and $\widetilde{av}$ agree at $x$, and rule 1 with the constant function $a$ gives $L_\Phi(av) = \Phi(a\tilde v) = a\,L_\Phi(v)$.

Continuity. The trivialization at $x$ gives an isomorphism of topological vector spaces $V_x \cong F$, so $V_x$ has finite dimension and is Hausdorff. Choose a basis $e_1, \dots, e_r$ of $V_x$ with coordinate functions $\lambda_1, \dots, \lambda_r$. These are continuous, because all linear functionals on a finite-dimensional normed space are continuous (Volume 16, Chapter 3, Section 1). Then $L_\Phi(v) = \sum_i \lambda_i(v)\, L_\Phi(e_i)$, and this is continuous in $v$ because addition and scalar multiplication are continuous on $A$.

Uniqueness. Let $L' : V_x \to A$ satisfy $L'(\sigma(x)) = \Phi(\sigma)$ for each $\sigma$ that is differentiable at $x$. For $v \in V_x$ take $\sigma = \tilde v$. Then $L'(v) = \Phi(\tilde v) = L_\Phi(v)$. $\square$

The topology on $A$ is used only for continuity. If $A$ is the fiber $W_x$ of a second bundle, the theorem gives an element of $L(V_x, W_x)$ at each point, so a section of the bundle of linear maps. The theorem does not say that this section is smooth. Smoothness depends on $\Phi$ at all points, and it needs a separate argument in each application.

**Proposition (Bilinear operations).** Let $V$ and $V'$ satisfy the hypotheses of the theorem, with fibers $F$ and $F'$. Let $\Phi$ be tensorial at $x$ in each argument when the other argument is differentiable at $x$. Then $B_\Phi$ is a continuous bilinear map, and $B_\Phi(\sigma(x), \tau(x)) = \Phi(\sigma, \tau)$ for all $\sigma, \tau$ that are differentiable at $x$.

*Proof.* Let $\sigma, \sigma', \tau, \tau'$ be differentiable at $x$ with $\sigma(x) = \sigma'(x)$ and $\tau(x) = \tau'(x)$. Pointwise dependence in the first argument gives $\Phi(\sigma, \tau) = \Phi(\sigma', \tau)$, and in the second argument it gives $\Phi(\sigma', \tau) = \Phi(\sigma', \tau')$. With $\sigma' = \widetilde{\sigma(x)}$ and $\tau' = \widetilde{\tau(x)}$ this is the formula. Bilinearity follows as linearity in the theorem, one argument at a time. A bilinear map on finite-dimensional spaces is continuous by the argument of the theorem applied to a basis of each factor. $\square$

::: mathlib
`TensorialAt.mkHom₂` · `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`

`TensorialAt.mkHom₂ Φ x hΦ₁ hΦ₂` is a map `V x →L[𝕜] V' x →L[𝕜] A`. The hypothesis `hΦ₁` says that `(Φ · τ)` is tensorial at `x` for each `τ` that is differentiable at `x`, and `hΦ₂` says the same in the second argument. `TensorialAt.pointwise₂` is the step of the proof, and `TensorialAt.mkHom₂_apply` is the formula. The continuity comes from `IsBilinearMap.toContinuousBilinearMap`.

<?decl TensorialAt.mkHom₂?>
<?decl TensorialAt.pointwise₂?>
<?decl TensorialAt.mkHom₂_apply?>
<?decl IsBilinearMap.toContinuousBilinearMap?>
:::

### Examples

**Example (Evaluation).** Let $\lambda : V_x \to A$ be a continuous linear map and put $\Phi(\sigma) = \lambda(\sigma(x))$. Then $\Phi(g\sigma) = \lambda(g(x)\sigma(x)) = g(x)\,\Phi(\sigma)$ and $\Phi$ is additive, even on sections that are not differentiable. So $\Phi$ is tensorial at $x$, and $L_\Phi(v) = \lambda(\tilde v(x)) = \lambda(v)$. Every tensorial operation has this form on the differentiable sections, by the theorem.

**Counterexample (A derivative is not tensorial).** Let $M = \mathbb{R}$ and let $V = \mathbb{R} \times \mathbb{R}$ be the trivial bundle, so that a section is a function $s : \mathbb{R} \to \mathbb{R}$. Put $\Phi(s) = s'(0)$ if $s$ is differentiable at $0$, and $\Phi(s) = 0$ otherwise. Rule 2 holds. Rule 1 fails: for $s = 1$ and $g(y) = y$, the product rule gives $\Phi(gs) = g'(0)\,s(0) + g(0)\,s'(0) = 1$, but $g(0)\,\Phi(s) = 0$. The conclusion of the theorem fails too: the sections $0$ and $g$ agree at $0$, but $\Phi(0) = 0$ and $\Phi(g) = 1$. So rule 1 cannot be dropped.

**Example (The difference of two covariant derivatives).** Let $\nabla$ and $\nabla'$ be covariant derivatives on $V$, and put $\Phi(\sigma) = \nabla\sigma(x) - \nabla'\sigma(x)$, with values in $A = L(T_xM, V_x)$. Part 4 of the theorem on operations of Section 4 says that $\Phi$ is additive on differentiable sections and that $\Phi(g\sigma) = g(x)\,\Phi(\sigma)$. So $\Phi$ is tensorial at $x$. The theorem gives the continuous linear map $L_\Phi : V_x \to L(T_xM, V_x)$ with $L_\Phi(\sigma(x)) = \nabla\sigma(x) - \nabla'\sigma(x)$. This is the field of linear maps of the theorem on differences in Section 4, and Mathlib defines `CovariantDerivative.difference` with `TensorialAt.mkHom` in this way.

**Example (The torsion).** Let $\nabla$ be a covariant derivative on $TM$. The theorem on the torsion in Section 4 shows that $(X, Y) \mapsto T(X, Y)(x)$ is additive in each argument and satisfies $T(gX, Y) = g\,T(X, Y) = T(X, gY)$. So it is tensorial at $x$ in each argument, and the proposition on bilinear operations gives a continuous bilinear map $T_x : T_xM \times T_xM \to T_xM$ with $T_x(X(x), Y(x)) = T(X, Y)(x)$. Mathlib defines `CovariantDerivative.torsion` with `TensorialAt.mkHom₂`, and it defines `CovariantDerivative.derivMetricTensor` in the same way.

### The library around it

The two lemmas of the proof are `TensorialAt.local` and `TensorialAt.pointwise`. The proof of the second one uses the local frame `Bundle.Trivialization.localFrame` of a trivialization, its coefficients `Bundle.Trivialization.localFrameCoeff`, and the expansion `Bundle.Trivialization.eventually_eq_localFrame_sum_coeff_smul`. Section 1 of this chapter introduces local frames.

- `TensorialAt.local`: a tensorial operation takes the same value on two differentiable sections that agree near `x`.
- `TensorialAt.pointwise`: a tensorial operation takes the same value on two differentiable sections that agree at `x`.
- `FiberBundle.mdifferentiableAt_extend`: the extension `FiberBundle.extend F v` of a vector `v` of the fiber is differentiable at its base point.

::: mathlib
`TensorialAt.pointwise` · `Mathlib.Geometry.Manifold.VectorBundle.Tensoriality`

`TensorialAt.local` has no hypothesis on the bundle, and its proof uses the indicator function of the lemma on locality. `TensorialAt.pointwise` needs `[CompleteSpace 𝕜]`, `[FiniteDimensional 𝕜 F]` and `[ContMDiffVectorBundle 1 F V I]`, as in the lemma on pointwise dependence.

<?decl TensorialAt.local?>
<?decl TensorialAt.pointwise?>
<?decl FiberBundle.mdifferentiableAt_extend?>
<?decl Bundle.Trivialization.eventually_eq_localFrame_sum_coeff_smul?>
:::

### Exercises

1. (A) Let $\Phi$ and $\Psi$ be tensorial at $x$ with values in $A$, and let $\mu : A \to A'$ be linear. Show that $\Phi + \Psi$ and $\mu \circ \Phi$ are tensorial at $x$, and compute $L_{\Phi + \Psi}$ and $L_{\mu \circ \Phi}$.
2. (A) Let $\Phi$ be tensorial at $x$. Show that $\Phi(-\sigma) = -\Phi(\sigma)$ for each $\sigma$ that is differentiable at $x$.
3. (B) Let $X$ be a $C^1$ vector field on $\mathbb{R}^n$, and put $\Phi(Y) = [X, Y](x)$ on the vector fields $Y$ that are differentiable at $x$. Show that $\Phi$ is tensorial at $x$ if and only if $X(x) = 0$, and that then $L_\Phi(v) = -DX(x)\,v$. Hint: $[X, gY] = (Xg)\,Y + g\,[X, Y]$, and $[X, Y](x) = DY(x)\,X(x) - DX(x)\,Y(x)$.
4. (B) In the lemma on locality, the section $\chi\sigma$ is used in rule 1. Show that $\chi\sigma$ is differentiable at $x$, and give an example where $\chi$ is not continuous at some point $y \neq x$.
5. (B) Let $V = M \times \mathbb{K}^r$ be the trivial bundle, with the constant sections $e_1, \dots, e_r$ of the standard basis, and let $\Phi$ be tensorial at $x$. Write a section as $\sigma = \sum_i \sigma_i e_i$. Show without the lemma on locality that $\Phi(\sigma) = \sum_i \sigma_i(x)\,\Phi(e_i)$ for each $\sigma$ that is differentiable at $x$. Hint: the functions $\sigma_i$ are differentiable at $x$.
6. (C) Let $\nabla$ be a covariant derivative on $V$ that maps smooth sections to smooth sections, and let $X, Y$ be smooth vector fields. For smooth $\sigma$ put $R(\sigma) = \nabla_X\nabla_Y\sigma - \nabla_Y\nabla_X\sigma - \nabla_{[X, Y]}\sigma$. Show that $R(g\sigma) = g\,R(\sigma)$ for each smooth function $g$. Hint: expand each term with rule 2 of Section 4. The terms with derivatives of $g$ cancel because $[X, Y]g = X(Yg) - Y(Xg)$.

### Notes and history

The theorem is often called the tensor characterization lemma. Textbooks state it for operations that are linear over the ring of smooth functions on the whole manifold, and they prove locality with a bump function. The pointwise form here asks less: the rules hold at one point and for germs of differentiable functions. The Mathlib file proves the criterion in this form so that it applies to covariant derivatives, whose rules hold only for sections that are differentiable at the point.

### Reference

<?reference?>
