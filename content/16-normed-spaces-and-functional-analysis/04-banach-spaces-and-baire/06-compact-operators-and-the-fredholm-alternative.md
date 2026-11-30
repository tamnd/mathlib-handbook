---
title: Compact operators and the Fredholm alternative
kind: theory
modules:
  - Mathlib.Analysis.Normed.Operator.Compact.Basic
  - Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
  - Mathlib.Analysis.Normed.Module.Complemented
  - Mathlib.Analysis.Normed.Operator.Fredholm.Basic
explains:
  E3: [IsCompactOperator, IsCompactOperator.hasEigenvalue_or_mem_resolventSet]
  E2: [isCompactOperator_iff_isCompact_closure_image_ball, IsCompactOperator.continuous, IsCompactOperator.clm_comp, IsCompactOperator.comp_clm, IsCompactOperator.antilipschitz_of_not_hasEigenvalue, IsCompactOperator.hasEigenvalue_iff_mem_spectrum, Submodule.isTopCompl_iff_isCompl_isClosed, FredholmDecomposition, FredholmDecomposition.X₀, FredholmDecomposition.X₁, ContinuousLinearMap.FredholmPackage, ContinuousLinearMap.FredholmPackage.decDom, ContinuousLinearMap.FredholmPackage.decCodom, ContinuousLinearMap.IsFredholm.nonempty_fredholmPackage, ContinuousLinearMap.IsFredholm.of_isInvertible_restrict]
  E1: auto
lower:
  isCompactOperator_iff_isCompact_closure_image_ball: "the form of the E3 definition IsCompactOperator for normed spaces, by a scaling argument in Proposition 1"
  IsCompactOperator.continuous: "a two-line consequence of the E3 definition IsCompactOperator, part 2 of Proposition 1"
  IsCompactOperator.clm_comp: "a stability rule of the E3 definition IsCompactOperator, part 3 of Proposition 1"
  IsCompactOperator.comp_clm: "a stability rule of the E3 definition IsCompactOperator, part 3 of Proposition 1"
  IsCompactOperator.antilipschitz_of_not_hasEigenvalue: "the first step of the E3 theorem IsCompactOperator.hasEigenvalue_or_mem_resolventSet, proved as Lemma 3"
  IsCompactOperator.hasEigenvalue_iff_mem_spectrum: "a direct corollary of the E3 theorem IsCompactOperator.hasEigenvalue_or_mem_resolventSet"
  Submodule.isTopCompl_iff_isCompl_isClosed: "a short application of the bounded inverse theorem ContinuousLinearEquiv.ofBijective of Section 3"
  FredholmDecomposition: "a structure of data for ContinuousLinearMap.FredholmPackage, two complements with a finite dimensional part"
  FredholmDecomposition.X₀: "a field of the structure FredholmDecomposition, the finite dimensional part"
  FredholmDecomposition.X₁: "a field of the structure FredholmDecomposition, the part of finite codimension"
  ContinuousLinearMap.FredholmPackage: "a normal form of a Fredholm operator, an equivalent form of ContinuousLinearMap.IsFredholm by Proposition 7"
  ContinuousLinearMap.FredholmPackage.decDom: "a field of the structure ContinuousLinearMap.FredholmPackage"
  ContinuousLinearMap.FredholmPackage.decCodom: "a field of the structure ContinuousLinearMap.FredholmPackage"
  ContinuousLinearMap.IsFredholm.nonempty_fredholmPackage: "one direction of the equivalence of ContinuousLinearMap.IsFredholm and ContinuousLinearMap.FredholmPackage, part 1 of Proposition 7"
  ContinuousLinearMap.IsFredholm.of_isInvertible_restrict: "the converse criterion to ContinuousLinearMap.IsFredholm.nonempty_fredholmPackage, part 2 of Proposition 7"
families: []
requires: [V07, V13, V16.C02, V16.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Compact operators and the Fredholm alternative

### Overview

In finite dimension a linear map $T - \mu$ is injective if and only if it is surjective. In infinite dimension this fails: the right shift on $\ell^2$ is injective and not surjective. The compact operators are the operators that keep enough of the finite dimensional behaviour for the equivalence to hold again. A compact operator maps the unit ball into a set with compact closure, as an operator of finite rank does. The main theorem of this section is the Fredholm alternative: for a compact operator $T$ on a Banach space and a scalar $\mu \ne 0$, either the equation $Tx - \mu x = 0$ has a solution $x \ne 0$, or $T - \mu$ has a bounded inverse. The proof uses the lemma of Riesz of Chapter 3, Section 2. The section ends with the normal form of a Fredholm operator, the operators of Section 4 that are invertible up to finite dimensional spaces. In this section $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, and $B$ is the open unit ball of the domain.

### Definitions

**Definition (Compact operator).** Let $E$ and $F$ be normed spaces over $\mathbb{K}$. A linear map $T : E \to F$ is *compact* if the closure of $T(B)$ is compact.

An operator of finite rank is the model. If $T$ is bounded and $T(E)$ has finite dimension, then $T(B)$ is a bounded subset of a finite dimensional space, and its closure is compact by Chapter 3. The compact operators are the operators that are close to this model: a compact operator maps bounded sets to sets that are almost finite dimensional. The first properties are in Proposition 1: a compact operator is bounded, and the compact operators are stable under composition with bounded operators on each side.

::: mathlib
`IsCompactOperator` · `Mathlib.Analysis.Normed.Operator.Compact.Basic`

`IsCompactOperator f` is defined for a map `f : M₁ → M₂` of topological spaces with a zero: there is a compact set `K` whose preimage `f ⁻¹' K` is a neighbourhood of `0`. The definition does not need linearity or a norm. For linear maps between normed spaces it agrees with the definition above, by `isCompactOperator_iff_isCompact_closure_image_ball`. The compact operators form the submodule `compactOperator` of the continuous linear maps.

<?decl IsCompactOperator?>
:::

**Definition (Eigenvalue and spectrum).** Let $T$ be a bounded operator on a normed space $E$ and $\mu \in \mathbb{K}$. Then $\mu$ is an *eigenvalue* of $T$ if $Tx = \mu x$ for some $x \ne 0$. It is in the *resolvent set* of $T$ if $T - \mu$ is bijective with a bounded inverse. The *spectrum* of $T$ is the complement of the resolvent set.

Here $T - \mu$ is $T - \mu I$. Each eigenvalue is in the spectrum, since $T - \mu$ is then not injective. In finite dimension the spectrum is the set of eigenvalues. In a Banach space a bijective $T - \mu$ has a bounded inverse by the bounded inverse theorem of Section 3. In Mathlib the predicate is `Module.End.HasEigenvalue`, and `resolventSet` and `spectrum` are defined for each algebra. Chapter 9 studies the spectrum in a Banach algebra.

**Definition (Topological complements and Fredholm packages).** Two subspaces $M$ and $N$ of a normed space $E$ are *topological complements* if each $x \in E$ is $m + n$ for a unique pair $(m, n) \in M \times N$, and the map $M \times N \to E$, $(m, n) \mapsto m + n$, is a homeomorphism. A *Fredholm decomposition* of $E$ is a pair $(E_1, E_0)$ of topological complements with $E_0$ of finite dimension. A *Fredholm package* of an operator $u \in L(E, F)$ is a Fredholm decomposition $(E_1, E_0)$ of $E$, a Fredholm decomposition $(F_1, F_0)$ of $F$, and an isomorphism of normed spaces $\Phi : E_1 \to F_1$ such that $u(x_1 + x_0) = \Phi(x_1)$ for $x_1 \in E_1$ and $x_0 \in E_0$.

In a Fredholm package, the matrix of $u$ for the decompositions has $\Phi$ in one corner and $0$ elsewhere. So $\ker u = E_0$ and $u(E) = F_1$, and $u$ is invertible up to the finite dimensional spaces $E_0$ and $F_0$.

::: mathlib
`ContinuousLinearMap.FredholmPackage` · `Mathlib.Analysis.Normed.Operator.Fredholm.Basic`

A `FredholmPackage u` has the fields `decDom` and `decCodom`, of type `FredholmDecomposition`, the field `equiv : decDom.X₁ ≃L[𝕜] decCodom.X₁`, and the equation `eq_equiv` that writes `u` as the composite of the projection onto `X₁`, the equivalence and the inclusion. A `FredholmDecomposition 𝕜 E` has the fields `X₀` and `X₁`, the proof `isTopCompl` that they are topological complements, and `finite_X₀`. Mathlib works over topological vector spaces.

<?decl ContinuousLinearMap.FredholmPackage?>
:::

### Theorems and proofs

**Proposition (First properties).** Let $D$, $E$, $F$ and $G$ be normed spaces over $\mathbb{K}$ and $T : E \to F$ linear.

1. $T$ is compact if and only if the closure of $T(B(0, r))$ is compact for some $r > 0$, and then it is compact for each $r > 0$.
2. A compact $T$ is bounded.
3. If $T$ is compact, $A \in L(D, E)$ and $S \in L(F, G)$, then $ST$ and $TA$ are compact.

*Proof.* (1) $T(B(0, r)) = rT(B)$, and $y \mapsto ry$ is a homeomorphism of $F$ for $r > 0$, so it maps the closure of $T(B)$ onto the closure of $T(B(0, r))$. (2) A compact set is bounded, so $\|Tx\| \le C$ for $x \in B$, and $\|T\| \le C$. (3) $S$ maps the compact closure $K$ of $T(B)$ onto a compact set $S(K)$ that contains $ST(B)$. So the closure of $ST(B)$ is a closed subset of $S(K)$, and it is compact. Also $A(B) \subseteq B(0, \|A\| + 1)$, so $TA(B)$ is in $T(B(0, \|A\| + 1))$, whose closure is compact by (1). $\square$

::: mathlib
`isCompactOperator_iff_isCompact_closure_image_ball` · `Mathlib.Analysis.Normed.Operator.Compact.Basic`

For a semilinear `f : M₁ →ₛₗ[σ₁₂] M₂` from a seminormed space and `0 < r`, the lemma states `IsCompactOperator f ↔ IsCompact (closure (f '' ball 0 r))`. Part 2 is `IsCompactOperator.continuous`, and part 3 is `IsCompactOperator.clm_comp` for $ST$ and `IsCompactOperator.comp_clm` for $TA$.

<?decl isCompactOperator_iff_isCompact_closure_image_ball?>
:::

**Lemma (Bounded sequences).** Let $T : E \to F$ be compact and $(x_n)$ a bounded sequence in $E$. Then $(Tx_n)$ has a convergent subsequence.

*Proof.* Let $\|x_n\| < r$ for all $n$. The points $Tx_n$ lie in the closure $K$ of $T(B(0, r))$, which is compact by Proposition 1. A compact metric space is sequentially compact (Volume 13), so a subsequence converges in $K$. $\square$

**Lemma (Bounded below).** Let $T$ be a compact operator on a normed space $E$, and let $\mu \ne 0$ be a scalar that is not an eigenvalue of $T$. Then there is $c > 0$ with $\|Tx - \mu x\| \ge c\|x\|$ for all $x \in E$.

*Proof.* Suppose not. Then for each $n$ there is $x_n$ with $\|x_n\| = 1$ and $\|Tx_n - \mu x_n\| < 1/n$. By the lemma on bounded sequences a subsequence $Tx_{n_k}$ converges to some $y$. Then $\mu x_{n_k} = Tx_{n_k} - (Tx_{n_k} - \mu x_{n_k}) \to y$, so $x_{n_k} \to x = y/\mu$, and $\|x\| = 1$. By continuity $Tx - \mu x = \lim_k (Tx_{n_k} - \mu x_{n_k}) = 0$. So $\mu$ is an eigenvalue, against the hypothesis. $\square$

**Theorem (Fredholm alternative).** Let $E$ be a Banach space, $T$ a compact operator on $E$ and $\mu \ne 0$. Then $\mu$ is an eigenvalue of $T$, or $\mu$ is in the resolvent set of $T$.

*Proof.* Let $\mu$ be no eigenvalue, and put $S = T - \mu$. Then $S$ is injective, and by the lemma above $\|Sx\| \ge c\|x\|$ with $c > 0$.

Step 1: the ranges $R_n = S^n(E)$ are closed. By induction $\|S^nx\| \ge c^n\|x\|$. Let $S^nx_k \to y$. Then $\|x_k - x_l\| \le c^{-n}\|S^nx_k - S^nx_l\|$, so $(x_k)$ is a Cauchy sequence. It converges to some $x$ because $E$ is complete, and $y = S^nx \in R_n$.

Step 2: if $S$ is not surjective, then $R_{n+1} \ne R_n$ for each $n$. Since $S^{n+1}x = S^n(Sx)$, $R_{n+1} \subseteq R_n$. Let $z \notin R_1$. If $R_{n+1} = R_n$, then $S^nz = S^{n+1}w = S^n(Sw)$ for some $w$, and $S^n$ is injective, so $z = Sw \in R_1$. This is a contradiction.

Step 3: suppose that $S$ is not surjective. By Step 1 and Step 2, $R_{n+1}$ is a closed subspace of the normed space $R_n$, and it is not all of $R_n$. The lemma of Riesz (Chapter 3, Section 2) gives $x_n \in R_n$ with $\|x_n\| = 1$ and $\|x_n - y\| \ge 1/2$ for all $y \in R_{n+1}$. Let $m > n$. Then
$$Tx_n - Tx_m = \mu x_n + z, \qquad z = Sx_n - Sx_m - \mu x_m.$$
Here $Sx_n \in R_{n+1}$, $Sx_m \in R_{m+1} \subseteq R_{n+1}$ and $x_m \in R_m \subseteq R_{n+1}$, so $z \in R_{n+1}$. So $\|Tx_n - Tx_m\| = |\mu|\,\|x_n - (-z/\mu)\| \ge |\mu|/2$. The sequence $(x_n)$ is bounded and no subsequence of $(Tx_n)$ is a Cauchy sequence. This contradicts the lemma on bounded sequences. So $S$ is surjective.

Step 4: $S$ is bijective, and $\|S^{-1}y\| \le c^{-1}\|y\|$ by the bound of Step 1 with $n = 1$. So $S^{-1}$ is bounded, and $\mu$ is in the resolvent set. $\square$

::: mathlib
`IsCompactOperator.hasEigenvalue_or_mem_resolventSet` · `Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative`

`hasEigenvalue_or_mem_resolventSet (hT : IsCompactOperator T) (hμ : μ ≠ 0) : HasEigenvalue (T : End 𝕜 X) μ ∨ μ ∈ resolventSet 𝕜 T` for `T : X →L[𝕜] X` and `[CompleteSpace X]`. The field `𝕜` is any nontrivially normed field. Over such a field a vector need not have a multiple of norm $1$, so the proof uses `riesz_lemma_of_norm_lt` with vectors in a shell $1 \le \|x\| \le R$ in place of the unit sphere. The lemma `IsCompactOperator.antilipschitz_of_not_hasEigenvalue` is the lemma on bounded below operators, in the form `∃ K, AntilipschitzWith K (T - μ • 1)`.

<?decl IsCompactOperator.hasEigenvalue_or_mem_resolventSet?>
:::

**Corollary (Nonzero spectrum).** Let $T$ be a compact operator on a Banach space and $\mu \ne 0$. Then $\mu$ is in the spectrum of $T$ if and only if $\mu$ is an eigenvalue of $T$.

*Proof.* An eigenvalue is in the spectrum, since $T - \mu$ is not injective. Conversely, a point of the spectrum is not in the resolvent set, so it is an eigenvalue by the theorem. $\square$

**Proposition (Complements in a Banach space).** Let $M$ and $N$ be subspaces of a Banach space $E$. Then $M$ and $N$ are topological complements if and only if $E = M \oplus N$ as vector spaces and $M$ and $N$ are closed.

*Proof.* Let $M$ and $N$ be topological complements, and let $p : E \to N$ be the second coordinate of the inverse of the homeomorphism $M \times N \to E$. Then $p$ is continuous and $M = p^{-1}(0)$, so $M$ is closed, and in the same way $N$ is closed. Conversely, closed subspaces of $E$ are complete, so $M \times N$ is a Banach space. The map $(m, n) \mapsto m + n$ is linear, bounded and bijective, so its inverse is bounded by the bounded inverse theorem of Section 3. $\square$

::: mathlib
`Submodule.isTopCompl_iff_isCompl_isClosed` · `Mathlib.Analysis.Normed.Module.Complemented`

`IsTopCompl p q ↔ IsCompl p q ∧ IsClosed ↑p ∧ IsClosed ↑q` for subspaces of a complete normed space over a nontrivially normed field. The predicate `Submodule.IsTopCompl` is defined for each topological module, and `IsCompl` is the algebraic condition in the lattice of subspaces.

<?decl Submodule.isTopCompl_iff_isCompl_isClosed?>
:::

**Proposition (Fredholm packages).** Let $E$ and $F$ be Banach spaces and $u \in L(E, F)$. Recall from Section 4 that $u$ is *Fredholm* if $u(E)$ is closed and of finite codimension, $\ker u$ has finite dimension and a closed complement, and $u$ is strict: the map $E/\ker u \to u(E)$ is a homeomorphism.

1. Each Fredholm operator has a Fredholm package.
2. Let $E_1 \subseteq E$ and $F_1 \subseteq F$ be closed subspaces of finite codimension with $u(E_1) \subseteq F_1$, such that $u$ restricts to an isomorphism $E_1 \to F_1$. Then $u$ is Fredholm.

*Proof.* Two facts are used. (a) If $M$ is closed and $G$ has finite dimension, then $M + G$ is closed: it is the preimage, under the quotient map $E \to E/M$ of Section 1, of a finite dimensional subspace, which is closed by Chapter 3. (b) So a closed $M$ of finite codimension and an algebraic complement $G$ of $M$ are topological complements, by the proposition above.

(1) Let $E_1$ be a closed complement of $E_0 = \ker u$, and let $F_0$ be an algebraic complement of $F_1 = u(E)$, of finite dimension. By (b), $(E_1, E_0)$ and $(F_1, F_0)$ are Fredholm decompositions. The restriction $\Phi : E_1 \to F_1$ of $u$ is injective since $E_1 \cap \ker u = 0$, and surjective since $u(E) = u(E_1 + \ker u) = u(E_1)$. $E_1$ and $F_1$ are closed, so they are Banach spaces, and $\Phi^{-1}$ is bounded by the bounded inverse theorem. (2) $\ker u \cap E_1 = 0$, so $\ker u$ embeds into $E/E_1$ and has finite dimension, and $u(E) \supseteq F_1$ has finite codimension. With $G$ a finite dimensional complement of $E_1$, $u(E) = F_1 + u(G)$ is closed by (a). The map $E \to u(E)$ is a surjective bounded operator between Banach spaces, so it is open by the open mapping theorem, and $u$ is strict. Last, let $H$ be a finite dimensional complement of $E_1 + \ker u$. Then $E_1 + H$ is closed by (a), and it is an algebraic complement of $\ker u$, so it is a closed complement. $\square$

The proof of (2) is the usual way to show that an operator is Fredholm, and (1) is the usual way to use the hypothesis.

### Examples

**Example (Diagonal operators).** Let $(\lambda_n)$ be a sequence of scalars with $\lambda_n \to 0$, and let $T$ on $\ell^2$ be $T(x)_n = \lambda_nx_n$. The truncations $T_N$, with $T_N(x)_n = \lambda_nx_n$ for $n \le N$ and $0$ for $n > N$, have finite rank, and $\|T - T_N\| = \sup_{n > N}|\lambda_n| \to 0$. The compact operators into a Banach space form a closed set (Section 4), so $T$ is compact. Each $\lambda_n$ is an eigenvalue, with the unit vector $e_n$. Let $\mu \ne 0$ be different from all $\lambda_n$. Since $\lambda_n \to 0$, there is $\delta > 0$ with $|\lambda_n - \mu| \ge \delta$ for all $n$. So $(T - \mu)^{-1}$ is the diagonal operator with the entries $1/(\lambda_n - \mu)$, of norm at most $1/\delta$, and $\mu$ is in the resolvent set, as the Fredholm alternative says.

**Counterexample (The scalar $0$).** In the last example let $\lambda_n = 1/(n + 1)$. Then $T$ is injective, so $0$ is not an eigenvalue. But $T$ is not surjective: the vector $y$ with $y_n = 1/(n + 1)$ is in $\ell^2$, and the only solution of $Tx = y$ is $x = (1, 1, 1, \dots)$, which is not in $\ell^2$. So $0$ is in the spectrum without being an eigenvalue, and the hypothesis $\mu \ne 0$ of the theorem is necessary.

**Example (The identity of $\ell^2$).** The unit vectors $e_n$ of $\ell^2$ are in the closed unit ball, and $\|e_n - e_m\| = \sqrt 2$ for $n \ne m$. So no subsequence of $(e_n)$ converges, and by the lemma on bounded sequences the identity of $\ell^2$ is not compact.

**Example (A Fredholm package of the left shift).** Let $L$ on $\ell^2$ be $L(x_0, x_1, x_2, \dots) = (x_1, x_2, \dots)$. Then $\ker L$ is the span $E_0$ of $e_0$, and $L$ is surjective. Let $E_1$ be the closed subspace of the $x$ with $x_0 = 0$, $F_1 = \ell^2$ and $F_0 = 0$. The restriction $\Phi : E_1 \to \ell^2$ of $L$ is an isometric bijection, and $L(x) = \Phi(x - x_0e_0)$. This is a Fredholm package, with a kernel of dimension $1$ and a range of codimension $0$.

### The library around it

- `IsCompactOperator.continuous`: a compact linear operator between topological vector spaces is continuous.
- `IsCompactOperator.clm_comp`: the composite of a compact operator with a continuous linear map on the left is compact.
- `IsCompactOperator.comp_clm`: the composite with a continuous linear map on the right is compact.
- `IsCompactOperator.antilipschitz_of_not_hasEigenvalue`: the lemma on bounded below operators.
- `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`: the corollary on the nonzero spectrum.
- `FredholmDecomposition`: the structure of a Fredholm decomposition $(E_1, E_0)$.
- `FredholmDecomposition.X₀`: the finite dimensional part $E_0$ of a Fredholm decomposition.
- `FredholmDecomposition.X₁`: the part $E_1$ of finite codimension.
- `ContinuousLinearMap.FredholmPackage.decDom`: the decomposition of the domain in a Fredholm package.
- `ContinuousLinearMap.FredholmPackage.decCodom`: the decomposition of the codomain in a Fredholm package.
- `ContinuousLinearMap.IsFredholm.nonempty_fredholmPackage`: part 1 of the proposition on Fredholm packages, over topological vector spaces.
- `ContinuousLinearMap.IsFredholm.of_isInvertible_restrict`: part 2 of the proposition on Fredholm packages.

Section 4 of this chapter describes the rest of the library on complemented subspaces, compact operators and Fredholm operators, with the index and the openness of the set of Fredholm operators.

### Exercises

1. (A) Show that a bounded operator of finite rank between normed spaces is compact.
2. (A) Show with the lemma of Riesz that the identity of an infinite dimensional normed space is not compact.
3. (B) Let $T$ be a compact operator on a Banach space and $\mu \ne 0$. Show that $\ker(T - \mu)$ has finite dimension. Hint: $T$ is the identity times $\mu$ on this kernel.
4. (B) Let $T$ be the diagonal operator of the first example. Show that its spectrum is the closure of the set $\{\lambda_n\}$, and that it contains $0$.
5. (B) Prove fact (a) of the proof on Fredholm packages in detail: a closed subspace plus a finite dimensional subspace is closed.
6. (B) Give a Fredholm package of the right shift on $\ell^2$, and compare the dimensions of $E_0$ and $F_0$ with those for the left shift.
7. (C) Let $T$ be a compact operator on a Banach space and $\mu \ne 0$. Show that the range of $T - \mu$ is closed, also when $\mu$ is an eigenvalue. Hint: repeat the proof of the lemma on bounded below operators for unit vectors in a closed complement of the kernel.

### Notes and history

The alternative is named after Fredholm, who proved it for integral equations of the second kind, $f(s) - \lambda\int K(s, t)f(t)\,dt = g(s)$. The textbooks call the spectral theory of compact operators on Banach spaces the theory of Riesz, after the lemma that its proofs use. The proof of Mathlib follows a proof of Tao with a decreasing chain of ranges, the proof of this section, and adapts it to each nontrivially normed field.

### Reference

<?reference?>
