---
title: The Riesz representation theorem
kind: theory
modules:
  - Mathlib.Analysis.InnerProductSpace.Dual
  - Mathlib.Analysis.InnerProductSpace.LaxMilgram
  - Mathlib.Analysis.Normed.Operator.NormedSpace
  - Mathlib.Analysis.InnerProductSpace.LinearPMap
explains:
  E3: [InnerProductSpace.toDualMap, InnerProductSpace.toDual, IsCoercive.continuousLinearEquivOfBilin, LinearPMap.adjoint]
  E2: [InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply, InnerProductSpace.continuousLinearMapOfBilin, InnerProductSpace.continuousLinearMapOfBilin_apply, IsCoercive, IsCoercive.bounded_below, IsCoercive.ker_eq_bot, IsCoercive.isClosed_range, IsCoercive.range_eq_top, IsCoercive.continuousLinearEquivOfBilin_apply, IsCoercive.unique_continuousLinearEquivOfBilin, LinearPMap.IsFormalAdjoint, LinearPMap.adjoint_isFormalAdjoint, IsSelfAdjoint.isClosed, ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense]
  E1: auto
lower:
  LinearPMap.IsFormalAdjoint: "the predicate behind LinearPMap.adjoint, an identity of inner products on two domains"
  LinearPMap.adjoint_isFormalAdjoint: "the defining identity of LinearPMap.adjoint, restated as a formal adjoint"
  IsSelfAdjoint.isClosed: "a direct consequence of LinearPMap.adjoint_isClosed"
  ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense: "the compatibility of LinearPMap.adjoint with ContinuousLinearMap.adjoint, by uniqueness of the adjoint"
families: []
requires: [V07, V16.C01, V16.C02, V16.C04, V16.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Riesz representation theorem

### Overview

Each vector $y$ of an inner product space gives a bounded functional $\langle y, \cdot \rangle$ of norm $\|y\|$. The theorem of Riesz says that in a Hilbert space each bounded functional has this form for exactly one $y$. So a Hilbert space is its own dual, up to the complex conjugation that comes from the convention of the inner product. The proof uses the orthogonal projection of Section 1 onto the kernel of the functional. A consequence for bilinear forms is the theorem of Lax and Milgram, which gives the existence and uniqueness of weak solutions of elliptic equations.

### Definitions

**Definition (Riesz map).** For an inner product space $E$ over $\mathbb{K}$, the *Riesz map* $R : E \to E^*$ is $R(y) = \langle y, \cdot \rangle$.

By Chapter 6, Section 1, $R(y)$ is bounded with $\|R(y)\| = \|y\|$. The map $R$ is additive and $R(cy) = \bar{c}R(y)$, so it is conjugate linear over $\mathbb{C}$ and linear over $\mathbb{R}$.

::: mathlib
`InnerProductSpace.toDualMap` · `Mathlib.Analysis.InnerProductSpace.Dual`

`toDualMap 𝕜 E : E →ₗᵢ⋆[𝕜] StrongDual 𝕜 E` is the Riesz map as a conjugate linear isometry; the star in the arrow marks the conjugation. It exists for each inner product space, complete or not. The values are given by `toDualMap_apply_apply : toDualMap 𝕜 E x y = ⟪x, y⟫_𝕜`.

<?decl InnerProductSpace.toDualMap?>
:::

**Definition (coercive form).** A bounded bilinear form $B$ on a real normed space $E$ is *coercive* if there is $C > 0$ with $B(u, u) \ge C\|u\|^2$ for each $u$.

::: mathlib
`IsCoercive` · `Mathlib.Analysis.Normed.Operator.NormedSpace`

`IsCoercive B` for `B : E →L[ℝ] E →L[ℝ] ℝ` is `∃ C, 0 < C ∧ ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u`. A bounded bilinear form is a bounded linear map into the bounded linear functionals, as in Chapter 2.

<?decl IsCoercive?>
:::

### Theorems and proofs

**Theorem (Riesz representation).** Let $E$ be a Hilbert space and $f \in E^*$. There is a unique $y \in E$ with $f(x) = \langle y, x \rangle$ for each $x$, and $\|y\| = \|f\|$. So $R$ is a conjugate linear isometry of $E$ onto $E^*$.

*Proof.* Uniqueness: if $\langle y, x \rangle = \langle y', x \rangle$ for each $x$, take $x = y - y'$. If $f = 0$, take $y = 0$. Otherwise $K = \ker f$ is a closed subspace different from $E$, so $K^\perp \ne \{0\}$ by Section 1. Pick $z \in K^\perp$ with $z \ne 0$. For each $x$, $f(z)x - f(x)z \in K$, since $f$ of it is $0$. So
$$0 = \langle z, f(z)x - f(x)z \rangle = f(z)\langle z, x \rangle - f(x)\|z\|^2.$$
Hence $f(x) = \langle y, x \rangle$ with $y = \overline{f(z)}\,z/\|z\|^2$, since $\langle y, x \rangle = f(z)\langle z, x \rangle/\|z\|^2$. The norm equality is the norm of $R(y)$. $\square$

::: mathlib
`InnerProductSpace.toDual` · `Mathlib.Analysis.InnerProductSpace.Dual`

`toDual 𝕜 E : E ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 E` for a complete `E`. It is `LinearIsometryEquiv.ofSurjective (toDualMap 𝕜 E)`, and the proof of surjectivity is the proof of the text: a nonzero `z` in `(ker ℓ).orthogonal` and the vector `(conj (ℓ z) / ⟪z, z⟫) • z`. The two directions are `toDual_apply_apply : toDual 𝕜 E x y = ⟪x, y⟫_𝕜` and `toDual_symm_apply : ⟪(toDual 𝕜 E).symm y, x⟫_𝕜 = y x`.

<?decl InnerProductSpace.toDual?>
:::

**Corollary (sesquilinear forms).** Let $E$ be a Hilbert space and $B : E \times E \to \mathbb{K}$ conjugate linear in the first argument, linear in the second, with $|B(v, w)| \le M\|v\|\,\|w\|$. There is a unique bounded operator $A$ with $B(v, w) = \langle Av, w \rangle$, and $\|A\| \le M$.

*Proof.* For fixed $v$, $w \mapsto B(v, w)$ is in $E^*$ with norm at most $M\|v\|$. Let $Av$ be the vector that represents it. Uniqueness in the theorem gives linearity: $A(av + bv')$ and $aAv + bAv'$ both represent $\bar{a}B(v, \cdot) + \bar{b}B(v', \cdot)$, because $\langle aAv, w \rangle = \bar{a}\langle Av, w \rangle$. Also $\|Av\| = \|B(v, \cdot)\| \le M\|v\|$. $\square$

In Mathlib this is `InnerProductSpace.continuousLinearMapOfBilin B : E →L[𝕜] E` for `B : E →L⋆[𝕜] E →L[𝕜] 𝕜`, with `continuousLinearMapOfBilin_apply : ⟪continuousLinearMapOfBilin B v, w⟫_𝕜 = B v w`.

**Theorem (Lax-Milgram).** Let $E$ be a real Hilbert space and $B$ a bounded coercive bilinear form on $E$. For each $f \in E^*$ there is a unique $u \in E$ with $B(u, w) = f(w)$ for each $w$, and $\|u\| \le \|f\|/C$.

*Proof.* Let $A$ be the operator of the corollary, with $B(v, w) = \langle Av, w \rangle$. Coercivity and Cauchy-Schwarz give $C\|v\|^2 \le B(v, v) = \langle Av, v \rangle \le \|Av\|\,\|v\|$, so $\|Av\| \ge C\|v\|$. Then $A$ is injective, and its range is closed: if $Av_n \to y$, then $(v_n)$ is Cauchy, $v_n \to v$ and $Av = y$. If $z \perp \operatorname{range} A$, then $0 = \langle Az, z \rangle \ge C\|z\|^2$, so $z = 0$, and the range is dense by Section 1. So $A$ is a bijection with $\|A^{-1}y\| \le \|y\|/C$. Given $f$, let $y$ represent it and $u = A^{-1}y$. Then $B(u, w) = \langle y, w \rangle = f(w)$, and $\|u\| \le \|y\|/C = \|f\|/C$. If $u'$ is a second solution, $B(u - u', \cdot) = 0$, and $C\|u - u'\|^2 \le B(u - u', u - u') = 0$. $\square$

::: mathlib
`IsCoercive.continuousLinearEquivOfBilin` · `Mathlib.Analysis.InnerProductSpace.LaxMilgram`

`hB.continuousLinearEquivOfBilin : V ≃L[ℝ] V` for a coercive `B` on a real Hilbert space `V`. It is the operator $A$ of the proof as an isomorphism, with `continuousLinearEquivOfBilin_apply : ⟪hB.continuousLinearEquivOfBilin v, w⟫_ℝ = B v w` and uniqueness `unique_continuousLinearEquivOfBilin`. The steps of the proof are `IsCoercive.bounded_below`, `IsCoercive.ker_eq_bot`, `IsCoercive.isClosed_range` and `IsCoercive.range_eq_top`. The solution $u$ of the theorem is `hB.continuousLinearEquivOfBilin.symm ((toDual ℝ V).symm f)`.

<?decl IsCoercive.continuousLinearEquivOfBilin?>
:::

The Riesz representation also gives the adjoint of a map that is defined only on a subspace. Such maps are the differential operators of analysis, which are not bounded.

**Definition (adjoint of a densely defined map).** Let $E$ be a Hilbert space, $F$ an inner product space, $D \subseteq E$ a dense subspace and $T : D \to F$ linear. The *domain of the adjoint* is the set $D^*$ of $y \in F$ for which $x \mapsto \langle y, Tx \rangle$ is bounded on $D$. For $y \in D^*$, the *adjoint* $T^*y \in E$ is the unique vector with
$$\langle T^*y, x \rangle = \langle y, Tx \rangle \quad \text{for each } x \in D.$$

The definition is correct, by these steps. For $y \in D^*$, the functional $x \mapsto \langle y, Tx \rangle$ is bounded on the dense subspace $D$, so it extends to a unique bounded functional on $E$, by uniform continuity. The theorem of Riesz represents this extension by a vector $z$, conjugate linear in the functional, so $\langle z, x \rangle = \langle y, Tx \rangle$. Two such vectors $z, z'$ have $z - z' \perp D$, so $z - z' \perp \overline{D} = E$ and $z = z'$. The first properties follow. $D^*$ is a subspace and $T^*$ is linear, by uniqueness. $T^*$ is a *formal adjoint*: $\langle T^*y, x \rangle = \langle y, Tx \rangle$ on $D \times D^*$. Each formal adjoint $S$ with domain $D_S$ has $D_S \subseteq D^*$ and $S = T^*$ on $D_S$, since $|\langle y, Tx \rangle| = |\langle Sy, x \rangle| \le \|Sy\|\,\|x\|$. The graph of $T^*$ is closed: if $y_n \to y$ and $T^*y_n \to z$, then $\langle z, x \rangle = \langle y, Tx \rangle$ for each $x \in D$, so $y \in D^*$ and $T^*y = z$.

::: mathlib
`LinearPMap.adjoint` · `Mathlib.Analysis.InnerProductSpace.LinearPMap`

`T.adjoint : F →ₗ.[𝕜] E` for a partial linear map `T : E →ₗ.[𝕜] F` with `[CompleteSpace E]`. The domain is described by `LinearPMap.mem_adjoint_domain_iff`, and `LinearPMap.adjoint_apply_eq` is the uniqueness for `Dense (T.domain : Set E)`. The properties are `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.IsFormalAdjoint.le_adjoint` and `LinearPMap.adjoint_isClosed`, all with the density hypothesis. Without it the definition returns $0$.

<?decl LinearPMap.adjoint?>
:::

**Definition (formal adjoint).** Let $T : D_T \to F$ and $S : D_S \to E$ be linear maps on subspaces $D_T \subseteq E$ and $D_S \subseteq F$. The map $S$ is a *formal adjoint* of $T$ if $\langle T x, y \rangle = \langle x, S y \rangle$ for each $x \in D_T$ and $y \in D_S$.

A formal adjoint is an identity of integration by parts on a small domain, such as the smooth functions with compact support. The relation is symmetric: $S$ is a formal adjoint of $T$ exactly when $T$ is a formal adjoint of $S$, by conjugation of both sides.

::: mathlib
`LinearPMap.IsFormalAdjoint` · `Mathlib.Analysis.InnerProductSpace.LinearPMap`

`T.IsFormalAdjoint S` for `T : E →ₗ.[𝕜] F` and `S : F →ₗ.[𝕜] E` is the condition `⟪T x, y⟫ = ⟪(x : E), S y⟫` for `x : T.domain` and `y : S.domain`. The symmetry is `LinearPMap.IsFormalAdjoint.symm`.

<?decl LinearPMap.IsFormalAdjoint?>
:::

**Proposition (the adjoint is the largest formal adjoint).** Let $E$ be a Hilbert space and $T : D \to F$ linear with $D$ dense. Then $T^*$ is a formal adjoint of $T$, that is, $\langle T^* y, x \rangle = \langle y, T x \rangle$ for $y \in D^*$ and $x \in D$. Each formal adjoint $S$ of $T$ has $D_S \subseteq D^*$ and $S = T^*$ on $D_S$.

*Proof.* The first claim is the defining identity of $T^*$. The second claim is the step on formal adjoints in the proof of correctness of the definition above. $\square$

The library states the first claim as `LinearPMap.adjoint_isFormalAdjoint` and the second as `LinearPMap.IsFormalAdjoint.le_adjoint` of Section 5.

**Proposition (self-adjoint operators are closed).** Let $E$ be a Hilbert space and $A : D \to E$ linear with $D$ dense and $A^* = A$. Then $A$ is closed.

*Proof.* The graph of $T^*$ is closed for each densely defined $T$, by the last step of the proof of correctness of the definition. Apply this to $T = A$: the graph of $A = A^*$ is closed. $\square$

::: mathlib
`IsSelfAdjoint.isClosed` · `Mathlib.Analysis.InnerProductSpace.LinearPMap`

The star of `A : E →ₗ.[𝕜] E` is `A.adjoint`, so `IsSelfAdjoint A` says $A^* = A$. The lemma has no density hypothesis: `IsSelfAdjoint.dense_domain` proves density from $A^* = A$. If $D$ is not dense, the library adjoint is $0$ on the set of $y$ with $x \mapsto \langle y, A x \rangle$ bounded. Then $A = A^*$ is $0$ on $D$, so this set is all of $E$, and $D = E$, a contradiction.

<?decl IsSelfAdjoint.isClosed?>
:::

**Proposition (adjoint of a restricted bounded operator).** Let $E$ and $F$ be Hilbert spaces, $A : E \to F$ a bounded operator and $D \subseteq E$ a dense subspace. The adjoint of the restriction $A|_D$ has the domain $F$ and is the bounded adjoint $A^*$ of Section 3.

*Proof.* For $y \in F$ and $x \in D$, $|\langle y, A x \rangle| \le \|y\| \, \|A\| \, \|x\|$, so each $y$ is in the domain of $(A|_D)^*$. Also $\langle A^* y, x \rangle = \langle y, A x \rangle$ for $x \in D$. The uniqueness in the definition gives $(A|_D)^* y = A^* y$. $\square$

::: mathlib
`ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense` · `Mathlib.Analysis.InnerProductSpace.LinearPMap`

For complete $E$ and $F$ and `Dense (p : Set E)`, the adjoint of the restriction `A.toPMap p` is the bounded adjoint of `A` as a partial map with the domain `⊤`.

<?decl ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense?>
:::

### Examples

**Example (Euclidean space).** On $\mathbb{R}^n$ each linear functional is $f(x) = \sum_k a_kx_k = \langle a, x \rangle$ with $a_k = f(e_k)$, and $\|f\| = \|a\|_2$ by Cauchy-Schwarz with equality at $x = a$. On $\mathbb{C}^n$, $f(x) = \sum_k a_kx_k = \langle \bar{a}, x \rangle$, and the conjugation shows up in the representing vector.

**Example (the functional $\sum x_n/n$ on $\ell^2$).** On $\ell^2$, $f(x) = \sum_n x_n/n$ is bounded, and it is represented by $y = (1/n)_n \in \ell^2$. So $\|f\| = \|y\|_2 = (\sum_n 1/n^2)^{1/2} = \pi/\sqrt6$.

**Example (the adjoint of a restricted bounded map).** Let $A : E \to F$ be a bounded operator between Hilbert spaces and $T$ its restriction to a dense subspace $D$. For each $y \in F$, $|\langle y, Tx \rangle| \le \|y\|\,\|A\|\,\|x\|$, so $D^* = F$, and $\langle A^*y, x \rangle = \langle y, Ax \rangle$ shows $T^* = A^*$, the bounded adjoint of Section 3. Restriction to a dense subspace does not change the adjoint.

**Example (a diagonal operator on $\ell^2$).** Let $D$ be the finitely supported sequences in $\ell^2$ and $(Tx)_n = nx_n$. Then $\langle y, Tx \rangle = \sum_n n\bar y_nx_n$. This is bounded in $x \in D$ if and only if $(ny_n)_n \in \ell^2$, and then $(T^*y)_n = ny_n$. So $T^*$ is the same formula on the larger domain $\{y : \sum_n n^2|y_n|^2 < \infty\}$. It extends $T$, it is closed, and $T^* \ne T$, since $(1/n^2)_n$ is in $D^*$ and not in $D$.

**Counterexample (no representing vector without completeness).** On $c_{00}$ with the $\ell^2$ inner product, the same $f(x) = \sum_n x_n/n$ is bounded. If $f(x) = \langle y, x \rangle$ with $y \in c_{00}$, then $y_n = f(\delta_n) = 1/n$ for each $n$, which is not finitely supported. So the Riesz map of $c_{00}$ is not onto, and `toDual` needs `CompleteSpace E`.

### The library around it

The theorem identifies the dual of a Hilbert space with the space itself, so results on $E^*$ transfer to $E$. Section 3 uses it to define the adjoint. The duality of finite dimensional spaces needs no completeness, and `OrthonormalBasis.norm_dual` computes the norm of a functional from its values on an orthonormal basis.

Common errors:

- `toDual` is conjugate linear, `E ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 E`, not a `LinearIsometryEquiv`. Over `ℝ` the star is the identity, but the type still carries it.
- The representing vector is `(toDual 𝕜 E).symm f`, and the lemma `toDual_symm_apply` puts it in the first, conjugate linear, argument.
- Lax-Milgram in Mathlib is real. A complex form needs its own argument.

### Exercises

1. (A) Find the vector that represents $f(x) = x_1 - 2x_2 + 3x_3$ on $\mathbb{R}^3$ and compute $\|f\|$.
2. (A) Find the vector of $\ell^2$ that represents $f(x) = x_1 + x_2/2 + x_3/4 + \dots$.
3. (A) Show that the Riesz map satisfies $R(cy) = \bar{c}R(y)$.
4. (B) Let $E$ be a Hilbert space. Show that each $f \in E^*$ attains its norm on the closed unit ball.
5. (B) Show that a Hilbert space is reflexive: the canonical map $E \to E^{**}$ of Chapter 5 is onto.
6. (C) Let $B(u, w) = \int_0^1 (u'w' + uw)$ on the space $H$ of the completion of $C^1[0, 1]$ for the norm $B(u, u)^{1/2}$. Show that for each $g \in C[0, 1]$ there is a unique $u \in H$ with $B(u, w) = \int_0^1 gw$ for each $w$.

7. (A) Let $S$ and $T$ be densely defined, with $T$ an extension of $S$. Show that $S^*$ is an extension of $T^*$.
8. (B) In the diagonal example, show directly that the graph of $T^*$ is closed in $\ell^2 \times \ell^2$, and that the closure of the graph of $T$ is the graph of $T^*$.

### Notes and history

Frigyes Riesz and Maurice Fréchet proved the representation theorem for $L^2$ independently in 1907. Peter Lax and Arthur Milgram published their theorem in 1954. The file `Mathlib.Analysis.InnerProductSpace.Dual` has the author Frédéric Dupuis, and the file `Mathlib.Analysis.InnerProductSpace.LaxMilgram` has the author Daniel Roca González.

### Reference

<?reference?>
