---
title: Exterior powers, determinants and orientation
kind: theory
modules:
  - Mathlib.LinearAlgebra.ExteriorPower.Basic
  - Mathlib.LinearAlgebra.ExteriorPower.Basis
  - Mathlib.LinearAlgebra.ExteriorPower.Pairing
  - Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
  - Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
  - Mathlib.LinearAlgebra.ExteriorPower.Orientation
  - Mathlib.LinearAlgebra.Orientation
  - Mathlib.LinearAlgebra.CrossProduct
  - Mathlib.LinearAlgebra.ExteriorPower.BaseChange
  - Mathlib.LinearAlgebra.ExteriorPower.BilinForm
explains:
  E3: [exteriorPower.alternatingMapLinearEquiv, Module.Basis.exteriorPower, exteriorPower.map, Orientation, crossProduct, triple_product_eq_det]
  E2: [exteriorPower.ιMulti, exteriorPower.ιMulti_span, exteriorPower.map_comp, Module.Basis.orientation, Module.Basis.orientation_eq_iff_det_pos, Orientation.map_eq_iff_det_pos, Module.Oriented, cross_dot_cross, jacobi_cross]
  E1: auto
lower:
  exteriorPower.ιMulti: "the canonical alternating map into the exterior power, the data of the universal property `exteriorPower.alternatingMapLinearEquiv`"
  exteriorPower.ιMulti_span: "the fact that products of vectors span the exterior power, true because the exterior power is defined as the span of the products of vectors in the exterior algebra"
  Module.Oriented: "a class that fixes one `Orientation` of a module, a convenience for stating results about oriented spaces"
  cross_dot_cross: "the identity of Lagrange for the cross product, a companion of `triple_product_eq_det`"
  jacobi_cross: "the Jacobi identity for the cross product, a consequence of `cross_cross_eq_smul_sub_smul'`"
families: []
requires: [V08.C01, V07.C04, V05.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Exterior powers, determinants and orientation

### Overview

This section studies the graded pieces $\Lambda^k(M)$ of the exterior algebra of Section 1 of this chapter as modules. Each is the universal target of alternating $k$-linear maps. For a free module of rank $n$, the top power $\Lambda^n(M)$ is free of rank $1$, and a linear map $f : M \to M$ acts on it as multiplication by the scalar $\det f$. Over an ordered field the sign of $\det f$ gives the notion of an orientation.

The section uses the determinant of Volume 7, Chapter 4. The ring $R$ is commutative.

### Definitions

**Definition (Exterior power as a module).** The $k$-th exterior power $\Lambda^k(M)$ is the submodule of $\Lambda(M)$ spanned by the products $x_1 \wedge \dots \wedge x_k$ (Section 1). The alternating map $\iota_k : M^k \to \Lambda^k(M)$ sends $(x_1, \dots, x_k)$ to $x_1 \wedge \dots \wedge x_k$.

::: mathlib
`exteriorPower.ιMulti` · `Mathlib.LinearAlgebra.ExteriorPower.Basic`

The alternating map `ιMulti R n : M [⋀^Fin n]→ₗ[R] ⋀[R]^n M`. Its image spans, by `exteriorPower.ιMulti_span`.

<?decl exteriorPower.ιMulti?>
<?decl exteriorPower.ιMulti_span?>
:::

**Definition (Exterior power of a linear map).** For a linear map $f : M \to N$, the map $\Lambda^k f : \Lambda^k(M) \to \Lambda^k(N)$ is the restriction of the algebra homomorphism $\Lambda(f)$ of Section 1. It sends $x_1 \wedge \dots \wedge x_k$ to $f(x_1) \wedge \dots \wedge f(x_k)$.

::: mathlib
`exteriorPower.map` · `Mathlib.LinearAlgebra.ExteriorPower.Basic`

The linear map `map n f : ⋀[R]^n M →ₗ[R] ⋀[R]^n N`.

<?decl exteriorPower.map?>
:::

**Definition (Orientation).** Let $R$ be an ordered field and $M$ a vector space of dimension $n \ge 1$. Two nonzero alternating $n$-forms $\omega, \omega' : M^n \to R$ are equivalent when $\omega' = c\, \omega$ for some $c > 0$. An orientation of $M$ is an equivalence class. A basis $e$ gives the orientation of the form $\det_e$, where $\det_e(v_1, \dots, v_n)$ is the determinant of the matrix of the coordinates of the $v_j$ in $e$.

::: mathlib
`Orientation` · `Mathlib.LinearAlgebra.Orientation`

The type `Orientation R M ι`, defined as `Module.Ray R (M [⋀^ι]→ₗ[R] R)`, the rays of nonzero alternating maps with index type `ι`.

<?decl Orientation?>
:::

::: mathlib
`Module.Basis.orientation` · `Mathlib.LinearAlgebra.Orientation`

The orientation `e.orientation` of a basis `e : Basis ι R M`, the ray of `e.det`.

<?decl Module.Basis.orientation?>
:::

**Definition (Oriented space).** An oriented space is a space $M$ with one chosen orientation, its positive orientation. It lets later results speak of positive bases without a choice in each statement.

::: mathlib
`Module.Oriented` · `Mathlib.LinearAlgebra.Orientation`

A class with one field, `Module.Oriented.positiveOrientation : Orientation R M ι`.

<?decl Module.Oriented?>
:::

<?decl Module.Basis.det?>

**Definition (Cross product).** Let $R$ be a commutative ring. For $u, v \in R^3$, the cross product is the vector
$$u \times v = (u_2 v_3 - u_3 v_2,\ u_3 v_1 - u_1 v_3,\ u_1 v_2 - u_2 v_1).$$

In $\mathbb{R}^3$ the vector $u \times v$ is perpendicular to $u$ and to $v$, and physics uses it for torque and for the magnetic force. Algebraically it is the product $u \wedge v \in \Lambda^2(R^3)$, written as a vector. By the theorem on bases below, the coordinates of $u \wedge v$ at $e_{23}$, $e_{13}$ and $e_{12}$ are the minors $u_2 v_3 - u_3 v_2$, $u_1 v_3 - u_3 v_1$ and $u_1 v_2 - u_2 v_1$. So $u \wedge v = (u \times v)_1 \, e_{23} - (u \times v)_2 \, e_{13} + (u \times v)_3 \, e_{12}$.

The first properties come directly from the formula. Each coordinate is a sum of terms $\pm u_i v_j$, so the cross product is bilinear. Exchange $u$ and $v$: each coordinate changes its sign, so $v \times u = -(u \times v)$. With $v = u$ each coordinate is of the form $u_i u_j - u_j u_i = 0$, so $u \times u = 0$. Thus the cross product is an alternating bilinear map $R^3 \times R^3 \to R^3$.

::: mathlib
`crossProduct` · `Mathlib.LinearAlgebra.CrossProduct`

Mathlib defines `crossProduct` as a bilinear map `(Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] Fin 3 → R` over a commutative ring, with the notation `u ⨯₃ v` in the scope `Matrix`. The coordinates are numbered $0, 1, 2$, and `cross_apply` gives the formula of the definition. The first properties are `cross_anticomm` and `cross_self`.

<?decl crossProduct?>
:::

### Theorems and proofs

**Theorem (Universal property of the exterior power).** For each alternating map $\varphi : M^k \to N$ there is a unique linear map $\bar\varphi : \Lambda^k(M) \to N$ with $\bar\varphi(x_1 \wedge \dots \wedge x_k) = \varphi(x_1, \dots, x_k)$.

*Proof.* By the proof of the grading theorem of Section 1, $\Lambda^k(M) \cong M^{\otimes k} / J_k$, where $J_k = J \cap M^{\otimes k}$ is spanned by the pure tensors $a_1 \otimes \dots \otimes a_k$ with $a_i = a_{i+1}$ for some $i$. The map $\varphi$ is multilinear, so it gives a linear map $\psi : M^{\otimes k} \to N$ (Chapter 3, Section 1). The map $\psi$ vanishes on each generator of $J_k$, since $\varphi$ is zero when two arguments are equal. So $\psi$ factors through $\Lambda^k(M)$. Uniqueness holds since the products $x_1 \wedge \dots \wedge x_k$ span. $\square$

::: mathlib
`exteriorPower.alternatingMapLinearEquiv` · `Mathlib.LinearAlgebra.ExteriorPower.Basic`

The linear equivalence `(M [⋀^Fin n]→ₗ[R] N) ≃ₗ[R] (⋀[R]^n M →ₗ[R] N)`.

<?decl exteriorPower.alternatingMapLinearEquiv?>
:::

**Theorem (Functoriality).** $\Lambda^k(g \circ f) = \Lambda^k g \circ \Lambda^k f$ and $\Lambda^k(\mathrm{id}) = \mathrm{id}$.

*Proof.* Both sides send $x_1 \wedge \dots \wedge x_k$ to $g f x_1 \wedge \dots \wedge g f x_k$, and the products span. $\square$

::: mathlib
`exteriorPower.map_comp` · `Mathlib.LinearAlgebra.ExteriorPower.Basic`

The statement `map n (g ∘ₗ f) = map n g ∘ₗ map n f`.

<?decl exteriorPower.map_comp?>
:::

**Theorem (Basis of an exterior power).** Let $(e_i)_{i \in I}$ be a basis of $M$, with $I$ totally ordered. Then the $e_S$ with $|S| = k$ form a basis of $\Lambda^k(M)$. If $M$ is free of rank $n$, then $\Lambda^k(M)$ is free of rank $\binom{n}{k}$. The coordinate of $v_1 \wedge \dots \wedge v_k$ at $e_S$ is the $k \times k$ minor, with the rows in $S$, of the $n \times k$ matrix of the coordinates of the $v_j$.

*Proof.* The first two statements are the theorem on bases of Section 1. For the coordinates, write $v_j = \sum_i a_{ij} e_i$ and expand by multilinearity: $v_1 \wedge \dots \wedge v_k = \sum_{i_1, \dots, i_k} a_{i_1 1} \cdots a_{i_k k}\, e_{i_1} \wedge \dots \wedge e_{i_k}$. A term with two equal indices is zero. The other terms with $\{i_1, \dots, i_k\} = S = \{s_1 < \dots < s_k\}$ have $i_j = s_{\sigma(j)}$ for a unique permutation $\sigma$ of $\{1, \dots, k\}$. Sorting the factors gives $e_{i_1} \wedge \dots \wedge e_{i_k} = \operatorname{sgn} \sigma \cdot e_S$, since each transposition of neighbours changes the sign and $\operatorname{sgn}$ is multiplicative. So the coefficient of $e_S$ is $\sum_\sigma \operatorname{sgn} \sigma \prod_j a_{s_{\sigma(j)} j}$. This is the formula of Leibniz (Volume 7, Chapter 4) for the minor. $\square$

::: mathlib
`Module.Basis.exteriorPower` · `Mathlib.LinearAlgebra.ExteriorPower.Basis`

The basis `b.exteriorPower n : Basis (Set.powersetCard I n) R (⋀[R]^n M)` from a basis `b` indexed by a linearly ordered type `I`. The index set is the subsets of `I` of size `n`.

<?decl Module.Basis.exteriorPower?>
:::

**Theorem (The top power and the determinant).** Let $M$ be free with basis $e_1, \dots, e_n$, and let $f : M \to M$ be linear. Then $\Lambda^n(M)$ is free with the basis $e_1 \wedge \dots \wedge e_n$, and
$$f(v_1) \wedge \dots \wedge f(v_n) = \det f \cdot v_1 \wedge \dots \wedge v_n$$
for all $v_1, \dots, v_n \in M$. So $\Lambda^n f$ is multiplication by $\det f$.

*Proof.* The first statement is the case $k = n$ of the theorem on bases. A linear map of the free module $R \cdot (e_1 \wedge \dots \wedge e_n)$ to itself is multiplication by a scalar $c$, so $\Lambda^n f = c \cdot \mathrm{id}$. To find $c$, apply it to $e_1 \wedge \dots \wedge e_n$. Let $A$ be the matrix of $f$ in the basis $e$. By the theorem on bases with $k = n$ and $S = \{1, \dots, n\}$, the coefficient of $f(e_1) \wedge \dots \wedge f(e_n)$ at $e_1 \wedge \dots \wedge e_n$ is the minor of all rows of $A$, which is $\det A$. So $c = \det A = \det f$. $\square$

**Corollary (Multiplicativity).** $\det(g f) = \det g \det f$, and $\det f$ does not depend on the basis.

*Proof.* By functoriality, $\Lambda^n(g f) = \Lambda^n g \circ \Lambda^n f$, which is multiplication by $\det g \det f$. The scalar $c$ in the proof above is defined without a basis, since $\Lambda^n f$ is. $\square$

The index of this edition has no declaration that states that `exteriorPower.map` on the top power is multiplication by `LinearMap.det`.

<?decl LinearMap.det?>

**Theorem (Orientation of a basis).** Let $R$ be an ordered field, and let $e, e'$ be bases of $M$ of size $n$. Let $P$ be the matrix of the coordinates of the $e'_j$ in $e$. Then $e$ and $e'$ give the same orientation exactly when $\det P > 0$. A linear automorphism $f$ preserves each orientation exactly when $\det f > 0$.

*Proof.* By the universal property and $\operatorname{rank} \Lambda^n(M) = 1$, the alternating $n$-forms are a vector space of dimension $1$, so $\det_{e'} = c \det_e$. Evaluate at $e'$: $1 = \det_{e'}(e') = c \det_e(e') = c \det P$. So $c = (\det P)^{-1}$, and $c > 0$ exactly when $\det P > 0$. For the second statement, the form $\omega \circ f$ is $\omega(f v_1, \dots, f v_n)$, which equals $\det f \cdot \omega$ by the theorem on the top power. So $\omega \circ f$ is equivalent to $\omega$ exactly when $\det f > 0$. $\square$

There are exactly two orientations, since $c$ is either positive or negative.

::: mathlib
`Module.Basis.orientation_eq_iff_det_pos` · `Mathlib.LinearAlgebra.Orientation`

The statement `e₁.orientation = e₂.orientation ↔ 0 < e₁.det e₂`.

<?decl Module.Basis.orientation_eq_iff_det_pos?>
:::

::: mathlib
`Orientation.map_eq_iff_det_pos` · `Mathlib.LinearAlgebra.Orientation`

For a linear equivalence `f` of a finite dimensional space over an ordered field, `Orientation.map ι f x = x ↔ 0 < LinearMap.det f`, when `Fintype.card ι = finrank R M`.

<?decl Orientation.map_eq_iff_det_pos?>
:::

**Theorem (Triple product).** Let $R$ be a commutative ring and let $u, v, w \in R^3$. Then
$$u \cdot (v \times w) = \det [u, v, w],$$
the determinant of the $3 \times 3$ matrix with the rows $u$, $v$ and $w$.

*Proof.* Expand the left side with the definition of the cross product:
$$u \cdot (v \times w) = u_1 v_2 w_3 - u_1 v_3 w_2 + u_2 v_3 w_1 - u_2 v_1 w_3 + u_3 v_1 w_2 - u_3 v_2 w_1.$$
The formula of Leibniz (Volume 7, Chapter 4) writes the determinant of the matrix with the rows $u, v, w$ as $\sum_{\sigma} \operatorname{sgn} \sigma \, u_{\sigma(1)} v_{\sigma(2)} w_{\sigma(3)}$, a sum over the six permutations $\sigma$ of $\{1, 2, 3\}$. The identity and the two cyclic permutations $(1\,2\,3)$ and $(1\,3\,2)$ are even. They give the terms $u_1 v_2 w_3$, $u_2 v_3 w_1$ and $u_3 v_1 w_2$ with the sign $+$. The three transpositions are odd. They give the terms $u_1 v_3 w_2$, $u_2 v_1 w_3$ and $u_3 v_2 w_1$ with the sign $-$. These six signed terms are the six terms of the expansion above. $\square$

::: mathlib
`triple_product_eq_det` · `Mathlib.LinearAlgebra.CrossProduct`

The statement `u ⬝ᵥ (v ⨯₃ w) = Matrix.det ![u, v, w]` for a commutative ring `R`. The matrix `![u, v, w]` has the rows `u`, `v` and `w`, as in the theorem.

<?decl triple_product_eq_det?>
:::

**Corollary (Perpendicularity and cyclic symmetry).** For all $u, v, w \in R^3$, $u \cdot (u \times v) = 0$, $v \cdot (u \times v) = 0$ and $u \cdot (v \times w) = v \cdot (w \times u)$.

*Proof.* By the theorem, $u \cdot (u \times v) = \det [u, u, v]$ and $v \cdot (u \times v) = \det [v, u, v]$. A matrix with two equal rows has determinant $0$ (Volume 7, Chapter 4). The cyclic permutation of the rows from $(u, v, w)$ to $(v, w, u)$ is even, so it does not change the determinant, and the theorem gives $v \cdot (w \times u) = \det [v, w, u] = \det [u, v, w]$. $\square$

<?decl dot_self_cross?>

<?decl triple_product_permutation?>

**Proposition (Lagrange and Jacobi).** For $u, v, w, x \in R^3$,
$$(u \times v) \cdot (w \times x) = (u \cdot w)(v \cdot x) - (u \cdot x)(v \cdot w), \qquad u \times (v \times w) + v \times (w \times u) + w \times (u \times v) = 0.$$

*Proof.* Both sides of the first identity are bilinear and alternating in $(u, v)$ and in $(w, x)$. So it is enough to check it for $u = e_i$, $v = e_j$, $w = e_k$, $x = e_l$ with $i < j$ and $k < l$. Then $e_i \times e_j = \pm e_m$ for the third index $m$, so the left side is $1$ when $(i, j) = (k, l)$ and $0$ otherwise, and so is the right side. For the second identity, the expansion $u \times (v \times w) = (u \cdot w) v - (u \cdot v) w$ of Exercise 5 gives three terms whose sum is $(u \cdot w) v - (u \cdot v) w + (v \cdot u) w - (v \cdot w) u + (w \cdot v) u - (w \cdot u) v = 0$. $\square$

In Mathlib these are `cross_dot_cross` and `jacobi_cross`, and the expansion is `cross_cross_eq_smul_sub_smul'`.

<?decl cross_dot_cross?>
<?decl jacobi_cross?>

Over $\mathbb{R}$ the theorem says that $|u \cdot (v \times w)|$ is the volume of the parallelepiped on $u$, $v$ and $w$, and that its sign is the orientation of the basis $u, v, w$ in the sense of this section.

### Examples

**Example (A determinant by wedges).** Let $f$ on $\mathbb{Q}^3$ have $f(e_1) = e_1 + 2 e_2$, $f(e_2) = e_2 - e_3$ and $f(e_3) = e_1$. Section 1 computed $(e_1 + 2 e_2) \wedge (e_2 - e_3) \wedge e_1 = -2 e_{123}$. So $\det f = -2$, and $f$ reverses the orientation of $\mathbb{Q}^3$.

**Example (The second exterior power of a matrix).** Let $f$ on $\mathbb{Q}^3$ have the matrix $A$ with the columns $(1, 0, 2)$, $(0, 1, 1)$ and $(3, 1, 0)$. Then $f(e_1) \wedge f(e_2) = (e_1 + 2 e_3) \wedge (e_2 + e_3) = e_{12} + e_{13} - 2 e_{23}$. The coefficients are the minors of the first two columns of $A$: rows $\{1,2\}$ give $1$, rows $\{1, 3\}$ give $1 \cdot 1 - 0 \cdot 2 = 1$, and rows $\{2,3\}$ give $0 \cdot 1 - 1 \cdot 2 = -2$.

**Counterexample (Independence needs a domain).** Over a field, $v_1 \wedge \dots \wedge v_k \neq 0$ exactly when the $v_i$ are independent (Exercise 3). Over $\mathbb{Z}/6$ with $M = R$, the vector $v = 2$ has $v \neq 0$ but $3 v = 0$, so $v$ is not independent.

**Example (Cross products of basis vectors).** In $R^3$, the formula gives $e_1 \times e_2 = (0 \cdot 0 - 0 \cdot 1,\ 0 \cdot 0 - 1 \cdot 0,\ 1 \cdot 1 - 0 \cdot 0) = e_3$. In the same way $e_2 \times e_3 = e_1$ and $e_3 \times e_1 = e_2$. By the antisymmetry, $e_2 \times e_1 = -e_3$, $e_3 \times e_2 = -e_1$ and $e_1 \times e_3 = -e_2$. By bilinearity these nine values, with $e_i \times e_i = 0$, determine the cross product.

**Example (A triple product).** In $\mathbb{Q}^3$ let $u = (1, 0, 2)$, $v = (0, 1, 1)$ and $w = (3, 1, 0)$. Then
$$v \times w = (1 \cdot 0 - 1 \cdot 1,\ 1 \cdot 3 - 0 \cdot 0,\ 0 \cdot 1 - 1 \cdot 3) = (-1, 3, -3).$$
As the corollary predicts, $v \cdot (v \times w) = 0 + 3 - 3 = 0$ and $w \cdot (v \times w) = -3 + 3 + 0 = 0$. The triple product is $u \cdot (v \times w) = -1 + 0 - 6 = -7$. Expansion along the first row gives $\det [u, v, w] = 1 \cdot (1 \cdot 0 - 1 \cdot 1) - 0 + 2 \cdot (0 \cdot 1 - 1 \cdot 3) = -7$, which agrees with the theorem. So $u, v, w$ is a basis of $\mathbb{Q}^3$ with the orientation opposite to that of $e_1, e_2, e_3$.

**Counterexample (The cross product is not associative).** By the first example, $(e_1 \times e_1) \times e_2 = 0 \times e_2 = 0$, but $e_1 \times (e_1 \times e_2) = e_1 \times e_3 = -e_2$. So $R^3$ with the cross product is not an associative algebra when $R \neq 0$. It satisfies the Jacobi identity instead (Exercise 9).

### The library around it

The folder `Mathlib.LinearAlgebra.ExteriorPower` also has the pairing $\Lambda^k \times \Lambda^{n-k} \to \Lambda^n$ in `WedgePairing`, the Hodge star `exteriorPower.hodgeStar`, and `exteriorPower.volOrientation`, the orientation of an isomorphism $\Lambda^n(M) \cong R$.

Section 1 treats the base change of exterior powers. The file `Mathlib.LinearAlgebra.ExteriorPower.BilinForm` extends a bilinear form $B$ on $M$ to each exterior power. The form `LinearMap.BilinForm.exteriorPower B n` takes the Gram determinant $\det\big(B(v_j, w_i)\big)_{i, j}$ at the pair $(v_1 \wedge \dots \wedge v_n, \; w_1 \wedge \dots \wedge w_n)$ (`LinearMap.BilinForm.bilinForm_ιMulti_ιMulti`). For a finite free module, `LinearMap.BilinForm.bijective_exteriorPower` says that the extended form is perfect when $B$ is perfect, that is, when $B : M \to M^*$ is bijective.

### Exercises

1. (A) Compute $\det f$ for $f(e_1) = 2 e_1 + e_2$, $f(e_2) = e_1 + e_2$ on $\mathbb{Q}^2$ with wedges. Hint: compute $f(e_1) \wedge f(e_2)$.
2. (A) Show that $\Lambda^k(M) = 0$ for $k > n$ when $M$ is free of rank $n$. Hint: there is no subset of size $k$.
3. (B) Over a field, show that $v_1 \wedge \dots \wedge v_k \neq 0$ exactly when the $v_i$ are independent. Hint: extend an independent family to a basis.
4. (B) Show that a linear map $f$ of a free module of rank $n$ is invertible exactly when $\det f$ is a unit. Hint: use the adjugate, and multiplicativity.
5. (B) Show that $u \times (v \times w) = (u \cdot w) v - (u \cdot v) w$ in $R^3$. Hint: both sides are linear in each vector, so check on basis vectors.
6. (B) Show that the matrix of $\Lambda^k f$ in the basis $(e_S)$ has the entry $\det A_{S, T}$ at $(S, T)$, the minor of $A$ with rows $S$ and columns $T$. Deduce the Cauchy-Binet formula for $\det(AB)_{S,T}$. Hint: use functoriality.
7. (C) Show that $\operatorname{tr} f$ is the coefficient of $t$ in $\det(\mathrm{id} + t f)$, and that $\det(\mathrm{id} + t f) = \sum_k t^k \operatorname{tr}(\Lambda^k f)$. Hint: expand $(e_1 + t f e_1) \wedge \dots \wedge (e_n + t f e_n)$.
8. (A) Compute $(1, 2, 3) \times (4, 5, 6)$ in $\mathbb{Z}^3$, and check that the result is perpendicular to both vectors. Hint: apply the formula of the definition coordinate by coordinate.
9. (B) Show the Jacobi identity $u \times (v \times w) + v \times (w \times u) + w \times (u \times v) = 0$ in $R^3$. Hint: use Exercise 5 three times.
10. (B) Over a field $K$, show that $u \times v \neq 0$ exactly when $u$ and $v$ are linearly independent. Hint: if they are independent, extend them to a basis $u, v, w$ and use the triple product.

### Notes and history

Grassmann introduced the exterior product in his Ausdehnungslehre of 1844. In Mathlib the orientation is a ray of alternating maps and needs no exterior power.

### Reference

<?reference?>
