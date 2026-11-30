---
title: The matrix of a bilinear form
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.BilinearForm
  - Mathlib.LinearAlgebra.Matrix.SesquilinearForm
explains:
  E3: [LinearMap.BilinForm.toMatrix, LinearMap.BilinForm.toMatrix_comp]
  E2: [LinearMap.BilinForm.toMatrix', Matrix.toBilin', Matrix.toLinearMap₂, LinearMap.toMatrix₂']
  E1: auto
lower:
  LinearMap.BilinForm.toMatrix': "the form of LinearMap.BilinForm.toMatrix for the standard basis of the functions from n to R"
  Matrix.toBilin': "the inverse of LinearMap.BilinForm.toMatrix', the standard-basis form of Matrix.toBilin"
  Matrix.toLinearMap₂: "the inverse of LinearMap.toMatrix₂, the form of Matrix.toBilin for bilinear maps between two modules"
  LinearMap.toMatrix₂': "the form of LinearMap.toMatrix₂ for the standard bases"
families: []
requires: [V07.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The matrix of a bilinear form

### Overview

A bilinear form on a module $M$ is a map $B : M \times M \to R$ that is linear in each argument. The dot product $x \cdot y = \sum_i x_i y_i$ on $R^n$ is the main example. Chapter 3 Section 2 attaches a matrix to a linear map in a choice of bases. This section does the same for a bilinear form: in a basis $b$ of $M$, the form has the matrix $A$ with the entries $A_{ij} = B(b_i, b_j)$, and $B(x, y) = [x]_b^{\mathsf{T}} A [y]_b$ in coordinates.

The second result of the section is the rule for a substitution. If the arguments of $B$ are first transformed by linear maps $l$ and $r$, then the new form $(x, y) \mapsto B(l x, r y)$ has the matrix $L^{\mathsf{T}} A R$, where $L$ and $R$ are the matrices of $l$ and $r$. With $l = r$ the identity and two bases, this gives the change of basis rule $A \mapsto P^{\mathsf{T}} A P$. It differs from the rule $A \mapsto P^{-1} A P$ for an endomorphism.

Section 3 of this chapter lists the Mathlib forms of these results for general bilinear maps. This section proves the results for bilinear forms in full. The general theory of bilinear forms, such as orthogonality and the adjoint of a map, is in Volume 8 Chapter 5.

### Definitions

In this part $R$ is a commutative ring, $M$ an $R$-module and $b = (b_1, \dots, b_n)$ a finite basis of $M$. For $x \in M$, the coordinate vector $[x]_b \in R^n$ holds the coefficients of $x$ in $b$, so that $x = \sum_i [x]_{b,i}\, b_i$.

A bilinear form on $M$ is a map $B : M \times M \to R$ such that $x \mapsto B(x, y)$ is linear for each $y$ and $y \mapsto B(x, y)$ is linear for each $x$. The bilinear forms on $M$ form an $R$-module, with the pointwise sum and the pointwise product by a scalar.

**Definition (Matrix of a bilinear form).** The matrix of $B$ in the basis $b$ is the $n \times n$ matrix $[B]_b$ with the entries
$$([B]_b)_{ij} = B(b_i, b_j).$$

The motivation is the same as for linear maps: a bilinear form is determined by finitely many numbers, and the matrix stores them. The first properties are these:

1. The value of $B$ at two vectors is a product of matrices. Write $x = \sum_i x_i b_i$ and $y = \sum_j y_j b_j$. By the linearity in each argument,
$$B(x, y) = \sum_i \sum_j x_i\, B(b_i, b_j)\, y_j = [x]_b^{\mathsf{T}}\, [B]_b\, [y]_b.$$
2. The map $B \mapsto [B]_b$ is linear, since $(B + B')(b_i, b_j) = B(b_i, b_j) + B'(b_i, b_j)$ and $(c B)(b_i, b_j) = c\, B(b_i, b_j)$.
3. The map $B \mapsto [B]_b$ is a bijection from the bilinear forms on $M$ to the $n \times n$ matrices. It is injective by property 1: the matrix determines all the values of $B$. It is surjective: for a matrix $A$, the formula $B_A(x, y) = [x]_b^{\mathsf{T}} A [y]_b$ defines a bilinear form, because $x \mapsto [x]_b$ is linear, and $B_A(b_i, b_j) = e_i^{\mathsf{T}} A e_j = A_{ij}$.
4. The form $B$ is symmetric, that is, $B(x, y) = B(y, x)$ for all $x, y$, if and only if $[B]_b$ is a symmetric matrix. If $B$ is symmetric, then $B(b_i, b_j) = B(b_j, b_i)$. Conversely, if $A = [B]_b$ is symmetric, then $B(y, x) = [y]^{\mathsf{T}} A [x]$ is a $1 \times 1$ matrix, so it equals its transpose $[x]^{\mathsf{T}} A^{\mathsf{T}} [y] = [x]^{\mathsf{T}} A [y] = B(x, y)$.

So properties 2 and 3 make $B \mapsto [B]_b$ a linear equivalence between the module of the bilinear forms and the module of the $n \times n$ matrices. In particular, the bilinear forms on a free module of rank $n$ form a free module of rank $n^2$.

::: mathlib
`LinearMap.BilinForm.toMatrix` · `Mathlib.LinearAlgebra.Matrix.BilinearForm`

The linear equivalence `LinearMap.BilinForm.toMatrix b : BilinForm R M ≃ₗ[R] Matrix n n R` for a basis `b` indexed by a finite type `n`. The entries are `LinearMap.BilinForm.toMatrix_apply`: `toMatrix b B i j = B (b i) (b j)`. The inverse is `Matrix.toBilin b`, with the formula `Matrix.toBilin_apply` of property 1. Property 4 is `LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm`.

<?decl LinearMap.BilinForm.toMatrix?>
:::

On $R^n$ the standard basis $e$ needs no choice, so the matrix of a form has a version without a basis.

**Definition (Standard matrix of a form on $R^n$).** For a bilinear form $B$ on $R^n$, the standard matrix is $[B]_e$, with the entries $B(e_i, e_j)$. It is the form of $[B]_b$ that matrix computations use most.

**Definition (Form of a matrix on $R^n$).** For an $n \times n$ matrix $A$, the form $B_A(x, y) = x^{\mathsf{T}} A y$ on $R^n$. By property 3 it is the inverse of $B \mapsto [B]_e$.

The same construction works for a bilinear map $B : M_1 \times M_2 \to N$ between two modules with the values in a third module.

**Definition (Bilinear map of a matrix).** Let $b$ be a basis of $M_1$ indexed by $n$ and $c$ a basis of $M_2$ indexed by $m$. An $n \times m$ matrix $A$ with the entries in $N$ gives the bilinear map $(x, y) \mapsto \sum_{i, j} [x]_{b,i}\, [y]_{c,j}\, A_{ij}$. It is the inverse of the map $B \mapsto (B(b_i, c_j))_{i,j}$, by the proof of property 3.

**Definition (Standard matrix of a bilinear map).** For a bilinear map $B : R^n \times R^m \to N$, the standard matrix is the $n \times m$ matrix with the entries $B(e_i, e_j)$ in $N$.

- `LinearMap.BilinForm.toMatrix'`: the equivalence `BilinForm R (n → R) ≃ₗ[R] Matrix n n R` with the entries `B (Pi.single i 1) (Pi.single j 1)` (`LinearMap.BilinForm.toMatrix'_apply`).
- `Matrix.toBilin'`: the inverse equivalence, with `Matrix.toBilin'_apply'`, the formula $B(v, w) = v \cdot (A w)$.
- `Matrix.toLinearMap₂`: for bases `b₁` and `b₂`, the equivalence `Matrix n m N ≃ₗ[R] M₁ →ₗ[R] M₂ →ₗ[R] N`, inverse to `LinearMap.toMatrix₂ b₁ b₂`.
- `LinearMap.toMatrix₂'`: the standard matrix of a bilinear map `(n → R) →ₗ (m → R) →ₗ N`; `LinearMap.toMatrix₂_basisFun` identifies it with `LinearMap.toMatrix₂` for the standard bases.

For two modules $M$ and $M'$, a bilinear form $B$ on $M$ and linear maps $l, r : M' \to M$, the composition of $B$ with $l$ and $r$ is the bilinear form on $M'$
$$B \circ (l, r) : (x, y) \mapsto B(l x, r y).$$
It is bilinear, because $l$ and $r$ are linear.

### Theorems and proofs

Recall from Chapter 3 Section 2 the matrix of a linear map. For a basis $c = (c_1, \dots, c_m)$ of $M'$ and a linear map $l : M' \to M$, the matrix $[l]_{b,c}$ is the $n \times m$ matrix whose column $j$ holds the coordinates of $l(c_j)$ in $b$: $l(c_j) = \sum_k ([l]_{b,c})_{kj}\, b_k$.

**Theorem (Matrix of a composition).** Let $B$ be a bilinear form on $M$ with the basis $b$, let $c$ be a basis of $M'$, and let $l, r : M' \to M$ be linear. Put $A = [B]_b$, $L = [l]_{b,c}$ and $Q = [r]_{b,c}$. Then
$$[B \circ (l, r)]_c = L^{\mathsf{T}} A Q.$$

*Proof.* Compute the entry at $(i, j)$. By the definition of the matrix of a linear map,
$$l(c_i) = \sum_k L_{ki}\, b_k, \qquad r(c_j) = \sum_s Q_{sj}\, b_s.$$
By the linearity of $B$ in each argument,
$$B(l c_i, r c_j) = \sum_k \sum_s L_{ki}\, B(b_k, b_s)\, Q_{sj} = \sum_k \sum_s (L^{\mathsf{T}})_{ik}\, A_{ks}\, Q_{sj}.$$
The right side is the entry at $(i, j)$ of the product $L^{\mathsf{T}} A Q$, by the definition of the product of matrices. $\square$

The matrix $L$ has the size $n \times m$, so $L^{\mathsf{T}} A Q$ has the size $m \times m$, as it must for a form on $M'$. The proof uses only the linearity of $l$, $r$ and $B$, so it holds over each commutative ring.

::: mathlib
`LinearMap.BilinForm.toMatrix_comp` · `Mathlib.LinearAlgebra.Matrix.BilinearForm`

The statement `BilinForm.toMatrix c (B.comp l r) = (LinearMap.toMatrix c b l)ᵀ * BilinForm.toMatrix b B * LinearMap.toMatrix c b r`. Here `B.comp l r` is `LinearMap.BilinForm.comp`, the form $B \circ (l, r)$, and `LinearMap.toMatrix c b l` is the matrix of $l$ from the basis `c` to the basis `b`. The cases with one map are `LinearMap.BilinForm.toMatrix_compLeft` and `LinearMap.BilinForm.toMatrix_compRight`.

<?decl LinearMap.BilinForm.toMatrix_comp?>
:::

**Theorem (Change of basis).** Let $b$ and $c$ be two bases of $M$, and let $P$ be the change of basis matrix whose column $j$ holds the coordinates of $c_j$ in $b$. Then
$$[B]_c = P^{\mathsf{T}} [B]_b\, P.$$

*Proof.* Apply the theorem on compositions with $M' = M$ and $l = r = \mathrm{id}$. The form $B \circ (\mathrm{id}, \mathrm{id})$ is $B$, and the matrix $[\mathrm{id}]_{b,c}$ has the column $j$ equal to the coordinates of $c_j$ in $b$, so it is $P$. $\square$

Two square matrices $A$ and $A'$ are congruent if $A' = P^{\mathsf{T}} A P$ for an invertible $P$. By the theorem, the matrices of one bilinear form in all the bases form one class of congruent matrices. Since $\det(P^{\mathsf{T}} A P) = \det(P)^2 \det A$, the determinant of the matrix of a form is determined only up to the square of a unit.

### Examples

**Example (The dot product).** On $R^n$ with the standard basis $e$, the dot product $B(x, y) = \sum_i x_i y_i$ has the entries $B(e_i, e_j) = 1$ if $i = j$ and $0$ otherwise. So $[B]_e = I$, and property 1 reads $x \cdot y = x^{\mathsf{T}} I y$.

**Example (A form on $\mathbb{Q}^2$).** Let $B(x, y) = x_1 y_1 + 2 x_1 y_2 + 3 x_2 y_2$ on $\mathbb{Q}^2$. In the standard basis, $B(e_1, e_1) = 1$, $B(e_1, e_2) = 2$, $B(e_2, e_1) = 0$ and $B(e_2, e_2) = 3$. So
$$[B]_e = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}.$$
The matrix is not symmetric, and indeed $B(e_1, e_2) = 2 \neq 0 = B(e_2, e_1)$, as property 4 predicts. Check property 1 at $x = (1, 1)$ and $y = (1, -1)$: directly, $B(x, y) = 1 - 2 - 3 = -4$, and $\begin{pmatrix} 1 & 1 \end{pmatrix} \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix} \begin{pmatrix} 1 \\ -1 \end{pmatrix} = \begin{pmatrix} 1 & 5 \end{pmatrix} \begin{pmatrix} 1 \\ -1 \end{pmatrix} = -4$.

**Example (A change of basis).** Let $B$ be the dot product on $\mathbb{Q}^2$, and let $c_1 = (1, 1)$, $c_2 = (1, -1)$. The change of basis matrix is $P = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, and
$$[B]_c = P^{\mathsf{T}} I P = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}.$$
Directly: $c_1 \cdot c_1 = 2$, $c_1 \cdot c_2 = 0$ and $c_2 \cdot c_2 = 2$. The matrix $P^{-1} I P = I$ would be wrong here: the rule for endomorphisms does not apply to forms.

**Example (A composition with one map).** Let $B$ be the form with the matrix $A = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$ of the second example, and let $l$ be the map with the matrix $L = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, the swap of the coordinates. With $r = \mathrm{id}$, the form $(x, y) \mapsto B(l x, y)$ has the matrix
$$L^{\mathsf{T}} A = \begin{pmatrix} 0 & 3 \\ 1 & 2 \end{pmatrix}.$$
Check one entry: the entry at $(1, 1)$ is $B(l e_1, e_1) = B(e_2, e_1) = 0$.

**Counterexample (Congruence is not similarity).** The matrices $I$ and $2 I$ over $\mathbb{Q}$ are similar only if they are equal, since $P^{-1} I P = I$. But the last example shows that $2I$ is the matrix of the dot product on $\mathbb{Q}^2$ in another basis. So one bilinear form can have two matrices that are not similar, and the trace and the eigenvalues of the matrix of a form are not invariants of the form.

### The library around it

The definitions are in `Mathlib.LinearAlgebra.Matrix.BilinearForm`. For the standard basis of `n → R`, the version `LinearMap.BilinForm.toMatrix'` needs no basis, and `LinearMap.BilinForm.toMatrix_basisFun` identifies the two. The round trips are `LinearMap.BilinForm.toMatrix_toBilin` and `Matrix.toBilin_toMatrix`, and `LinearMap.BilinForm.toMatrix_symm` says that the inverse equivalence is `Matrix.toBilin b`.

The theorem on the change of basis is `LinearMap.BilinForm.toMatrix_mul_basis_toMatrix`, with the change of basis matrix `Module.Basis.toMatrix` of Chapter 3. The criterion of nondegeneracy, `LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`, is in Section 3. Mathlib defines `LinearMap.BilinForm.toMatrix b` as the case of `LinearMap.toMatrix₂ b b` with one basis, so the general lemmas of Section 3 also apply.

A common error: in `LinearMap.toMatrix c b l` the first basis is the basis of the domain. In `LinearMap.BilinForm.toMatrix_comp` the map `l` goes from the module with the basis `c` to the module with the basis `b`.

### Exercises

1. (A) Find the matrix of the form $B(x, y) = x_1 y_2 - x_2 y_1$ on $\mathbb{Q}^2$ in the standard basis, and in the basis $(1, 1)$, $(0, 1)$.
2. (A) Show that the matrix of a form $B$ is antisymmetric, $A^{\mathsf{T}} = -A$, if $B(x, y) = -B(y, x)$ for all $x, y$.
3. (A) Let $B$ be the form on $\mathbb{Q}^2$ with the matrix $\begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$. Find the matrix of $(x, y) \mapsto B(x, 2 y)$.
4. (B) Let $B$ be a bilinear form and $l = r$ an invertible map. Show that $\det [B \circ (l, l)]_b = \det(l)^2 \det [B]_b$.
5. (B) Show that the rank of the matrix of a bilinear form over a field does not depend on the basis.
6. (B) Find a basis of $\mathbb{Q}^2$ in which the form $B(x, y) = x_1 y_2 + x_2 y_1$ has a diagonal matrix.
7. (C) Over a field of characteristic not $2$, show that each symmetric bilinear form on a space of finite dimension has a diagonal matrix in some basis. Hint: if $B \neq 0$, find $v$ with $B(v, v) \neq 0$ from the identity $2 B(x, y) = B(x + y, x + y) - B(x, x) - B(y, y)$, and use induction on the dimension with the subspace of the $y$ with $B(v, y) = 0$.

### Notes and history

The rule $A \mapsto P^{\mathsf{T}} A P$ explains why the classification of the quadratic forms differs from the classification of the endomorphisms. Over $\mathbb{R}$, the law of inertia of Sylvester says that the numbers of the positive, negative and zero entries of a diagonal matrix of a symmetric form do not depend on the basis. Volume 8 Chapter 6 treats this classification.

### Reference

<?reference?>
