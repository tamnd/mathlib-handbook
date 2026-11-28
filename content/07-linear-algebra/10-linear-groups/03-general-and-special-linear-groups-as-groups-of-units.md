---
title: The general and special linear groups as groups of units
kind: theory
modules:
  - Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
  - Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
  - Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
explains:
  E3: [LinearMap.GeneralLinearGroup, Matrix.GeneralLinearGroup, Matrix.SpecialLinearGroup]
  E1: auto
families: []
requires: [V05, V07.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The general and special linear groups as groups of units

### Overview

Sections 1 and 2 list the forms of the general and the special linear groups in Mathlib. This section proves the basic facts about these groups in full. The plan is short. The invertible elements of each monoid form a group, the group of units. The general linear group of a module is the group of units of its ring of endomorphisms, and the general linear group of matrices is the group of units of the matrix ring. A basis identifies the two groups. Over a commutative ring, a matrix is a unit if and only if its determinant is a unit, and the determinant is a surjective group homomorphism to the units of the ring. Its kernel is the special linear group.

The section uses the groups, the homomorphisms and the kernels of Volume 5, the matrix of a linear map of Chapter 3 Section 2, and the determinant of Chapter 4.

### Definitions

For a monoid $S$, an element $u \in S$ is a unit if there is $v \in S$ with $u v = v u = 1$. The element $v$ is unique: if $v'$ also has this property, then $v = v (u v') = (v u) v' = v'$. It is the inverse $u^{-1}$. The units of $S$ form a group $S^\times$ under the product of $S$, since $(u w)(w^{-1} u^{-1}) = 1 = (w^{-1} u^{-1})(u w)$ and $1$ is a unit.

**Definition (General linear group of a module).** For a ring $R$ and an $R$-module $M$, the general linear group $GL(M)$ is the group of units of the ring $\operatorname{End}_R(M)$ of the linear maps $M \to M$, with the composition as the product.

The motivation is the symmetry of a module: the elements of $GL(M)$ are the changes of coordinates that keep all the linear structure. The first properties are these:

1. A linear map $f : M \to M$ is in $GL(M)$ if and only if it is bijective. If $f g = g f = \mathrm{id}$, then $f$ is bijective. Conversely, let $f$ be bijective, with the inverse map $g$. Then $g$ is linear: $f(g(x) + g(y)) = x + y = f(g(x + y))$ and $f$ is injective, so $g(x + y) = g(x) + g(y)$, and the same argument works for $g(c x)$.
2. So $GL(M)$ is the group of the linear automorphisms of $M$, the linear equivalences $M \simeq M$.
3. Let $R = K$ be a field and $\dim M$ finite. Then $f \in GL(M)$ if and only if $f$ is injective, if and only if $f$ is surjective. This is the theorem of rank and nullity of Chapter 2 Section 3.

::: mathlib
`LinearMap.GeneralLinearGroup` · `Mathlib.LinearAlgebra.GeneralLinearGroup.Basic`

`LinearMap.GeneralLinearGroup R M` is defined as `(M →ₗ[R] M)ˣ`, the group `Units` of the monoid of the endomorphisms. Property 2 is the group isomorphism `LinearMap.GeneralLinearGroup.generalLinearEquiv R M` to `M ≃ₗ[R] M`, with the two directions `LinearMap.GeneralLinearGroup.toLinearEquiv` and `LinearMap.GeneralLinearGroup.ofLinearEquiv`.

<?decl LinearMap.GeneralLinearGroup?>
:::

**Definition (General linear group of matrices).** For a finite index set $n$ and a ring $R$, the general linear group $GL_n(R)$ is the group of units of the ring $M_n(R)$ of the $n \times n$ matrices over $R$.

The motivation: the matrices in $GL_n(R)$ are the matrices of the automorphisms of $R^n$, and they are the change of basis matrices of Chapter 3 Section 2. The first properties are these:

1. Let $R$ be commutative. Then $A \in GL_n(R)$ if and only if $\det A$ is a unit of $R$. This is the theorem on invertibility of Chapter 4 Section 2. The inverse is $A^{-1} = (\det A)^{-1} \operatorname{adj} A$, by the adjugate identity of the same section.
2. Over a field, $A \in GL_n(K)$ if and only if $\det A \neq 0$.
3. Over $\mathbb{Z}$, the units are $\pm 1$, so $GL_n(\mathbb{Z})$ is the set of the integer matrices with $\det A = \pm 1$.

::: mathlib
`Matrix.GeneralLinearGroup` · `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs`

`Matrix.GeneralLinearGroup n R` is defined as `(Matrix n n R)ˣ`, with the notation `GL n R`. An element is a structure with the matrix, its inverse and the two equations. The inverse is the inverse matrix of Chapter 4 by `Matrix.GeneralLinearGroup.coe_inv`. To make an element from a matrix with a unit determinant, use `Matrix.GeneralLinearGroup.mk''`, and over a field use `Matrix.GeneralLinearGroup.mkOfDetNeZero`.

<?decl Matrix.GeneralLinearGroup?>
:::

**Definition (Special linear group).** For a finite index set $n$ and a commutative ring $R$, the special linear group is
$$SL_n(R) = \{ A \in M_n(R) : \det A = 1 \}.$$

The motivation: over $\mathbb{R}$, $|\det A|$ is the factor by which $A$ multiplies the volumes, and the sign of $\det A$ tells if $A$ keeps the orientation. So $SL_n(\mathbb{R})$ is the group of the linear maps that keep the volume and the orientation. The first properties are these:

1. $SL_n(R)$ is a group under the product of matrices. Each $A$ with $\det A = 1$ is in $GL_n(R)$, by property 1 of $GL_n$. The set is closed under products, since $\det(A B) = \det A \det B = 1$ by the multiplicativity of Chapter 4 Section 2. It contains $1$. It is closed under inverses: $\det(A^{-1}) \det A = \det 1 = 1$, so $\det(A^{-1}) = 1$.
2. The inverse of $A \in SL_n(R)$ is the adjugate $\operatorname{adj} A$, by the adjugate identity.
3. For $n = 2$, the inverse is $\begin{pmatrix} a & b \\ c & d \end{pmatrix}^{-1} = \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$.

::: mathlib
`Matrix.SpecialLinearGroup` · `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`

`Matrix.SpecialLinearGroup n R` is the subtype `{ A : Matrix n n R // A.det = 1 }` with its own group structure, and the notation `SL(m, R)` in the namespace MatrixGroups. The product and the inverse are those of the matrices: `Matrix.SpecialLinearGroup.coe_mul`, and `Matrix.SpecialLinearGroup.coe_inv` for property 2. The inclusion into `GL n R` is `Matrix.SpecialLinearGroup.toGL`.

<?decl Matrix.SpecialLinearGroup?>
:::

### Theorems and proofs

**Theorem (Matrices of automorphisms).** Let $R$ be a commutative ring and $M$ an $R$-module with a basis $b$ indexed by a finite set $n$. Then the map $f \mapsto [f]_b$, the matrix of $f$ in the basis $b$, restricts to a group isomorphism $GL(M) \cong GL_n(R)$.

*Proof.* By the theorems on maps and matrices and on composition of Chapter 3 Section 2, the map $\Phi : f \mapsto [f]_b$ is a bijection $\operatorname{End}_R(M) \to M_n(R)$ with $\Phi(f \circ g) = \Phi(f) \Phi(g)$. Also $\Phi(\mathrm{id}) = I$, since $\mathrm{id}(b_j) = b_j$. So $\Phi$ is an isomorphism of monoids. An isomorphism of monoids maps units to units: if $f g = g f = \mathrm{id}$, then $\Phi(f) \Phi(g) = \Phi(g) \Phi(f) = I$. The inverse isomorphism $\Phi^{-1}$ also maps units to units. So $\Phi$ restricts to a bijection $GL(M) \to GL_n(R)$, and it is a homomorphism. $\square$

The isomorphism depends on the basis. A second basis $b'$ gives the isomorphism $f \mapsto [f]_{b'} = P^{-1} [f]_b P$, with the change of basis matrix $P$, by the theorem on the change of basis of Chapter 3 Section 2. So the two isomorphisms differ by the conjugation by $P$.

**Theorem (The determinant homomorphism).** Let $R$ be a commutative ring and $n$ a nonempty finite set. Then $\det : GL_n(R) \to R^\times$ is a surjective group homomorphism with the kernel $SL_n(R)$. So $SL_n(R)$ is a normal subgroup of $GL_n(R)$, and $GL_n(R) / SL_n(R) \cong R^\times$.

*Proof.* For $A \in GL_n(R)$, $\det A$ is a unit, by property 1 of $GL_n$. The map is a homomorphism by the multiplicativity of the determinant. For a unit $u$, choose an index $k \in n$ and let $D(u)$ be the diagonal matrix with $u$ at the position $(k, k)$ and $1$ at the other diagonal positions. By the theorem on triangular matrices of Chapter 4 Section 1, $\det D(u) = u$. So the map is surjective. Its kernel is the set of the units with $\det A = 1$, which is $SL_n(R)$. A kernel is a normal subgroup, and the first isomorphism theorem of Volume 5 gives $GL_n(R) / SL_n(R) \cong R^\times$. $\square$

The proof gives also a decomposition: each $A \in GL_n(R)$ is $A = B\, D(\det A)$ with $B = A\, D(\det A)^{-1} \in SL_n(R)$, since $\det B = \det A \cdot (\det A)^{-1} = 1$.

### Examples

**Example (An element of $GL_2(\mathbb{Z})$).** Let $A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. Then $\det A = 1$, so $A \in SL_2(\mathbb{Z}) \subseteq GL_2(\mathbb{Z})$, and $A^{-1} = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$ by property 3 of $SL_n$. Check: $A A^{-1} = \begin{pmatrix} 2 - 1 & -2 + 2 \\ 1 - 1 & -1 + 2 \end{pmatrix} = I$. The matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has the determinant $-1$, so it is in $GL_2(\mathbb{Z})$ but not in $SL_2(\mathbb{Z})$.

**Counterexample (Injective but not invertible).** Let $A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{Z}$. The map $x \mapsto A x$ on $\mathbb{Z}^2$ is injective, but $\det A = 2$ is not a unit of $\mathbb{Z}$, so $A \notin GL_2(\mathbb{Z})$. Indeed $(1, 0)$ is not in the image. Over $\mathbb{Q}$ the same matrix is in $GL_2(\mathbb{Q})$, with the inverse $\operatorname{diag}(\tfrac12, 1)$. So property 3 of $GL(M)$ needs a field.

**Counterexample (Infinite dimension).** On the space $\mathbb{Q}[X]$, the map $p \mapsto X p$ is linear and injective, but $1$ is not in its image. So it is not in $GL(\mathbb{Q}[X])$, and property 3 of $GL(M)$ needs the finite dimension.

**Example (The group $GL_2(\mathbb{F}_2)$).** Over the field $\mathbb{F}_2$ with two elements, a $2 \times 2$ matrix is invertible if and only if its columns are independent: the first column is one of the $3$ nonzero vectors, and the second column is one of the $2$ vectors that are not in the line of the first. So $GL_2(\mathbb{F}_2)$ has $3 \cdot 2 = 6$ elements. The only unit of $\mathbb{F}_2$ is $1$, so the determinant homomorphism is trivial and $SL_2(\mathbb{F}_2) = GL_2(\mathbb{F}_2)$.

**Example (The decomposition by the determinant).** Over $\mathbb{Q}$, let $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$, with $\det A = -2$. Take $k = 2$, so $D(-2) = \operatorname{diag}(1, -2)$. Then
$$B = A\, D(-2)^{-1} = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & -\tfrac12 \end{pmatrix} = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix},$$
and $\det B = -2 + 3 = 1$. So $A = B\, \operatorname{diag}(1, -2)$ with $B \in SL_2(\mathbb{Q})$.

### The library around it

The isomorphism of the theorem on matrices of automorphisms is `Matrix.GeneralLinearGroup.toLin'` for a basis, and `Matrix.GeneralLinearGroup.toLin` for the standard basis of `n → R`. The determinant homomorphism is `Matrix.GeneralLinearGroup.det`, with the value `Matrix.GeneralLinearGroup.val_det_apply` and the surjectivity `Matrix.GeneralLinearGroup.det_surjective`. The equality of the kernel and the special linear group is `Matrix.SpecialLinearGroup.range_toGL_eq_ker_det`, and `Matrix.SpecialLinearGroup.toGLKerEquiv` is the isomorphism of the groups. The criterion of property 1 of $GL_n$ is `Matrix.isUnit_iff_isUnit_det`.

Section 1 has the center, the projective group and the number of elements of $GL_n(\mathbb{F}_q)$, `Matrix.card_GL_field`. Section 2 has the center of $SL_n(R)$ and the generators of $SL_2(\mathbb{Z})$.

A common error: an element of `Matrix.SpecialLinearGroup n R` is not a matrix, and its image in `GL n R` is `Matrix.SpecialLinearGroup.toGL A`, not $A$. Use the coercion to a matrix to compute with the entries.

### Exercises

1. (A) Find the inverse of $\begin{pmatrix} 3 & 5 \\ 1 & 2 \end{pmatrix}$ in $SL_2(\mathbb{Z})$.
2. (A) Show that $\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ is in $GL_2(\mathbb{Q})$ but not in $GL_2(\mathbb{Z})$.
3. (A) Show that the upper triangular matrices with $1$ on the diagonal form a subgroup of $SL_n(R)$.
4. (B) Show that $GL_2(\mathbb{F}_3)$ has $48$ elements and $SL_2(\mathbb{F}_3)$ has $24$ elements.
5. (B) Let $R$ be commutative and $u \in R^\times$. Show that the scalar matrix $u I$ is in $SL_n(R)$ if and only if $u^{|n|} = 1$.
6. (B) Show that $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ are conjugate in $GL_2(\mathbb{Q})$. Hint: use the matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.
7. (C) Let $R$ be commutative and $n$ nonempty. Show that the commutator $A B A^{-1} B^{-1}$ of two elements of $GL_n(R)$ lies in $SL_n(R)$, and that $SL_n(R)$ contains the commutator subgroup of $GL_n(R)$.

### Notes and history

The groups $GL_n$ and $SL_n$ over the finite fields give many finite simple groups, through the quotient $PSL_n$ of Section 2. The definition of $GL(M)$ as the group of units of a monoid makes the general results on units, such as the uniqueness of the inverse, available without a new proof.

### Reference

<?reference?>
