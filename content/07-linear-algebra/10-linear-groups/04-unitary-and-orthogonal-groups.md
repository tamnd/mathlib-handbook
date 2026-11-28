---
title: Unitary and orthogonal groups
kind: theory
modules:
  - Mathlib.LinearAlgebra.UnitaryGroup
explains:
  E3: [Matrix.unitaryGroup, Matrix.orthogonalGroup, Matrix.specialUnitaryGroup, Matrix.specialOrthogonalGroup]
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

## Unitary and orthogonal groups

### Overview

A rotation of the plane keeps the lengths and the angles. Its matrix $A$ satisfies $A^{\mathsf{T}} A = 1$, because the columns of $A$ are the images of the standard basis, and they are again orthonormal. The matrices with this property form the orthogonal group. Over $\mathbb{C}$ the lengths come from the product $\overline{x}^{\mathsf{T}} y$, and the same idea gives the unitary group, with the conjugate transpose in place of the transpose. The conditions $\det A = 1$ cut out the special orthogonal and the special unitary groups.

Section 2 lists these groups in Mathlib. This section proves that they are groups, that a one-sided condition suffices, that their determinants are units of absolute value $1$, that the orthogonal matrices are the matrices that keep the dot product, and that the special orthogonal group of size $2$ is the group of the rotation matrices. It uses the determinant of Chapter 4 and the conjugate transpose of Chapter 3 Section 7.

### Definitions

In this part $\alpha$ is a commutative ring with a star operation $a \mapsto \overline{a}$: an additive map with $\overline{a b} = \overline{a}\, \overline{b}$, $\overline{1} = 1$ and $\overline{\overline{a}} = a$. The main examples are $\mathbb{C}$ with the complex conjugation, and each commutative ring with the trivial star $\overline{a} = a$. For a square matrix $A$ over $\alpha$, the conjugate transpose is $A^*$ with $(A^*)_{ij} = \overline{A_{ji}}$. By Chapter 3 Section 7, $(A B)^* = B^* A^*$, $1^* = 1$ and $(A^*)^* = A$.

**Definition (Unitary group).** The unitary group of size $n$ over $\alpha$ is
$$U_n(\alpha) = \{ A \in M_n(\alpha) : A^* A = 1 \text{ and } A A^* = 1 \}.$$

The motivation is the hermitian product $\langle x, y \rangle = \sum_i \overline{x_i}\, y_i = x^* y$ on $\alpha^n$. A matrix $A$ keeps it, that is, $\langle A x, A y \rangle = \langle x, y \rangle$ for all $x, y$, when $A^* A = 1$. The first properties are these:

1. $U_n(\alpha)$ is a subgroup of $GL_n(\alpha)$, with the inverse $A^{-1} = A^*$. Each element is a unit with the inverse $A^*$ by definition. For $A, B \in U_n(\alpha)$, $(A B)^* (A B) = B^* A^* A B = B^* B = 1$, and in the same way $(A B)(A B)^* = 1$. The identity is in the set. The inverse $A^*$ is in the set, since $(A^*)^* = A$.
2. The determinant of $A \in U_n(\alpha)$ is a unitary element of $\alpha$: $\overline{\det A}\, \det A = 1$. Indeed $\det(A^*) = \overline{\det A}$, because the formula of Leibniz commutes with the star and $\det$ does not change under the transpose (Chapter 4 Section 1). Then $\det(A^*) \det A = \det(A^* A) = 1$. Over $\mathbb{C}$, this says $|\det A| = 1$.
3. A diagonal matrix $\operatorname{diag}(d_1, \dots, d_n)$ is in $U_n(\alpha)$ if and only if $\overline{d_i} d_i = 1$ for each $i$.

::: mathlib
`Matrix.unitaryGroup` · `Mathlib.LinearAlgebra.UnitaryGroup`

`Matrix.unitaryGroup n α` is the submonoid `unitary (Matrix n n α)` of the elements $A$ with `star A * A = 1` and `A * star A = 1`, where the star on matrices is the conjugate transpose (`Matrix.star_eq_conjTranspose`). It has a group structure with the inverse `star A` (`Matrix.UnitaryGroup.inv_val`). Property 2 is `Matrix.det_of_mem_unitary`, and property 3 is `Matrix.diagonal_mem_unitary`.

<?decl Matrix.unitaryGroup?>
:::

**Definition (Orthogonal group).** For a commutative ring $R$, the orthogonal group of size $n$ is
$$O_n(R) = \{ A \in M_n(R) : A^{\mathsf{T}} A = 1 \text{ and } A A^{\mathsf{T}} = 1 \}.$$
It is the unitary group $U_n(R)$ for the trivial star, since then $A^* = A^{\mathsf{T}}$.

The first properties follow from those of the unitary group. $O_n(R)$ is a subgroup of $GL_n(R)$ with the inverse $A^{\mathsf{T}}$. Its elements satisfy $(\det A)^2 = 1$. Over a domain, this means $\det A = \pm 1$, since $(\det A - 1)(\det A + 1) = 0$.

::: mathlib
`Matrix.orthogonalGroup` · `Mathlib.LinearAlgebra.UnitaryGroup`

`Matrix.orthogonalGroup n R` is defined as `Matrix.unitaryGroup n R` with the trivial star `starRingOfComm`, which the file makes a local instance. The membership lemmas are `Matrix.mem_orthogonalGroup_iff` for $A A^{\mathsf{T}} = 1$ and `Matrix.mem_orthogonalGroup_iff'` for $A^{\mathsf{T}} A = 1$.

<?decl Matrix.orthogonalGroup?>
:::

**Definition (Special unitary and special orthogonal groups).** The special unitary group is $SU_n(\alpha) = \{ A \in U_n(\alpha) : \det A = 1 \}$. For a commutative ring $R$ with the trivial star, the special orthogonal group is $SO_n(R) = \{ A \in O_n(R) : \det A = 1 \}$.

Both are subgroups: they are the intersections of $U_n(\alpha)$ and $O_n(R)$ with the special linear group $SL_n$ of Section 3, and an intersection of two subgroups is a subgroup. Each is the kernel of $\det$ restricted to $U_n(\alpha)$ or $O_n(R)$, so each is a normal subgroup.

::: mathlib
`Matrix.specialUnitaryGroup` · `Mathlib.LinearAlgebra.UnitaryGroup`

`Matrix.specialUnitaryGroup n α` is the submonoid `unitaryGroup n α ⊓ MonoidHom.mker detMonoidHom`, the unitary matrices with determinant $1$ (`Matrix.mem_specialUnitaryGroup_iff`). It has a group structure with the inverse `star A` (`Matrix.star_eq_inv`).

<?decl Matrix.specialUnitaryGroup?>
:::

::: mathlib
`Matrix.specialOrthogonalGroup` · `Mathlib.LinearAlgebra.UnitaryGroup`

`Matrix.specialOrthogonalGroup n R` is `Matrix.specialUnitaryGroup n R` with the trivial star, and `Matrix.mem_specialOrthogonalGroup_iff` gives the two conditions. The docstrings of the special groups say that the definitions are correct only if $2$ is invertible in the ring.

<?decl Matrix.specialOrthogonalGroup?>
:::

### Theorems and proofs

**Theorem (One condition suffices).** Let $A \in M_n(\alpha)$. If $A^* A = 1$, then $A A^* = 1$. So $A \in U_n(\alpha)$ if and only if $A^* A = 1$, and also if and only if $A A^* = 1$.

*Proof.* From $A^* A = 1$, $\det(A^*) \det A = 1$ by the multiplicativity of Chapter 4 Section 2. So $\det A$ is a unit, and $A$ has an inverse $A^{-1}$ by the theorem on invertibility of the same section. Then $A^* = A^* (A A^{-1}) = (A^* A) A^{-1} = A^{-1}$, so $A A^* = A A^{-1} = 1$. The other direction is the same with the roles of $A$ and $A^*$ exchanged. $\square$

**Theorem (Orthogonal matrices keep the dot product).** Let $R$ be a commutative ring and $A \in M_n(R)$. Then $A \in O_n(R)$ if and only if $(A x) \cdot (A y) = x \cdot y$ for all $x, y \in R^n$, where $x \cdot y = x^{\mathsf{T}} y$.

*Proof.* For all $x, y$, $(A x) \cdot (A y) = x^{\mathsf{T}} A^{\mathsf{T}} A y$. If $A^{\mathsf{T}} A = 1$, this is $x^{\mathsf{T}} y$. Conversely, let the identity hold. Take $x = e_i$ and $y = e_j$, the standard basis vectors. Then $(A^{\mathsf{T}} A)_{ij} = e_i^{\mathsf{T}} A^{\mathsf{T}} A e_j = e_i^{\mathsf{T}} e_j$, which is $1$ for $i = j$ and $0$ otherwise. So $A^{\mathsf{T}} A = 1$, and $A \in O_n(R)$ by the theorem on one condition, applied with the trivial star. $\square$

The same proof shows that $A \in U_n(\alpha)$ if and only if $A$ keeps the hermitian product $x^* y$.

**Theorem (The group $SO_2$).** Let $R$ be a commutative ring. A matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ is in $SO_2(R)$ if and only if $d = a$, $b = -c$ and $a^2 + b^2 = 1$. So
$$SO_2(R) = \Big\{ \begin{pmatrix} a & -c \\ c & a \end{pmatrix} : a^2 + c^2 = 1 \Big\}.$$

*Proof.* Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. The condition $A A^{\mathsf{T}} = 1$ reads $a^2 + b^2 = 1$, $a c + b d = 0$ and $c^2 + d^2 = 1$, and the condition $\det A = 1$ reads $a d - b c = 1$. Suppose these hold. Then
$$d = d (a^2 + b^2) = a (a d) + b (b d) = a (1 + b c) + b (-a c) = a,$$
$$-c = -c (a^2 + b^2) = -a (a c) - b (b c) = a (b d) - b (a d - 1) = b.$$
So $d = a$ and $b = -c$. Conversely, if $d = a$, $b = -c$ and $a^2 + b^2 = 1$, then $a^2 + b^2 = 1$, $a c + b d = a c - c a = 0$, $c^2 + d^2 = b^2 + a^2 = 1$, and $a d - b c = a^2 + c^2 = 1$. So $A A^{\mathsf{T}} = 1$ and $\det A = 1$, and $A \in SO_2(R)$ by the theorem on one condition. $\square$

Over $\mathbb{R}$, each pair $(a, c)$ with $a^2 + c^2 = 1$ is $(\cos \theta, \sin \theta)$ for some angle $\theta$. So $SO_2(\mathbb{R})$ is the group of the rotations $\begin{pmatrix} \cos \theta & -\sin \theta \\ \sin \theta & \cos \theta \end{pmatrix}$. The product of two rotations is the rotation by the sum of the angles, by the addition formulas of $\cos$ and $\sin$, so $SO_2(\mathbb{R})$ is commutative.

::: mathlib
`Matrix.of_mem_specialOrthogonalGroup_fin_two_iff` · `Mathlib.LinearAlgebra.UnitaryGroup`

The theorem on $SO_2$: `!![a, b; c, d] ∈ Matrix.specialOrthogonalGroup (Fin 2) R ↔ a = d ∧ b = -c ∧ a ^ 2 + b ^ 2 = 1`. The form for a matrix given by its entries is `Matrix.mem_specialOrthogonalGroup_fin_two_iff`.

<?decl Matrix.of_mem_specialOrthogonalGroup_fin_two_iff?>
:::

### Examples

**Example (A reflection).** The matrix $F = \operatorname{diag}(1, -1)$ over $\mathbb{R}$ satisfies $F^{\mathsf{T}} F = 1$, so $F \in O_2(\mathbb{R})$. Its determinant is $-1$, so $F \notin SO_2(\mathbb{R})$. It is the reflection in the first axis. Each element of $O_2(\mathbb{R})$ with determinant $-1$ is $R F$ for a rotation $R$, since $\det(A F^{-1}) = 1$.

**Example (An element of $SU_2$).** Let $i$ be a square root of $-1$ in $\mathbb{C}$ and
$$A = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}, \qquad A^* = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ -i & 1 \end{pmatrix}.$$
Then $A^* A = \tfrac12 \begin{pmatrix} 1 + 1 & i - i \\ -i + i & 1 + 1 \end{pmatrix} = 1$, so $A \in U_2(\mathbb{C})$. Also $\det A = \tfrac12 (1 - i^2) = 1$, so $A \in SU_2(\mathbb{C})$. The diagonal matrix $\operatorname{diag}(i, 1)$ is in $U_2(\mathbb{C})$ by property 3, with the determinant $i$, so it is not in $SU_2(\mathbb{C})$.

**Counterexample (Complex orthogonal matrices).** Over $\mathbb{C}$ with the trivial star, the theorem on $SO_2$ allows $a = 2$ and $c = i \sqrt{3}$, since $4 + (i \sqrt{3})^2 = 4 - 3 = 1$. So
$$A = \begin{pmatrix} 2 & -i \sqrt{3} \\ i \sqrt{3} & 2 \end{pmatrix} \in SO_2(\mathbb{C}).$$
But $A$ is not unitary: the entry at $(1, 1)$ of $A^* A$ is $\overline{2} \cdot 2 + \overline{i \sqrt{3}} \cdot i \sqrt{3} = 4 + 3 = 7$. So over $\mathbb{C}$ the orthogonal group and the unitary group differ, and the entries of a complex orthogonal matrix need not be bounded.

**Example (Permutation matrices).** For a permutation $\sigma$ of $n$, the permutation matrix $P_\sigma$ has the columns $e_{\sigma(1)}, \dots, e_{\sigma(n)}$. These columns are orthonormal, so $P_\sigma^{\mathsf{T}} P_\sigma = 1$ and $P_\sigma \in O_n(R)$ for each commutative ring $R$. Its determinant is the sign of $\sigma$, so $P_\sigma \in SO_n(R)$ when $\sigma$ is even.

### The library around it

The definitions are in `Mathlib.LinearAlgebra.UnitaryGroup`. The general submonoid `unitary` of a monoid with a star is in the algebra library. The inclusion into the general linear group of Section 3 is `Matrix.UnitaryGroup.embeddingGL`, built from `Matrix.UnitaryGroup.toGL`. The unitary matrices are closed under the transpose (`Matrix.transpose_mem_unitaryGroup_iff`) and under the Kronecker product of Chapter 3 Section 8 (`Matrix.kronecker_mem_unitary`).

The relation with the orthogonal group of a quadratic form, and the inner product spaces over $\mathbb{R}$ and $\mathbb{C}$, are outside this volume: Volume 8 treats the quadratic forms, and Volume 16 treats the inner product spaces.

A common error: the lemmas on `Matrix.orthogonalGroup` need the trivial star. Over $\mathbb{C}$ the default star is the conjugation, so `Matrix.unitaryGroup n ℂ` is the unitary group, and the orthogonal group needs `starRingOfComm` as a local instance.

### Exercises

1. (A) Show that $\frac{1}{5} \begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix}$ is in $SO_2(\mathbb{Q})$.
2. (A) Show that each element of $O_n(\mathbb{R})$ has columns of length $1$.
3. (A) Find all the diagonal matrices in $O_3(\mathbb{Z})$, and count them.
4. (B) Show that $SO_2(\mathbb{F}_3)$ has $4$ elements. Hint: count the pairs $(a, c)$ with $a^2 + c^2 = 1$ in $\mathbb{F}_3$.
5. (B) Show that $\begin{pmatrix} a & -\overline{c} \\ c & \overline{a} \end{pmatrix}$ is in $SU_2(\mathbb{C})$ when $|a|^2 + |c|^2 = 1$.
6. (B) Show that each eigenvalue $\mu$ of a matrix in $U_n(\mathbb{C})$ has $|\mu| = 1$. Hint: compare $\langle A x, A x \rangle$ and $\langle x, x \rangle$ for an eigenvector $x$.
7. (C) Show that $O_2(\mathbb{R})$ is not commutative, and that its commutator subgroup is $SO_2(\mathbb{R})$.

### Notes and history

The orthogonal and the unitary groups are the classical groups of the symmetric and the hermitian forms. Over a field of characteristic $2$, the condition $\det A = 1$ does not give the usual special orthogonal group, because $-1 = 1$. The docstrings of Mathlib note this limit.

### Reference

<?reference?>
