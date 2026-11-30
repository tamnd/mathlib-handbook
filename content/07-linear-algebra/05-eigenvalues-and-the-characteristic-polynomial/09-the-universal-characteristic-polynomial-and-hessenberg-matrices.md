---
title: The universal characteristic polynomial and Hessenberg matrices
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
  - Mathlib.Algebra.Module.LinearMap.Polynomial
  - Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
  - Mathlib.LinearAlgebra.Matrix.Hessenberg.Similarity
explains:
  E3: [Matrix.charpoly.univ, LinearMap.polyCharpoly, Matrix.IsUpperHessenberg, Matrix.Hessenberg.Similarity.charpoly_eq]
  E2: [Matrix.charpoly.univ_map_eval₂Hom, Matrix.charpoly.univ_coeff_isHomogeneous, Matrix.toMvPolynomial, LinearMap.IsNilRegular, Matrix.isUpperHessenberg_iff, Matrix.isUpperHessenberg_fin_iff, Matrix.IsUpperTriangular.isUpperHessenberg, Matrix.Hessenberg.Similarity]
  E1: auto
lower:
  Matrix.charpoly.univ_map_eval₂Hom: "the universal property of the universal characteristic polynomial, a consequence of the fact that the determinant commutes with ring homomorphisms"
  Matrix.charpoly.univ_coeff_isHomogeneous: "a corollary of the formula of Section 2 for the coefficients as sums of principal minors"
  Matrix.toMvPolynomial: "a definition that turns each row of a matrix into a linear polynomial; it is a tool for the construction of LinearMap.polyCharpoly"
  LinearMap.IsNilRegular: "a definition by one nonzero coefficient, used in Mathlib for the regular elements of Lie algebras; its two lemmas follow from the bound by the nil rank"
  Matrix.isUpperHessenberg_iff: "the statement that the definition of Matrix.IsUpperHessenberg unfolds, true by definition"
  Matrix.isUpperHessenberg_fin_iff: "the form of the definition of Matrix.IsUpperHessenberg for indices in Fin n, with the successor written as j + 1"
  Matrix.IsUpperTriangular.isUpperHessenberg: "a one line consequence of the definitions, since j is less than its successor"
  Matrix.Hessenberg.Similarity: "a structure that stores a certificate of a similarity; its only theorem is Matrix.Hessenberg.Similarity.charpoly_eq"
families: []
requires: [V07.C04, V06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The universal characteristic polynomial and Hessenberg matrices

### Overview

The characteristic polynomial $\chi_A = \det(X I - A)$ of an $n \times n$ matrix is a polynomial expression in the entries of $A$, with integer coefficients. This section makes that statement exact, and uses it in two directions.

The first direction is the universal characteristic polynomial. Replace the entries of $A$ by $n^2$ independent variables $U_{ij}$. The result is one polynomial whose coefficients are polynomials in the $U_{ij}$. Each characteristic polynomial over each commutative ring is a substitution of values into this one polynomial. The coefficients are homogeneous: the coefficient of $X^{n-k}$ has the degree $k$ in the variables. Section 3 of this chapter uses this polynomial for a family of endomorphisms $\varphi(x)$ that depends linearly on a parameter $x$. This section defines the polynomial of the family in full, proves its two main properties, and defines the nil rank and the nil regular elements.

The second direction is the Hessenberg form. A matrix is upper Hessenberg when all its entries below the first subdiagonal are $0$. Each square matrix over a field is similar to an upper Hessenberg matrix, and the characteristic polynomial of a Hessenberg matrix is easy to compute. Mathlib does not compute this form. It stores a certificate of the similarity, and a theorem gives the equality of the characteristic polynomials.

### Definitions

In this section $R$ is a commutative ring, and $n$ is a finite index set with $|n|$ elements. For a set of variables, $R[Y_k]$ denotes the ring of polynomials in the variables $Y_k$ with coefficients in $R$, as in Volume 6.

**Definition (Universal characteristic polynomial).** Let $U$ be the $n \times n$ matrix over $R[U_{ij}]$ whose entry $(i, j)$ is the variable $U_{ij}$. The universal characteristic polynomial is
$$\chi_{\mathrm{univ}} = \det(X I - U) \in R[U_{ij}][X].$$

It is monic of degree $|n|$, by Section 1 for the ring $R[U_{ij}]$. The reason for the definition is the method of the generic matrix. An identity between polynomial expressions in the entries of a matrix holds for all matrices over all commutative rings when it holds for $U$. The ring $\mathbb{Z}[U_{ij}]$ is a domain, so more methods are available for $U$ than for an arbitrary matrix.

::: mathlib
`Matrix.charpoly.univ` · `Mathlib.LinearAlgebra.Matrix.Charpoly.Univ`

`Matrix.charpoly.univ R n` is an abbreviation for the characteristic polynomial of `Matrix.mvPolynomialX n n R`, the matrix of the variables. Its type is `Polynomial (MvPolynomial (n × n) R)`: the variables are indexed by the pairs $(i, j)$. The first properties are `Matrix.charpoly.univ_monic`, `Matrix.charpoly.univ_natDegree` for a nontrivial ring, and `Matrix.charpoly.univ_coeff_card`.

<?decl Matrix.charpoly.univ?>
:::

**Definition (Rows as linear polynomials).** Let $M$ be an $m \times n$ matrix over $R$. For each row $i$, the linear polynomial of the row is $\sum_{j} M_{ij} Y_j \in R[Y_j]$. Its value at a vector $c$ is $(M c)_i$.

This is `Matrix.toMvPolynomial M i`. For a linear map with bases of the domain and of the codomain, `LinearMap.toMvPolynomial` applies the definition to the matrix of the map.

**Definition (Characteristic polynomial of a linear family).** Let $L$ and $M$ be finite free modules over $R$, and $\varphi : L \to \operatorname{End}_R(M)$ a linear map. Fix a basis $b_1, \dots, b_d$ of $L$ and a basis of $M$ with $|n|$ elements, and let $A_k$ be the matrix of $\varphi(b_k)$. Put
$$P_{ij} = \sum_{k=1}^{d} (A_k)_{ij} Y_k \in R[Y_1, \dots, Y_d].$$
The characteristic polynomial of the family is the polynomial in $R[Y_1, \dots, Y_d][X]$ that comes from $\chi_{\mathrm{univ}}$ by the substitution of $P_{ij}$ for $U_{ij}$.

Equivalently, it is $\det(X I - P)$ for the matrix $P = \sum_k Y_k A_k$ with entries $P_{ij}$. It depends on the basis of $L$, since the variables are the coordinates in this basis. It does not depend on the basis of $M$: it is the characteristic polynomial of the base change of $\varphi$ at $\sum_k Y_k b_k$.

::: mathlib
`LinearMap.polyCharpoly` · `Mathlib.Algebra.Module.LinearMap.Polynomial`

For `φ : L →ₗ[R] Module.End R M` and a basis `b : Module.Basis ι R L` with a finite index type, `LinearMap.polyCharpoly φ b` has the type `Polynomial (MvPolynomial ι R)`. The module $M$ must be free and finite. Mathlib uses the basis of $M$ that `Module.Free` provides, and `LinearMap.polyCharpoly_eq_of_basis` gives the same polynomial for each other basis of $M$.

<?decl LinearMap.polyCharpoly?>
:::

**Definition (Nil rank and nil regular elements).** Let $R$ be nontrivial. The nil rank of $\varphi$ is the smallest $r$ such that the coefficient of $X^r$ in the characteristic polynomial of the family is not the zero polynomial. An element $x \in L$ is nil regular when the coefficient of $X^r$ in $\chi_{\varphi(x)}$ is not $0$.

The nil rank does not depend on the basis of $L$, by `LinearMap.nilRank_eq_polyCharpoly_natTrailingDegree`. For the adjoint representation of a Lie algebra, the nil regular elements are the regular elements, and the nil rank is the rank of the Lie algebra.

**Definition (Upper Hessenberg matrix).** Let the index set $n$ have a total order with a successor function $j \mapsto j^{+}$, for example $\{1, \dots, N\}$ with $j^{+} = j + 1$. A square matrix $H$ is upper Hessenberg when $H_{ij} = 0$ for all $i, j$ with $j^{+} < i$.

For the indices $1, \dots, N$, the condition is $H_{ij} = 0$ for $i > j + 1$: only the upper triangle, the diagonal and the first subdiagonal can have nonzero entries. Mathlib requires only a preorder with a successor function on the indices. On a type with a largest element, the successor of the largest element is the element itself.

::: mathlib
`Matrix.IsUpperHessenberg` · `Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs`

The definition `M.IsUpperHessenberg` is `∀ ⦃i j⦄, Order.succ j < i → M i j = 0`, for `M : Matrix m m R` with `[Zero R]`, `[Preorder m]` and `[SuccOrder m]`. The lemma `Matrix.isUpperHessenberg_iff` restates it, and `Matrix.isUpperHessenberg_fin_iff` gives the form `∀ i j : Fin n, (j : ℕ) + 1 < i → M i j = 0` for the indices `Fin n`.

<?decl Matrix.IsUpperHessenberg?>
:::

**Definition (Hessenberg certificate).** A Hessenberg certificate for an $n \times n$ matrix $A$ is a triple $(\sigma, L, H)$ of a permutation $\sigma$ of the indices, a lower triangular matrix $L$ with all diagonal entries nonzero, and an upper Hessenberg matrix $H$, such that $A^{\sigma} L = L H$. Here $A^{\sigma}$ is the matrix with the entries $A^{\sigma}_{ij} = A_{\sigma^{-1}(i) \sigma^{-1}(j)}$: the row and the column $i$ of $A$ move to the place $\sigma(i)$.

This is `Matrix.Hessenberg.Similarity A`, with the fields `σ`, `L`, `H` and the equation `mul_eq_mul`. The certificate does not require $L$ to be invertible over $R$: a nonzero determinant is sufficient for the theorem below.

### Theorems and proofs

#### The universal property

The first theorem says that $\chi_{\mathrm{univ}}$ contains all characteristic polynomials of size $n$. It needs one fact from Chapter 4: the determinant is given by the formula of Leibniz, a sum over the permutations of signed products of entries. So a ring homomorphism $g : A \to B$ commutes with the determinant, $g(\det N) = \det(g(N))$, where $g(N)$ is the matrix of the images of the entries.

**Theorem (Specialization).** Let $f : R \to S$ be a homomorphism of commutative rings, and let $M$ be an $n \times n$ matrix over $S$. Let $\mathrm{ev}_M : R[U_{ij}] \to S$ be the ring homomorphism that is $f$ on the constants and sends $U_{ij}$ to $M_{ij}$. Apply $\mathrm{ev}_M$ to each coefficient of $\chi_{\mathrm{univ}}$. The result is $\chi_M$.

*Proof.* Let $g : R[U_{ij}][X] \to S[X]$ apply $\mathrm{ev}_M$ to each coefficient and fix $X$. It is a ring homomorphism. It sends each entry of $X I - U$ to the entry of $X I - M$ at the same place: $X - U_{ii}$ goes to $X - M_{ii}$, and $-U_{ij}$ goes to $-M_{ij}$ for $i \neq j$. Since $g$ commutes with the determinant, $g(\chi_{\mathrm{univ}}) = g(\det(X I - U)) = \det(X I - M) = \chi_M$. $\square$

In Mathlib this is `Matrix.charpoly.univ_map_eval₂Hom`. The matrix is a function `M : n × n → S`, and the right side is the characteristic polynomial of `Matrix.of (Function.curry M)`. The form for one coefficient is `Matrix.charpoly.univ_coeff_eval₂Hom`. The change of the ring of coefficients is `Matrix.charpoly.univ_map_map`.

**Corollary (Homogeneous coefficients).** Let $k + l = |n|$. The coefficient of $X^k$ in $\chi_{\mathrm{univ}}$ is a homogeneous polynomial of degree $l$ in the variables $U_{ij}$.

*Proof.* By the theorem on principal minors in Section 2 of this chapter, applied to $U$, the coefficient of $X^{k} = X^{|n| - l}$ is $(-1)^l \sum_{|T| = l} \det U[T, T]$. The determinant of $U[T, T]$ is a sum of signed products of $l$ distinct variables, by the formula of Leibniz. So each term is a homogeneous polynomial of degree $l$, and so is the sum. $\square$

This is `Matrix.charpoly.univ_coeff_isHomogeneous`. The Mathlib proof treats $X$ as one more variable, in which $\det(X I - U)$ is homogeneous of degree $|n|$.

#### Linear families

The next two results are the first properties of the characteristic polynomial $\chi_{\varphi}$ of a linear family. Section 3 of this chapter states them in the form of Mathlib. Here they follow from the two results on $\chi_{\mathrm{univ}}$. Let $\dim M = |n|$, and let $R$ be nontrivial.

**Proposition (Evaluation).** Let $x = \sum_k c_k b_k \in L$. Substitute $c_k$ for $Y_k$ in each coefficient of $\chi_{\varphi}$. The result is $\chi_{\varphi(x)}$.

*Proof.* Since $\varphi$ is linear, $\varphi(x) = \sum_k c_k \varphi(b_k)$, and its matrix is $\sum_k c_k A_k$. The entry $(i, j)$ of this matrix is $P_{ij}(c)$. The substitution of $P_{ij}$ for $U_{ij}$, followed by the substitution of $c_k$ for $Y_k$, is the ring homomorphism $R[U_{ij}] \to R$ that sends $U_{ij}$ to $P_{ij}(c)$. By the theorem of specialization, it sends $\chi_{\mathrm{univ}}$ to the characteristic polynomial of the matrix of $\varphi(x)$. This is $\chi_{\varphi(x)}$, since the characteristic polynomial of an endomorphism is the one of its matrix in each basis. $\square$

**Proposition (Homogeneity).** Let $k + l = |n|$. The coefficient of $X^k$ in $\chi_{\varphi}$ is a homogeneous polynomial of degree $l$ in $Y_1, \dots, Y_d$.

*Proof.* This coefficient is the image of the coefficient $q$ of $X^k$ in $\chi_{\mathrm{univ}}$ under the substitution of $P_{ij}$ for $U_{ij}$. By the corollary, $q$ is a sum of monomials of degree $l$ in the $U_{ij}$. Each $P_{ij}$ is homogeneous of degree $1$ or zero. So the image of a monomial of degree $l$ is a product of $l$ homogeneous polynomials of degree $1$, or zero. This is homogeneous of degree $l$, and so is the sum. $\square$

So the nil rank $r$ is at most $|n|$, since the coefficient of $X^{|n|}$ in the monic polynomial $\chi_{\varphi}$ is $1 \neq 0$. The coefficients of $X^k$ for $k < r$ are the zero polynomial. By the evaluation, the coefficients of $X^k$ in $\chi_{\varphi(x)}$ are $0$ for $k < r$ and for each $x$. So $X^r$ divides $\chi_{\varphi(x)}$ for each $x \in L$, and $x$ is nil regular when $X^{r + 1}$ does not divide it. In Mathlib these bounds are `LinearMap.nilRank_le_finrank` and `LinearMap.nilRank_le_natTrailingDegree_charpoly`.

A change of the basis $b$ is an invertible linear substitution of the variables, an isomorphism of rings of polynomials. So the nil rank does not depend on $b$ (`LinearMap.polyCharpoly_coeff_eq_zero_iff_of_basis`).

#### Hessenberg matrices

**Proposition (Triangular matrices).** Each upper triangular matrix is upper Hessenberg.

*Proof.* Let $H$ be upper triangular, and let $j^{+} < i$. Since $j \le j^{+}$, also $j < i$. So $H_{ij} = 0$. $\square$

This is `Matrix.IsUpperTriangular.isUpperHessenberg`.

The main theorem on certificates needs a lemma. In it, $P$ need not be invertible.

**Lemma (Intertwined matrices).** Let $R$ be a domain, and let $A$, $B$ and $P$ be $n \times n$ matrices over $R$ with $\det P \neq 0$ and $A P = P B$. Then $\chi_A = \chi_B$.

*Proof.* In the matrices over $R[X]$, the scalar matrix $X I$ commutes with $P$. So $(X I - A) P = X P - P B = P (X I - B)$. The determinant is multiplicative, by Section 2 of Chapter 4. So $\chi_A \det P = \det P \, \chi_B$ in $R[X]$. The ring $R[X]$ is a domain, and $\det P$ is a nonzero constant of it. Cancel $\det P$. $\square$

This is `Matrix.charpoly_eq_of_mul_eq_mul`.

**Theorem (Hessenberg certificate).** Let $R$ be a domain, $A$ an $n \times n$ matrix over $R$, and $(\sigma, L, H)$ a Hessenberg certificate for $A$. Then $\chi_H = \chi_A$.

*Proof.* The matrix $L$ is lower triangular. By Section 1 of Chapter 4, $\det L$ is the product of the diagonal entries of $L$. These entries are not $0$, and $R$ is a domain, so $\det L \neq 0$. The lemma, applied to $A^{\sigma} L = L H$, gives $\chi_{A^{\sigma}} = \chi_H$. It remains to show $\chi_{A^{\sigma}} = \chi_A$. Let $Q$ be the permutation matrix of $\sigma$, with $Q_{\sigma(i) i} = 1$ and all other entries $0$. Then $A^{\sigma} = Q A Q^{-1}$, so $X I - A^{\sigma} = Q (X I - A) Q^{-1}$. The determinant is multiplicative, so $\det(X I - A^{\sigma}) = \det(X I - A)$. $\square$

::: mathlib
`Matrix.Hessenberg.Similarity.charpoly_eq` · `Mathlib.LinearAlgebra.Matrix.Hessenberg.Similarity`

For `cert : Matrix.Hessenberg.Similarity A` over a commutative ring with `[IsDomain R]`, the statement is `cert.H.charpoly = A.charpoly`. The index type needs a linear order and a successor order. The permuted matrix is `Matrix.reindex σ σ A`, and the last step of the proof is `Matrix.charpoly_reindex`.

<?decl Matrix.Hessenberg.Similarity.charpoly_eq?>
:::

So $\chi_A$ is the characteristic polynomial of $H$, which has a short recursion (Exercise 6). The counterexample below shows that the hypothesis that $R$ is a domain is necessary.

### Examples

**Example (Size 1 and size 2).** For $|n| = 1$, $\chi_{\mathrm{univ}} = X - U_{11}$. For $|n| = 2$,
$$\chi_{\mathrm{univ}} = X^2 - (U_{11} + U_{22}) X + (U_{11} U_{22} - U_{12} U_{21}).$$
The coefficients of $X^2$, $X^1$ and $X^0$ are homogeneous of the degrees $0$, $1$ and $2$, as the corollary says.

**Example (A specialization).** Let $M = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ over $\mathbb{Z}$. Substitute $1, 2, 3, 4$ for $U_{11}, U_{12}, U_{21}, U_{22}$ in the polynomial of the last example. The result is $X^2 - 5 X + (4 - 6) = X^2 - 5 X - 2$, and this is $\chi_M$. Over $\mathbb{Z}/2\mathbb{Z}$, the same substitution followed by the reduction modulo $2$ gives $X^2 + X$, the characteristic polynomial of the image of $M$.

**Example (A family with nil rank 0).** Let $L = M = \mathbb{Q}^2$ and $\varphi(c_1, c_2) = \begin{pmatrix} c_1 & c_2 \\ 0 & -c_1 \end{pmatrix}$. Then $P = \begin{pmatrix} Y_1 & Y_2 \\ 0 & -Y_1 \end{pmatrix}$ and $\chi_{\varphi} = (X - Y_1)(X + Y_1) = X^2 - Y_1^2$. The coefficient of $X^0$ is $-Y_1^2 \neq 0$, so the nil rank is $0$. An element $x$ is nil regular when $-c_1^2 \neq 0$, that is, when $c_1 \neq 0$.

**Example (A nilpotent family).** Let $L = \mathbb{Q}$, $M = \mathbb{Q}^2$ and $\varphi(c) = \begin{pmatrix} 0 & c \\ 0 & 0 \end{pmatrix}$. Then $\chi_{\varphi} = X^2$. The coefficients of $X^0$ and $X^1$ are zero, so the nil rank is $2 = \dim M$. Each $x \in L$ is nil regular, since the coefficient of $X^2$ in $\chi_{\varphi(x)} = X^2$ is $1$.

**Example (Shapes of Hessenberg matrices).** For $n = 4$, an upper Hessenberg matrix has the form
$$\begin{pmatrix} * & * & * & * \\ * & * & * & * \\ 0 & * & * & * \\ 0 & 0 & * & * \end{pmatrix}.$$
The companion matrix of $X^3 + a_2 X^2 + a_1 X + a_0$, with $1$ at the places $(2, 1)$ and $(3, 2)$ and the column $(-a_0, -a_1, -a_2)$ at the right, is upper Hessenberg. Each $2 \times 2$ matrix is upper Hessenberg, since no pair satisfies $j + 1 < i$.

**Example (A certificate).** Let
$$A = \begin{pmatrix} 1 & 0 & 1 \\ 1 & 1 & 0 \\ 2 & 0 & 1 \end{pmatrix}, \quad L = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 2 & 1 \end{pmatrix}, \quad H = \begin{pmatrix} 1 & 2 & 1 \\ 1 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$$
over $\mathbb{Z}$, with $\sigma = \mathrm{id}$. Both $A L$ and $L H$ are equal to $\begin{pmatrix} 1 & 2 & 1 \\ 1 & 1 & 0 \\ 2 & 2 & 1 \end{pmatrix}$, and $H$ is upper Hessenberg. The expansion along the last row gives $\chi_H = (X - 1)((X - 1)^2 - 2) = X^3 - 3 X^2 + X + 1$. The principal minors of $A$ give the same polynomial, by Section 2: $\operatorname{tr} A = 3$, the principal minors of size $2$ are $1$, $-1$ and $1$ with the sum $1$, and $\det A = 1 - 2 = -1$. So $\chi_A = X^3 - 3 X^2 + X + 1 = \chi_H$.

**Counterexample (A ring that is not a domain).** Over $\mathbb{Z}/4\mathbb{Z}$, take $n = 1$, $A = (0)$, $L = (2)$ and $H = (2)$. Then $A L = 0$ and $L H = (4) = 0$, and $L$ has a nonzero diagonal. So $(\mathrm{id}, L, H)$ is a certificate. But $\chi_H = X - 2$ and $\chi_A = X$. The proof fails at the cancellation of $\det L = 2$, a zero divisor.

### The library around it

- `Matrix.charpoly.univ_map_eval₂Hom`: the image of `Matrix.charpoly.univ R n` under the evaluation at the entries of a matrix is its characteristic polynomial.
- `Matrix.charpoly.univ_coeff_isHomogeneous`: for `i + j = Fintype.card n`, the coefficient `i` of the universal polynomial is homogeneous of degree `j`.
- `Matrix.toMvPolynomial`: the row `i` of `M` as the polynomial $\sum_j M_{ij} X_j$; `Matrix.toMvPolynomial_eval_eq_apply` evaluates it.
- `LinearMap.IsNilRegular`: `φ.IsNilRegular x` says that the coefficient of $X^r$ in the characteristic polynomial of `φ x` is not zero, for the nil rank $r$; `LinearMap.exists_isNilRegular` gives such an `x` over an infinite domain.
- `Matrix.Hessenberg.Similarity`: the structure of certificates, with the fields `L`, `σ`, `H`, `mul_eq_mul`, `isLowerTriangular`, `diag_ne_zero` and `isUpperHessenberg`.

### Exercises

1. (A) Write $\chi_{\mathrm{univ}}$ for $|n| = 3$ with the principal minors of $U$, and check the degrees of its coefficients.
2. (A) Use the specialization to show that $\chi_{M^{T}} = \chi_M$ for each square matrix $M$ over a commutative ring, from the case of $U$ over $\mathbb{Z}$.
3. (B) Compute $\chi_{\varphi}$ and the nil rank for $L = M = \mathbb{Q}^2$ and $\varphi(c_1, c_2) = \begin{pmatrix} c_1 & c_2 \\ c_2 & c_1 \end{pmatrix}$. Find the elements that are not nil regular.
4. (B) Show that a matrix that is upper Hessenberg and lower Hessenberg (its transpose is upper Hessenberg) is tridiagonal.
5. (B) Find a Hessenberg certificate with $\sigma = \mathrm{id}$ and $L$ of the form $I + c E_{32}$ for $A = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 1 \\ 3 & 1 & 0 \end{pmatrix}$ over $\mathbb{Q}$, and check $\chi_H = \chi_A$.
6. (C) Prove the recursion for the characteristic polynomials $p_k$ of the leading $k \times k$ submatrices of an upper Hessenberg matrix $H$: $p_k = (X - H_{kk}) p_{k-1} - \sum_{i < k} H_{ik} \bigl(\prod_{i < j \le k} H_{j, j-1}\bigr) p_{i-1}$, with $p_0 = 1$.

### Notes and history

Matrices with zeros below the first subdiagonal carry the name of Karl Hessenberg. The reduction to this form is the first step of the QR algorithm for eigenvalues. Numerical methods use orthogonal matrices for it, and the certificate of Mathlib uses Gaussian elimination with pivots. The polynomial of a linear family comes from the theory of Lie algebras. The Mathlib file follows the paper of Barnes on Cartan subalgebras, where it gives the regular elements.

### Reference

<?reference?>
