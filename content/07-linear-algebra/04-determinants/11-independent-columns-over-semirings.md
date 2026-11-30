---
title: Independent columns and the strong rank condition over semirings
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Nonsingular
explains:
  E3: [Matrix.Nonsingular.of_linearIndependent_col, CommSemiring.strongRankCondition_of_nontrivial]
  E2: [Matrix.Nonsingular.linearIndependent_col]
  E1: auto
lower:
  Matrix.Nonsingular.linearIndependent_col: "the short converse of Matrix.Nonsingular.of_linearIndependent_col, a consequence of the split adjugate identity"
families: []
requires: [V07.C02, V07.C03, V05.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Independent columns and the strong rank condition over semirings

### Overview

Over a commutative ring, the columns of a square matrix $A$ are linearly independent if and only if $\det A$ is not a zero divisor. Over a field, this is the familiar test $\det A \neq 0$. Over a commutative semiring such as $\mathbb{N}$, the determinant does not exist, because there is no subtraction. Section 4 of this chapter describes how Mathlib replaces it: the determinant splits into the positive half $\operatorname{detp}_1 A$ and the negative half $\operatorname{detp}_{-1} A$, and a matrix is *nonsingular* when these two halves satisfy a cancellation property. Section 4 states the results about this notion without proofs. This section proves them.

The main theorem says that a square matrix with linearly independent columns is nonsingular, over each commutative semiring. The proof is an induction on the size of the square submatrices, and the only tool is a Laplace expansion of the two halves. The converse holds when the addition of the semiring is cancellative, and its proof is a short computation with the split adjugate. The last result is an application to the theory of rank: a nontrivial commutative semiring satisfies the strong rank condition of Chapter 2, Section 5.

The main theorem gives the strong rank condition, because a matrix with a zero row is never nonsingular. The converse completes the characterization `Matrix.linearIndependent_col_iff` of Section 4.

### Definitions

Let $R$ be a commutative semiring and $N$ a finite set of indices. A square matrix over $R$ is a map $A : N \times N \to R$. For a unit $s = \pm 1$ of $\mathbb{Z}$, the half determinant of sign $s$ is
$$\operatorname{detp}_s A = \sum_{\operatorname{sign} \sigma = s} \prod_{k \in N} A_{k, \sigma(k)},$$
the sum over the permutations $\sigma$ of $N$ of sign $s$. Over a commutative ring, $\det A = \operatorname{detp}_1 A - \operatorname{detp}_{-1} A$. For the empty matrix, with $N = \emptyset$, the only permutation is the identity, with sign $1$ and the empty product $1$. So $\operatorname{detp}_1 = 1$ and $\operatorname{detp}_{-1} = 0$ for the empty matrix.

**Definition (Balanced pair, nonsingular matrix).** Let $a, b \in R$. The matrix $A$ is *balanced* for the pair $(a, b)$ when
$$a \operatorname{detp}_1 A + b \operatorname{detp}_{-1} A = b \operatorname{detp}_1 A + a \operatorname{detp}_{-1} A.$$
The matrix $A$ is *nonsingular* when each pair $(a, b)$ for which $A$ is balanced has $a = b$.

The motivation comes from rings. Over a commutative ring, the balance equation is $(a - b) \det A = 0$. So $A$ is nonsingular if and only if $\det A$ is not a zero divisor. The definition is symmetric in the two halves: if $A$ is balanced for $(a, b)$ and the two halves change places, the equation stays true. If $\operatorname{detp}_1 A = \operatorname{detp}_{-1} A$, then $A$ is balanced for every pair.

In Mathlib the balance is `Matrix.IsDetpBalanced A a b`, and the half determinant is `Matrix.detp s A`. Section 4 of this chapter states `Matrix.Nonsingular`.

**Definition (Linear independence over a semiring).** A family of vectors $v_1, \dots, v_n$ in a module over $R$ is *linearly independent* when the map $(c_1, \dots, c_n) \mapsto \sum_k c_k v_k$ is injective.

Over a ring, this is the same as the usual condition that $\sum_k c_k v_k = 0$ forces each $c_k = 0$, because a difference of two coefficient vectors is again a coefficient vector. Over a semiring there is no difference, so the condition with $0$ is weaker. Mathlib uses the injectivity in all cases, in the definition `LinearIndependent`. For a matrix $A$, the family of its columns is `A.col`, and `Matrix.mulVec_injective_iff` says that the columns are independent if and only if the map $x \mapsto A x$ is injective.

**Definition (Strong rank condition).** A semiring $R$ satisfies the *strong rank condition* when each injective linear map $R^n \to R^m$ has $n \le m$.

Chapter 2, Section 5 uses this class, `StrongRankCondition`, in its results on the rank of free modules. It implies the rank condition and the invariant basis number property, by the instances `rankCondition_of_strongRankCondition` and `invariantBasisNumber_of_rankCondition`.

### Theorems and proofs

The proof of the main theorem needs two facts about the half determinants. The first is the Laplace expansion along one row. Over a ring, the expansion has signs $(-1)^{i+j}$. Over a semiring, the signs become an exchange of the two halves.

**Lemma (Laplace expansion of the halves).** Let $B$ be a square matrix over $R$ with the index set $\{*\} \cup M$, where $* \notin M$. Let $B'$ be the submatrix with the rows and the columns in $M$. For $k \in M$, let $B^{(k)}$ be the $M \times M$ matrix with the rows of $M$ in which the column $k$ is replaced by the column $*$: $B^{(k)}_{l, k} = B_{l, *}$ and $B^{(k)}_{l, l'} = B_{l, l'}$ for $l' \neq k$. Then, for $s = \pm 1$,
$$\operatorname{detp}_s B = B_{**} \operatorname{detp}_s B' + \sum_{k \in M} B_{* k} \operatorname{detp}_{-s} B^{(k)}.$$

*Proof.* Sort the permutations $\sigma$ of $\{*\} \cup M$ by the value $\sigma(*)$. If $\sigma(*) = *$, then $\sigma$ restricts to a permutation $\tau$ of $M$ with the same sign, and the product for $\sigma$ is $B_{**}$ times the product for $\tau$ in $B'$. Each permutation of $M$ comes from exactly one such $\sigma$, so these terms give $B_{**} \operatorname{detp}_s B'$.

Now let $\sigma(*) = k \in M$, and let $j \in M$ be the index with $\sigma(j) = *$. Define $\tau$ on $M$ by $\tau(j) = k$ and $\tau(l) = \sigma(l)$ for $l \neq j$. Then $\tau$ is a permutation of $M$. Let $t$ be the transposition of $*$ and $k$, and let $\tau'$ extend $\tau$ by $\tau'(*) = *$. Then $\sigma = t \circ \tau'$. So $\operatorname{sign} \sigma = -\operatorname{sign} \tau$. The product for $\sigma$ is $B_{* k} B_{j *} \prod_{l \neq j} B_{l, \sigma(l)}$. Since $B^{(k)}_{j, k} = B_{j, *}$, and since $\tau(l) = \sigma(l) \neq k$ for $l \neq j$, this is $B_{* k} \prod_{l \in M} B^{(k)}_{l, \tau(l)}$. The map $\sigma \mapsto \tau$ is a bijection from the permutations with $\sigma(*) = k$ onto the permutations of $M$, with the inverse $\tau \mapsto t \circ \tau'$. So the terms with $\sigma(*) = k$ and $\operatorname{sign} \sigma = s$ add up to $B_{* k} \operatorname{detp}_{-s} B^{(k)}$. $\square$

The second fact says that the balance of $A$ passes to square submatrices of the same or a larger size. For maps $f, g : M \to N$, the submatrix $A[f, g]$ is the $M \times M$ matrix with the entries $A_{f(l), g(l')}$. The maps need not be injective, so rows and columns can repeat.

**Lemma (Large submatrices).** Let $A$ be an $N \times N$ matrix that is balanced for $(a, b)$. Let $M$ be a finite set with $|M| \ge |N|$ and $f, g : M \to N$. Then $A[f, g]$ is balanced for $(a, b)$.

*Proof.* Let $C = A[f, g]$. First assume that $f$ is not injective, with $f(p) = f(q)$ for some $p \neq q$. Then the rows $p$ and $q$ of $C$ are equal. Let $t$ be the transposition of $p$ and $q$. The map $\sigma \mapsto \sigma \circ t$ changes the sign, and the substitution $l = t(l')$ gives $\prod_l C_{l, \sigma(t(l))} = \prod_{l'} C_{t(l'), \sigma(l')} = \prod_{l'} C_{l', \sigma(l')}$, since the rows $p$ and $q$ are equal. So $\operatorname{detp}_1 C = \operatorname{detp}_{-1} C$, and $C$ is balanced for every pair. The same argument applies to two equal columns when $g$ is not injective.

Now assume that $f$ and $g$ are injective. Since $|M| \ge |N|$, they are bijections. For a permutation $\sigma$ of $M$, the map $\varphi = g \circ \sigma \circ f^{-1}$ is a permutation of $N$, and the substitution $x = f(l)$ gives $\prod_{l} A_{f(l), g(\sigma(l))} = \prod_{x \in N} A_{x, \varphi(x)}$. Write $\varphi = (g \circ f^{-1}) \circ (f \circ \sigma \circ f^{-1})$. A conjugate of $\sigma$ by a bijection has the sign of $\sigma$, by Volume 5, Chapter 7, so $\operatorname{sign} \varphi = \varepsilon \operatorname{sign} \sigma$ with $\varepsilon = \operatorname{sign}(g \circ f^{-1})$. The map $\sigma \mapsto \varphi$ is a bijection, so $\operatorname{detp}_s C = \operatorname{detp}_{\varepsilon s} A$. If $\varepsilon = 1$, the halves of $C$ are the halves of $A$. If $\varepsilon = -1$, they change places. In both cases $C$ is balanced for $(a, b)$, by the symmetry of the definition. $\square$

**Theorem (Independent columns give a nonsingular matrix).** Let $R$ be a commutative semiring and $A$ an $N \times N$ matrix over $R$ with linearly independent columns. Then $A$ is nonsingular.

*Proof.* Let $n = |N|$, and let $A$ be balanced for $(a, b)$. The goal is $a = b$. For $0 \le r \le n$, let $P(r)$ be the statement: for all maps $f, g : \{1, \dots, r\} \to N$, the $r \times r$ matrix $A[f, g]$ is balanced for $(a, b)$. The proof shows $P(r)$ by a downward induction from $r = n$ to $r = 0$.

Start: $P(n)$ holds by the lemma on large submatrices.

Step: let $r < n$ and assume $P(r + 1)$. Let $f, g : \{1, \dots, r\} \to N$ and $D = A[f, g]$. Since $r < n$, the map $g$ is not surjective, so there is a column $j_0 \in N$ outside the image of $g$. For $j \le r$, let $D_j = A[f, g_j]$, where $g_j$ is $g$ with the value $g(j)$ replaced by $j_0$. For a pair $(c, d)$ in $R$, define the coefficient vector $v(c, d) \in R^N$ by
$$v(c, d) = \sum_{j = 1}^{r} \bigl(c \operatorname{detp}_{-1} D_j + d \operatorname{detp}_1 D_j\bigr) e_{g(j)} + \bigl(c \operatorname{detp}_1 D + d \operatorname{detp}_{-1} D\bigr) e_{j_0},$$
where $e_x$ is the standard basis vector of the index $x$.

Fix a row $i \in N$. Let $A_i$ be the $(r + 1) \times (r + 1)$ submatrix of $A$ with the rows $i, f(1), \dots, f(r)$ and the columns $j_0, g(1), \dots, g(r)$. Apply the Laplace expansion to $A_i$, with $*$ for the first row and the first column. The submatrix $B'$ is $D$, and the matrix $B^{(j)}$ is $D_j$. So
$$\operatorname{detp}_s A_i = A_{i j_0} \operatorname{detp}_s D + \sum_{j = 1}^{r} A_{i, g(j)} \operatorname{detp}_{-s} D_j.$$
The entry $i$ of the vector $A \, v(c, d)$ is $\sum_x A_{i x} v(c, d)_x$. With the formula above, it is $c \operatorname{detp}_1 A_i + d \operatorname{detp}_{-1} A_i$. By $P(r + 1)$, the matrix $A_i$ is balanced for $(a, b)$, so
$$a \operatorname{detp}_1 A_i + b \operatorname{detp}_{-1} A_i = b \operatorname{detp}_1 A_i + a \operatorname{detp}_{-1} A_i.$$
This says that the entries $i$ of $A \, v(a, b)$ and $A \, v(b, a)$ are equal. This holds for each row $i$, so $A \, v(a, b) = A \, v(b, a)$. The columns of $A$ are independent, so $v(a, b) = v(b, a)$. Compare the coordinates $j_0$. Since $j_0$ is not a value of $g$, only the last term contributes there, and the result is $a \operatorname{detp}_1 D + b \operatorname{detp}_{-1} D = b \operatorname{detp}_1 D + a \operatorname{detp}_{-1} D$. So $D$ is balanced for $(a, b)$, and $P(r)$ holds.

End: $P(0)$ says that the empty matrix is balanced for $(a, b)$. Its halves are $1$ and $0$, so the balance equation is $a = b$. $\square$

The proof is a descent: the independence of the columns is used once in each step, and it moves the balance from the minors of size $r + 1$ to the minors of size $r$.

::: mathlib
`Matrix.Nonsingular.of_linearIndependent_col` · `Mathlib.LinearAlgebra.Matrix.Nonsingular`

The statement `LinearIndependent R A.col → A.Nonsingular` for a square matrix over a commutative semiring, with no further hypothesis. The Laplace expansion is `Matrix.detp_option_expand_row_none`, with the index type `Option n`, and the lemma on large submatrices is `Matrix.IsDetpBalanced.submatrix_of_card_le`. The version for rows is `Matrix.Nonsingular.of_linearIndependent_row`.

<?decl Matrix.Nonsingular.of_linearIndependent_col?>
:::

The converse needs a hypothesis on the addition. A semiring has *cancellative addition* when $x + z = y + z$ implies $x = y$. The semiring $\mathbb{N}$, the semiring of the nonnegative reals and each ring have it. The Boolean semiring $\{0, 1\}$ with $1 + 1 = 1$ does not have it.

**Proposition (Nonsingular matrices have independent columns).** Let $R$ be a commutative semiring with cancellative addition and $A$ a nonsingular square matrix over $R$. Then the columns of $A$ are linearly independent.

*Proof.* Write $d_\pm = \operatorname{detp}_{\pm 1} A$ and $\operatorname{adjp}_{\pm 1} A$ for the halves of the adjugate. The entry $(k, k)$ of $\operatorname{adjp}_s A \cdot A$ is $\operatorname{detp}_s A$, and for $k \neq i$ the entries $(k, i)$ of $\operatorname{adjp}_1 A \cdot A$ and $\operatorname{adjp}_{-1} A \cdot A$ are equal, by the computation that gives the identity `Matrix.mul_adjp_add_detp` of Section 4. So $\operatorname{adjp}_1 A \cdot A + d_- I = \operatorname{adjp}_{-1} A \cdot A + d_+ I$. Let $A x = A y$, and put $u = \operatorname{adjp}_1 A \cdot A x$ and $w = \operatorname{adjp}_{-1} A \cdot A x$, which also equal the same products with $y$. The identity applied to $x$ and to $y$ gives $u_k + d_- x_k = w_k + d_+ x_k$ and $w_k + d_+ y_k = u_k + d_- y_k$. Add the two equations and cancel $u_k + w_k$: the result is $x_k d_+ + y_k d_- = y_k d_+ + x_k d_-$, so $A$ is balanced for $(x_k, y_k)$, and $x_k = y_k$ because $A$ is nonsingular. $\square$

::: mathlib
`Matrix.Nonsingular.linearIndependent_col` · `Mathlib.LinearAlgebra.Matrix.Nonsingular`

The statement `A.Nonsingular → LinearIndependent R A.col` with the class `IsCancelAdd R`. The two directions together are `Matrix.linearIndependent_col_iff` of Section 4. The entries of the split adjugate products are `Matrix.adjp_mul_apply_eq` and `Matrix.adjp_mul_apply_ne`.

<?decl Matrix.Nonsingular.linearIndependent_col?>
:::

The main theorem has a consequence for the theory of rank. A zero row makes both halves zero, so a matrix with a zero row is balanced for every pair, and it is not nonsingular over a nontrivial semiring.

**Theorem (Strong rank condition).** Each nontrivial commutative semiring $R$ satisfies the strong rank condition: if a linear map $\varphi : R^n \to R^m$ is injective, then $n \le m$.

*Proof.* Assume that $\varphi$ is injective and $m < n$. Let $\gamma : R^m \to R^n$ be the map that adds $n - m$ zero coordinates: $\gamma(y) = (y_1, \dots, y_m, 0, \dots, 0)$. It is linear and injective. So $\gamma \circ \varphi : R^n \to R^n$ is linear and injective. Let $A$ be its $n \times n$ matrix, so that $(\gamma \circ \varphi)(x) = A x$. The map $x \mapsto A x$ is injective, so the columns of $A$ are linearly independent, and $A$ is nonsingular by the main theorem.

The row $n$ of $A$ is zero, since the coordinate $n > m$ of each value of $\gamma$ is zero. Each product $\prod_k A_{k, \sigma(k)}$ has the factor $A_{n, \sigma(n)} = 0$, so $\operatorname{detp}_1 A = \operatorname{detp}_{-1} A = 0$. Then $A$ is balanced for every pair $(a, b)$, since both sides of the balance equation are $0$. As $A$ is nonsingular, $a = b$ for all $a, b \in R$. So $R$ has only one element, which contradicts that $R$ is nontrivial. $\square$

::: mathlib
`CommSemiring.strongRankCondition_of_nontrivial` · `Mathlib.LinearAlgebra.Matrix.Nonsingular`

An instance `StrongRankCondition R` for each commutative semiring with `Nontrivial R`. The class asks for `n ≤ m` from an injective linear map `(Fin n → R) →ₗ[R] (Fin m → R)`, the field `StrongRankCondition.le_of_fin_injective`. The zero row is the step `Matrix.detp_eq_of_row_eq_zero`. The instance `commRing_strongRankCondition` covers the commutative rings.

<?decl CommSemiring.strongRankCondition_of_nontrivial?>
:::

### Examples

**Example (A triangular matrix over $\mathbb{N}$).** Let $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{N}$. The identity permutation gives $\operatorname{detp}_1 A = 1 \cdot 1 = 1$, and the transposition gives $\operatorname{detp}_{-1} A = 1 \cdot 0 = 0$. The balance equation is $a = b$, so $A$ is nonsingular. The columns are independent: $x (1, 0) + y (1, 1) = (x + y, y)$ determines $y$, and then $x$ by cancellation in $\mathbb{N}$.

**Example (Nonsingular but not invertible).** Let $A = 2 I$ over $\mathbb{N}$, of size $2$. Then $\operatorname{detp}_1 A = 4$ and $\operatorname{detp}_{-1} A = 0$, and the balance equation $4 a = 4 b$ gives $a = b$ in $\mathbb{N}$. So $A$ is nonsingular, and its columns $(2, 0)$ and $(0, 2)$ are independent. But $A$ has no inverse over $\mathbb{N}$, since the entry $(1, 1)$ of $A B$ is the even number $2 B_{11}$. So over a semiring, as over $\mathbb{Z}$, a nonsingular matrix need not be invertible.

**Counterexample (Addition that does not cancel).** Let $\mathbb{B} = \{0, 1\}$ be the Boolean semiring, with $1 + 1 = 1$ and the usual product. Let $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{B}$. As in the first example, the halves are $1$ and $0$, so $A$ is nonsingular. But $x (1, 0) + y (1, 1) = (x + y, y)$ takes the value $(1, 1)$ both for $(x, y) = (1, 1)$ and for $(x, y) = (0, 1)$. So the columns are not independent. The converse proposition fails without cancellative addition, while the main theorem holds.

**Example (The proof of the rank condition at work).** Let $\varphi : \mathbb{N}^2 \to \mathbb{N}$ be $\varphi(x_1, x_2) = x_1 + x_2$. The proof pads the value with one zero and gets the matrix $A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. Its row $2$ is zero, so both halves are $0$, and $A$ is balanced for every pair. So $A$ is not nonsingular, and by the main theorem its columns are dependent. Indeed $A (1, 0) = A (0, 1) = (1, 0)$, so $\varphi$ is not injective, as the strong rank condition predicts for a map from $\mathbb{N}^2$ to $\mathbb{N}^1$.

### The library around it

The module `Mathlib.LinearAlgebra.Matrix.Nonsingular` contains the three results of this section and their consequences. The definitions of the halves, of the balance and of `Matrix.Nonsingular` are in `Mathlib.LinearAlgebra.Matrix.SemiringInverse`, which Section 4 of this chapter describes.

- The versions for rows are `Matrix.Nonsingular.of_linearIndependent_row`, `Matrix.Nonsingular.linearIndependent_row` and `Matrix.linearIndependent_row_iff`.
- `Matrix.linearIndependent_col_iff_row`: with cancellative addition, the columns of a square matrix are independent if and only if its rows are.
- `Matrix.isLeftRegular_iff_nonsingular` and `Matrix.isRightRegular_iff_nonsingular`: a square matrix is nonsingular if and only if multiplication by it on one side is injective. So `Matrix.isLeftRegular_iff_isRightRegular` holds.
- `Matrix.Nonsingular.mul`, `Matrix.nonsingular_mul_iff` and `Matrix.Nonsingular.pow`: products and powers of nonsingular matrices.
- `Matrix.nonsingular_iff_det_mem_nonZeroDivisors` and `Matrix.nonsingular_iff_det_ne_zero`: the link with the determinant over a commutative ring and over a domain.

Over a commutative ring, the strong rank condition also follows from the instance `commRing_strongRankCondition`.

### Exercises

1. (A) Let $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ over $\mathbb{N}$. Compute $\operatorname{detp}_1 A$ and $\operatorname{detp}_{-1} A$, and show that $A$ is nonsingular. Compare with $\det A$ over $\mathbb{Z}$.
2. (A) Show that a square matrix with a zero column over a nontrivial commutative semiring is not nonsingular. Find two different coefficient vectors with the same image directly.
3. (B) Let $A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ over $\mathbb{Z}/4\mathbb{Z}$. Find a pair $a \neq b$ for which $A$ is balanced, and two coefficient vectors $x \neq y$ with $A x = A y$.
4. (B) Let $B$ be the matrix $A$ with two columns exchanged. Show that $\operatorname{detp}_1 B = \operatorname{detp}_{-1} A$ and $\operatorname{detp}_{-1} B = \operatorname{detp}_1 A$, and that $B$ is nonsingular if and only if $A$ is.
5. (B) Over the Boolean semiring, show that $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ is nonsingular and that its columns are not independent.
6. (B) Write out the Laplace expansion of the halves for a $3 \times 3$ matrix along its first row, with the six permutations of $\{1, 2, 3\}$.
7. (C) Let $R$ be a nontrivial commutative semiring with $R^n \cong R^m$ as modules. Use the strong rank condition to show $n = m$. Then show that the trivial semiring does not satisfy the strong rank condition.

### Notes and history

The results of this section come from the paper of Yi-Jia Tan on free sets and free subsemimodules in a semimodule. A free set is the name of Tan for a linearly independent family in a semimodule. Over a commutative ring, the characterization of independent columns by a determinant that is not a zero divisor is a consequence of the theorem of McCoy, and the strong rank condition is a standard notion of the theory of rings. The Mathlib source asks whether the columns and the rows of a square matrix are independent together also without cancellative addition.

### Reference

<?reference?>
