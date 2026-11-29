---
title: The Hessenberg recurrence and the echelon checks
kind: theory
modules:
  - Mathlib.Tactic.Hessenberg.Charpoly
  - Mathlib.Tactic.Hessenberg.CoeffList
  - Mathlib.Tactic.Hessenberg.Similarity
  - Mathlib.Tactic.Echelon.Core
  - Mathlib.Tactic.Echelon.Bareiss
  - Mathlib.Tactic.Echelon.Cert
  - Mathlib.Tactic.Echelon.Reflection
explains:
  E3: [Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly]
  E2: [Mathlib.Tactic.Hessenberg.hessCharpoly, Mathlib.Tactic.Hessenberg.coeffHessCharpoly, Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessCharpoly, Mathlib.Tactic.Hessenberg.SimilarityResult, Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity, Mathlib.Tactic.Hessenberg.CoeffListResult, Mathlib.Tactic.Hessenberg.charpolyCoeffList, Mathlib.Tactic.Hessenberg.inferCharpolyRing, Mathlib.Tactic.Echelon.RingOps, Mathlib.Tactic.Echelon.BareissData, Mathlib.Tactic.Echelon.EntryCertifier, Mathlib.Tactic.Echelon.Model, Mathlib.Tactic.Echelon.modelFor, Mathlib.Tactic.Echelon.BareissResult, Mathlib.Tactic.Echelon.mkBareissDecomposition, Mathlib.Tactic.Echelon.DecompositionCert, Mathlib.Tactic.Echelon.IsLowerTriangularDiagList, Mathlib.Tactic.Echelon.IsPivotedList, Mathlib.Tactic.Echelon.pivotOfList]
  E1: auto
lower:
  Mathlib.Tactic.Hessenberg.hessCharpoly: "an abbreviation for Mathlib.Tactic.Hessenberg.hessP at the full size"
  Mathlib.Tactic.Hessenberg.coeffHessCharpoly: "the computable form of Mathlib.Tactic.Hessenberg.hessCharpoly on lists of coefficients"
  Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessCharpoly: "the correctness of the computable form of Mathlib.Tactic.Hessenberg.hessCharpoly"
  Mathlib.Tactic.Hessenberg.SimilarityResult: "the output record of Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity"
  Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity: "the proof builder of a Matrix.Hessenberg.Similarity from the data of Mathlib.Tactic.Hessenberg.reduce"
  Mathlib.Tactic.Hessenberg.CoeffListResult: "the output record of Mathlib.Tactic.Hessenberg.charpolyCoeffList"
  Mathlib.Tactic.Hessenberg.charpolyCoeffList: "the driver that chains Matrix.Hessenberg.Similarity.charpoly_eq and Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly"
  Mathlib.Tactic.Hessenberg.inferCharpolyRing: "an instance search for the hypotheses of Mathlib.Tactic.Hessenberg.charpolyCoeffList"
  Mathlib.Tactic.Echelon.RingOps: "the interface of operations on which Mathlib.Tactic.Echelon.bareissDecomp runs"
  Mathlib.Tactic.Echelon.BareissData: "the output record of Mathlib.Tactic.Echelon.bareissDecomp"
  Mathlib.Tactic.Echelon.EntryCertifier: "a pair of proof procedures for entries, used by Mathlib.Tactic.Echelon.certifyDecomposition"
  Mathlib.Tactic.Echelon.Model: "the bundle of a carrier type and a Mathlib.Tactic.Echelon.ModelAux for one ring"
  Mathlib.Tactic.Echelon.modelFor: "the lookup of a Mathlib.Tactic.Echelon.Model among the extensions Mathlib.Tactic.Echelon.BareissExt"
  Mathlib.Tactic.Echelon.BareissResult: "the output record of Mathlib.Tactic.Echelon.mkBareissDecomposition"
  Mathlib.Tactic.Echelon.mkBareissDecomposition: "the driver that chains Mathlib.Tactic.Echelon.bareissDecomp and Mathlib.Tactic.Echelon.certifyDecomposition"
  Mathlib.Tactic.Echelon.DecompositionCert: "the output record of Mathlib.Tactic.Echelon.certifyDecomposition around a proof of Echelon.Decomposition"
  Mathlib.Tactic.Echelon.IsLowerTriangularDiagList: "the list form of the hypothesis of Mathlib.Tactic.Echelon.isLowerTriangular_ofLists"
  Mathlib.Tactic.Echelon.IsPivotedList: "the list form of the hypothesis of Mathlib.Tactic.Echelon.isPivotedBy_ofLists"
  Mathlib.Tactic.Echelon.pivotOfList: "the pivot function of Mathlib.Tactic.Echelon.isPivotedBy_ofLists, read from a list"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Hessenberg recurrence and the echelon checks

### Overview

Section 9 of this chapter describes two engines: the Hessenberg reduction behind `eval_charpoly`, and the fraction-free elimination behind `eval_det` and `eval_rank`. This section proves the results that make their certificates correct, and it describes the records that carry the data from one step to the next.

The main result is the recurrence for the characteristic polynomial of an upper Hessenberg matrix. It turns a determinant of polynomials into a short computation with the entries of the matrix. With it, the chain of `eval_charpoly` has four links: the matrix is similar to a Hessenberg matrix $H$, the characteristic polynomial of $H$ is given by the recurrence, the recurrence runs on lists of coefficients, and an injective map to $\mathbb{Q}$ brings the result back to the ring of the matrix.

The echelon part is smaller. The kernel checks the shape of the matrices $L$ and $U$ of a decomposition on lists of rows. Two inductive predicates state these shapes, and two lemmas turn them into the statements about matrices that the theorems of Section 8 need.

### Definitions

#### The recurrence

Let $R$ be a commutative ring. A square matrix $H = (h_{ij})$ with indices $0, \dots, n - 1$ is *upper Hessenberg* when $h_{ij} = 0$ for $i > j + 1$. For $k \le n$, let $H^{(k)}$ be the leading $k \times k$ block of $H$, and let $p_k = \det(X I_k - H^{(k)})$ be its characteristic polynomial.

**Definition (Hessenberg recurrence).** Define polynomials $q_0, \dots, q_n$ in $R[X]$ by $q_0 = 1$ and

$$q_{k+1} = (X - h_{kk})\, q_k - \sum_{t < k} \Big( h_{tk} \prod_{j = t}^{k-1} h_{j+1, j} \Big)\, q_t.$$

The definition `Mathlib.Tactic.Hessenberg.hessP` of Section 9 is this recurrence on the array of entries in row order, where $h_{ij}$ is the entry $n i + j$. The abbreviation `Mathlib.Tactic.Hessenberg.hessCharpoly n H` is $q_n$. The recurrence uses only the entries on and above the subdiagonal.

**Definition (Recurrence on coefficients).** The function `Mathlib.Tactic.Hessenberg.coeffHessCharpoly n H` runs the same recurrence on lists of coefficients, constant term first. It starts with the array $[[1]]$ and pushes the list of $q_{k+1}$, computed from the lists of $q_0, \dots, q_k$, until the array has $n + 1$ entries. Then it returns the last list.

The kernel cannot compute in the ring $R[X]$ of Mathlib, but it can compute with lists. This is the reason for the second form.

#### The records of eval_charpoly

**Definition (Similarity record).** A `Mathlib.Tactic.Hessenberg.SimilarityResult A` holds a proof term of a `Matrix.Hessenberg.Similarity A`, the array of the entries of its matrix $H$ as a literal, a proof that this literal is the array of $H$, and the raw data of the reduction.

**Definition (Similarity builder).** The function `Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity` takes a literal $A$ over a ring $S$ and a map $f : S \to \mathbb{Q}$. It evaluates the entries, runs `Mathlib.Tactic.Hessenberg.reduce` on the rational matrix, and proves the conditions of a similarity for the image of $A$ under $f$. It proves the two products $A_\sigma L$ and $L H$ on lists, and the kernel decides the shape conditions.

**Definition (Coefficient record).** A `Mathlib.Tactic.Hessenberg.CoeffListResult A` holds a list literal $c$ of elements of $S$ and a proof that the characteristic polynomial of $A$ is `Polynomial.ofCoeffList c`.

**Definition (Coefficient driver).** The function `Mathlib.Tactic.Hessenberg.charpolyCoeffList` builds this record. It calls the similarity builder with the algebra map $S \to \mathbb{Q}$, runs `Mathlib.Tactic.Hessenberg.coeffHessCharpoly` on $H$, reads the coefficients back as numerals in $S$, and assembles the proof of Proposition 4 below.

**Definition (Ring check).** The function `Mathlib.Tactic.Hessenberg.inferCharpolyRing` checks that $S$ is an algebra over $\mathbb{Q}$ whose algebra map is injective, as an instance of `FaithfulSMul`. It returns a `Mathlib.Tactic.Hessenberg.CharpolyRing` or an error message.

#### The records of the elimination

**Definition (Ring operations).** A `Mathlib.Tactic.Echelon.RingOps V` is a carrier $V$ with a zero, a one, a product, a difference, an exact division and a test for zero. The elimination `Mathlib.Tactic.Echelon.bareissDecomp` runs on any such carrier.

**Definition (Elimination data).** A `Mathlib.Tactic.Echelon.BareissData V` holds the matrices $L$ and $U$ with entries in $V$, the array of row swaps and the array of pivot columns.

**Definition (Entry certifier).** A `Mathlib.Tactic.Echelon.EntryCertifier α` is a pair of procedures. The first proves $a = b$ for two entries of $\alpha$, the second proves $a \ne 0$.

**Definition (Model).** A `Mathlib.Tactic.Echelon.Model α` is a carrier $V$ together with a `Mathlib.Tactic.Echelon.ModelAux α V`: the ring operations on $V$, a map from an entry of $\alpha$ to a value with an optional denominator, a map back to a term of $\alpha$, and an optional certifier. The function `Mathlib.Tactic.Echelon.modelFor` returns the first model that an extension registered with `bareiss_ext` offers for $\alpha$, and the rational model otherwise.

**Definition (Decomposition record).** A `Mathlib.Tactic.Echelon.DecompositionCert A` holds the literal $L$, the swap list, the pivot list, a proof of `Echelon.Decomposition A L σ pivot` for the permutation $\sigma$ of the swaps, the literal $U$ and a proof of $L A_\sigma = U$. A `Mathlib.Tactic.Echelon.BareissResult A` holds such a record, the model and the raw data.

**Definition (Elimination driver).** The function `Mathlib.Tactic.Echelon.mkBareissDecomposition` chains the steps: it finds the model, evaluates the entries, clears the denominators row by row, runs the elimination, restores the scaling in $L$, converts the entries back into terms and calls `Mathlib.Tactic.Echelon.certifyDecomposition`.

#### The list shapes

**Definition (Lower triangular rows).** The predicate `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList k c rows` has two rules. It holds for $c = 0$ and any rows. It holds for $c + 1$ and the rows $r :: \mathrm{rows}$ when the list $r$ with its first $k$ entries removed is $d :: [0, \dots, 0]$ with $d \ne 0$ and $c$ zeros, and the predicate holds for $k + 1$, $c$ and $\mathrm{rows}$.

**Definition (Pivoted rows).** For a list of pivot columns, the predicate `Mathlib.Tactic.Echelon.IsPivotedList cols rows` holds for the empty list of columns when each row is the zero row of length $n$. It holds for $k :: \mathrm{cols}$ and $r :: \mathrm{rows}$ when $r$ is $k$ zeros, then $d \ne 0$, then any suffix, and the predicate holds for the rest.

**Definition (Pivot of a row).** The function `Mathlib.Tactic.Echelon.pivotOfList` takes a list of columns and an index $i$. It returns the entry $i$ of the list if it exists, and $\top$ otherwise.

### Theorems and proofs

#### The recurrence computes the characteristic polynomial

The proof expands a determinant along its last column. The first lemma does the expansion for any upper Hessenberg matrix.

**Lemma 1 (Expansion of a Hessenberg determinant).** Let $M = (m_{ij})$ be an upper Hessenberg matrix of size $k + 1$ over a commutative ring. Then

$$\det M = m_{kk} \det M^{(k)} + \sum_{i < k} m_{ik} \det M^{(i)} \prod_{j = i}^{k-1} (-m_{j+1, j}).$$

*Proof.* The Laplace expansion along the column $k$ gives $\det M = \sum_{i \le k} (-1)^{i+k} m_{ik} \det N_i$, where $N_i$ is $M$ without the row $i$ and the column $k$. For $i = k$, the matrix $N_k$ is $M^{(k)}$ and the sign is $+1$. Now let $i < k$. The rows of $N_i$ are $0, \dots, i - 1, i + 1, \dots, k$ and its columns are $0, \dots, k - 1$. Split the rows after $i - 1$ and the columns after $i - 1$. An entry $m_{rc}$ with $r \ge i + 1$ and $c \le i - 1$ has $r \ge c + 2$, so it is $0$. So $N_i$ is block upper triangular, and $\det N_i = \det M^{(i)} \cdot \det T_i$, where $T_i$ has the rows $i + 1, \dots, k$ and the columns $i, \dots, k - 1$. The entry $(a, b)$ of $T_i$ is $m_{i+1+a, i+b}$, which is $0$ for $a > b$. So $T_i$ is upper triangular with the diagonal entries $m_{j+1, j}$ for $j = i, \dots, k - 1$, and $\det T_i = \prod_{j=i}^{k-1} m_{j+1, j}$. Finally $(-1)^{i+k} = (-1)^{k-i}$, and this sign turns the product into $\prod_{j=i}^{k-1} (-m_{j+1, j})$, since the product has $k - i$ factors. $\square$

The proof uses the Laplace expansion (`Matrix.det_succ_column`), the determinant of a block triangular matrix (`Matrix.twoBlockTriangular_det`) and the determinant of a triangular matrix (`Matrix.det_of_isUpperTriangular`). These are standard facts of linear algebra, outside the subject of this volume.

**Theorem 2 (Hessenberg recurrence).** Let $H$ be an upper Hessenberg matrix of size $n$ over a commutative ring $R$. Then the characteristic polynomial of $H$ is $q_n$.

::: mathlib
`Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly` · `Mathlib.Tactic.Hessenberg.Charpoly`

The matrix is indexed by `Fin n`, and the hypothesis is `Matrix.IsUpperHessenberg`. The right side is `Mathlib.Tactic.Hessenberg.hessCharpoly` of the array `Matrix.toArray H`, so the theorem connects the matrix with the array form that the kernel computes on.

<?decl Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly?>
:::

*Proof.* Let $C = X I - H$ be the characteristic matrix, with entries in $R[X]$. Its entries are $c_{ii} = X - h_{ii}$ and $c_{ij} = -h_{ij}$ for $i \ne j$. So $C$ is upper Hessenberg, and its leading block $C^{(k)}$ is $X I_k - H^{(k)}$, so $\det C^{(k)} = p_k$. Each leading block $H^{(k)}$ is also upper Hessenberg.

The claim is $q_k = p_k$ for each $k \le n$. The proof is by strong induction on $k$. For $k = 0$, the empty determinant is $1 = q_0$. Let $k + 1 \le n$, and assume $q_t = p_t$ for each $t \le k$. Apply Lemma 1 to $M = C^{(k+1)}$. Its entries are $m_{kk} = X - h_{kk}$, $m_{ik} = -h_{ik}$ for $i < k$, and $-m_{j+1, j} = h_{j+1, j}$. Its leading blocks have the determinants $p_i$. So

$$p_{k+1} = (X - h_{kk})\, p_k - \sum_{i < k} h_{ik}\, p_i \prod_{j=i}^{k-1} h_{j+1, j}.$$

By the induction hypothesis, the right side is the recurrence for $q_{k+1}$. So $p_{k+1} = q_{k+1}$. For $k = n$ the block $H^{(n)}$ is $H$, so the characteristic polynomial of $H$ is $p_n = q_n$. In the array of $H$ in row order, the entry $n i + j$ is $h_{ij}$, so $q_n$ is `Mathlib.Tactic.Hessenberg.hessCharpoly n H.toArray`. $\square$

The hypothesis is needed. Without it, the minors $N_i$ are not block triangular, and the recurrence ignores the entries below the subdiagonal. The counterexample below shows a wrong result.

#### The coefficient form and the chain

**Lemma 3 (Coefficient lists).** The polynomial with the coefficient list `Mathlib.Tactic.Hessenberg.coeffHessCharpoly n H` is `Mathlib.Tactic.Hessenberg.hessCharpoly n H`.

*Proof.* Let $a_k$ be the array after $k$ pushes. By induction on $k$, the array $a_k$ has $k + 1$ entries, and its entry $m$ is a coefficient list of $q_m$ for $m \le k$. For $k = 0$ the array is $[[1]]$, and $[1]$ is the list of $q_0 = 1$. A push keeps the old entries. The new entry has the index $k + 1$, and by `Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessStep` its polynomial is the right side of the recurrence, with the polynomials of the entries of $a_k$ in place of $q_t$. These are the $q_t$, so the new entry is a list of $q_{k+1}$. At $k = n$ the function reads the entry $n$. $\square$

This is `Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessCharpoly`.

**Proposition 4 (The chain of eval_charpoly).** Let $S$ be a commutative ring with an injective ring map $\varphi : S \to \mathbb{Q}$, and let $A$ be a square matrix over $S$. Let $H$ be the matrix of a Hessenberg similarity of $\varphi(A)$, and let $c$ be a list over $S$ with $\varphi(c) = $ `Mathlib.Tactic.Hessenberg.coeffHessCharpoly n H`. Then the characteristic polynomial of $A$ is the polynomial with the coefficients $c$.

*Proof.* The characteristic polynomial commutes with ring maps (`Matrix.charpoly_map`), so $\varphi$ applied to the coefficients of $p_A$ gives $p_{\varphi(A)}$. The similarity gives $p_{\varphi(A)} = p_H$ by `Matrix.Hessenberg.Similarity.charpoly_eq`, since $\mathbb{Q}$ is a domain. Theorem 2 and Lemma 3 give $p_H = $ the polynomial of `Mathlib.Tactic.Hessenberg.coeffHessCharpoly n H`, which is $\varphi$ applied to the polynomial of $c$. The map of polynomials induced by $\varphi$ is injective (`Polynomial.map_injective`), so $p_A$ is the polynomial of $c$. $\square$

The similarity step has a short proof. If $A_\sigma L = L H$, then $(X I - A_\sigma) L = L (X I - H)$, so $\det(X I - A_\sigma) \det L = \det L \det(X I - H)$. Here $\det L$ is the product of the diagonal of $L$, which is not zero in a domain, and $R[X]$ is a domain, so the factor cancels. A simultaneous permutation of rows and columns does not change the characteristic polynomial.

#### The list shapes

**Lemma 5 (Reading the lower triangular rows).** If `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList k c rows` holds and $i < c$, then row $i$ has a nonzero entry at the position $k + i$ and zeros after it.

*Proof.* By induction on the two rules. The first rule has $c = 0$, so there is nothing to prove. For the second rule and $i = 0$, the list $r$ without its first $k$ entries is $d :: [0, \dots, 0]$, so $r$ has $d \ne 0$ at position $k$ and zeros after. For $i = i' + 1$, the induction hypothesis for the rows after $r$ and the offset $k + 1$ gives the claim at the position $(k + 1) + i' = k + i$. $\square$

This is `Mathlib.Tactic.Echelon.getD_of_isLowerTriangularDiagList`. With $k = 0$ and $c = m$ it says that `Mathlib.Tactic.Matrix.ofLists m m rows` is lower triangular with a nonzero diagonal: these are `Mathlib.Tactic.Echelon.isLowerTriangular_ofLists` and `Mathlib.Tactic.Echelon.diag_ofLists_ne_zero`.

**Lemma 6 (The pivots increase).** Let $\ell$ be a strictly increasing list of columns, and let $\ell_i$ be the pivot function of $\ell$ at $i$. If $i < j$ and $\ell_j \ne \top$, then $\ell_i < \ell_j$.

*Proof.* The value at $j$ is not $\top$, so $j$ is less than the length of $\ell$. Then so is $i$, and both values are entries of the list. A strictly increasing list has its entry $i$ less than its entry $j$. $\square$

This is `Mathlib.Tactic.Echelon.pivotOfList_lt_pivotOfList`. Together with the lookup lemma `Mathlib.Tactic.Echelon.getD_of_isPivotedList` for pivoted rows, it gives the bridge theorem `Mathlib.Tactic.Echelon.isPivotedBy_ofLists` of Section 9.

### Examples

**Example.** Let $H = \begin{pmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 0 & 7 & 8 \end{pmatrix}$, which is upper Hessenberg. Then $q_1 = X - 1$ and $q_2 = (X - 5)(X - 1) - 2 \cdot 4 = X^2 - 6X - 3$. For $q_3$, the term $t = 0$ has the factor $h_{02} h_{10} h_{21} = 3 \cdot 4 \cdot 7 = 84$, and the term $t = 1$ has $h_{12} h_{21} = 6 \cdot 7 = 42$. So

$$q_3 = (X - 8)(X^2 - 6X - 3) - 84 - 42 (X - 1) = X^3 - 14 X^2 + 3 X - 18.$$

Check: the trace of $H$ is $14$, the sum of the principal $2 \times 2$ minors is $-3 + 8 - 2 = 3$, and $\det H = -2 - 64 + 84 = 18$. These are the coefficients of the characteristic polynomial, up to sign. The coefficient list of $q_3$ is $[-18, 3, -14, 1]$.

**Counterexample.** Let $A = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \\ 1 & 0 & 0 \end{pmatrix}$. It is not upper Hessenberg, because $a_{20} = 1$. The recurrence gives $q_1 = X$, $q_2 = X^2$ and $q_3 = X \cdot X^2 - (a_{02} a_{10} a_{21} + a_{12} a_{21} X) = X^3$. But $\det(X I - A) = X (X^2 - 1) = X^3 - X$. The recurrence never reads the entry $a_{20}$, so it misses its contribution.

**Example.** Take $L = \begin{pmatrix} 1 & 0 \\ -4 & 2 \end{pmatrix}$ and $U = \begin{pmatrix} 2 & 3 \\ 0 & -2 \end{pmatrix}$ from the example of Section 9. For `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList 0 2`, the first row without $0$ entries is $[1, 0] = 1 :: [0]$, and the second row without $1$ entry is $[2] = 2 :: []$. For `Mathlib.Tactic.Echelon.IsPivotedList [0, 1]`, the first row is no zeros, then $2$, then the suffix $[3]$. The second row is one zero, then $-2$, then the empty suffix. No rows remain. The list $[0, 1]$ is increasing, so $U$ is in echelon form with the pivots $0$ and $1$.

### The library around it

- `Mathlib.Tactic.Hessenberg.hessCharpoly`: the polynomial $q_n$ of the recurrence for an array of size $n^2$.
- `Mathlib.Tactic.Hessenberg.coeffHessCharpoly`: the recurrence on lists of coefficients.
- `Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessCharpoly`: `Polynomial.ofCoeffList (coeffHessCharpoly n H) = hessCharpoly n H`.
- `Mathlib.Tactic.Hessenberg.SimilarityResult`: a similarity certificate with the array of its matrix $H$.
- `Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity`: builds the similarity certificate for the image of a literal in $\mathbb{Q}$.
- `Mathlib.Tactic.Hessenberg.CoeffListResult`: a coefficient list with a proof that it gives the characteristic polynomial.
- `Mathlib.Tactic.Hessenberg.charpolyCoeffList`: builds this result by the chain of Proposition 4.
- `Mathlib.Tactic.Hessenberg.inferCharpolyRing`: finds the instances `Algebra S ℚ` and `FaithfulSMul S ℚ`.
- `Mathlib.Tactic.Echelon.RingOps`: the operations of a carrier for the elimination.
- `Mathlib.Tactic.Echelon.BareissData`: the matrices $L$ and $U$, the swaps and the pivots that the elimination returns.
- `Mathlib.Tactic.Echelon.EntryCertifier`: procedures that prove $a = b$ and $a \ne 0$ for entries.
- `Mathlib.Tactic.Echelon.Model`: a carrier with its operations and conversions for one ring.
- `Mathlib.Tactic.Echelon.modelFor`: picks the model for a ring.
- `Mathlib.Tactic.Echelon.BareissResult`: a decomposition record with its model and data.
- `Mathlib.Tactic.Echelon.mkBareissDecomposition`: runs the elimination and certifies the result.
- `Mathlib.Tactic.Echelon.DecompositionCert`: the literals $L$ and $U$ with proofs of the decomposition and of $L A_\sigma = U$.
- `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList`: lower triangular rows with a nonzero diagonal, checked row by row.
- `Mathlib.Tactic.Echelon.IsPivotedList`: rows in echelon form with given pivot columns.
- `Mathlib.Tactic.Echelon.pivotOfList`: the pivot column of a row, or $\top$.

The recurrence for the leading blocks uses the lemmas `Mathlib.Tactic.Hessenberg.hessP_zero` and `Mathlib.Tactic.Hessenberg.hessP_succ`, and the coefficient form uses `Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessSum` for the sum of the recurrence.

### Exercises

1. (A) Use Theorem 2 to compute the characteristic polynomial of $\begin{pmatrix} 2 & 1 \\ 3 & 4 \end{pmatrix}$, and check it against $X^2 - \operatorname{tr}(A) X + \det A$.
2. (B) A tridiagonal matrix has $h_{ij} = 0$ for $|i - j| > 1$. Show that for such a matrix Theorem 2 gives the three-term recurrence $q_{k+1} = (X - h_{kk}) q_k - h_{k-1, k} h_{k, k-1} q_{k-1}$.
3. (B) Count the products of entries that the recurrence needs for an $n \times n$ upper Hessenberg matrix, and compare with the $n!$ terms of the Leibniz formula.
4. (B) Show that if one subdiagonal entry $h_{j+1, j}$ is zero, then $q_n$ is the product of the characteristic polynomials of two diagonal blocks.
5. (A) Check `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList 0 3` by the rules for the rows $[5, 0, 0]$, $[1, 2, 0]$ and $[0, 7, 3]$.
6. (B) Give rows and a strictly increasing list of columns for which `Mathlib.Tactic.Echelon.IsPivotedList` fails because a row has a nonzero entry before its pivot.
7. (C) Prove Lemma 1 directly from the Leibniz formula: show that a permutation $\rho$ with $\prod_i m_{i, \rho(i)} \ne 0$ in an upper Hessenberg matrix has $\rho(i) \ge i - 1$ for each $i$, and describe these permutations.

### Notes and history

A matrix with zeros below the first subdiagonal carries the name of Hessenberg. The recurrence for its characteristic polynomial is the method of La Budde, and Mathlib follows the account of Rehman and Ipsen. The reduction to Hessenberg form by similarity is a standard first step of the methods for the eigenvalues of a matrix. The elimination without fractions carries the name of Bareiss, and the exactness of its divisions follows from the determinant identity of Sylvester.

### Reference

<?reference?>
