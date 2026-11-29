---
title: Bareiss elimination and Hessenberg reduction
kind: api
modules:
  - Mathlib.Tactic.Echelon.Core
  - Mathlib.Tactic.Echelon.Bareiss
  - Mathlib.Tactic.Echelon.Cert
  - Mathlib.Tactic.Echelon.Reflection
  - Mathlib.Tactic.Echelon.Rat
  - Mathlib.Tactic.Echelon.Zsqrtd
  - Mathlib.Tactic.Hessenberg.Reduce
  - Mathlib.Tactic.Hessenberg.Similarity
  - Mathlib.Tactic.Hessenberg.Charpoly
  - Mathlib.Tactic.Hessenberg.CoeffList
explains:
  E2: [Mathlib.Tactic.Echelon.bareissDecomp, Mathlib.Tactic.Echelon.certifyDecomposition, Mathlib.Tactic.Echelon.isPivotedBy_ofLists, Mathlib.Tactic.Echelon.BareissExt, Mathlib.Tactic.Hessenberg.reduce, Mathlib.Tactic.Hessenberg.hessP]
  E1: auto
lower:
  Mathlib.Tactic.Echelon.bareissDecomp: "the elimination program that computes the data of Echelon.Decomposition; the proof does not depend on it"
  Mathlib.Tactic.Echelon.certifyDecomposition: "the proof builder of Echelon.Decomposition from the bridge Mathlib.Tactic.Echelon.isPivotedBy_ofLists"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bareiss elimination and Hessenberg reduction

### Overview

Some tactics of Mathlib compute a fact about a matrix literal such as `!![1, 2; 3, 4]`: `eval_det` computes the determinant, `eval_rank` computes the rank, and `eval_charpoly` computes the characteristic polynomial. Each tactic does the heavy computation outside the kernel, on fast data types, and then gives the kernel a certificate that is cheap to check. This section describes the two engines that compute these certificates. The modules `Mathlib.Tactic.Echelon.*` compute an echelon decomposition by the fraction-free elimination of Bareiss. The modules `Mathlib.Tactic.Hessenberg.*` reduce a square matrix to upper Hessenberg form and compute the characteristic polynomial of that form by a recurrence.

The section "Determinants by certificate" of this chapter describes the determinant certificates that use the echelon engine. The theory of Hessenberg matrices is in Volume 7.

### The library around it

#### The echelon certificate

The target of the echelon engine is the structure `Echelon.Decomposition A L σ pivot`. It states three facts: the matrix $L A_\sigma$ is in echelon form with the pivot columns `pivot`, the matrix $L$ is lower triangular, and the diagonal entries of $L$ are not zero. Here $A_\sigma$ is the matrix $A$ with its rows permuted by $\sigma$. Two theorems turn such a certificate into an answer. `Echelon.Decomposition.rank_eq` states that over a domain the rank of $A$ is the number of rows that have a pivot. `Echelon.Decomposition.prod_diag_mul_det` states $\left(\prod_i L_{ii}\right) \cdot \mathrm{sign}(\sigma) \det A = \prod_i (L A_\sigma)_{ii}$, so the determinant follows by one division in a domain.

The proof of the rank formula is short. Since $L$ is triangular with a nonzero diagonal, $\det L \ne 0$. So $L$ is injective over a domain and multiplication by $L$ does not change the rank. The permutation of rows does not change the rank either. In an echelon form, the rows with a pivot are linearly independent and the other rows are zero, so the rank is the number of pivots.

#### Fraction-free elimination

**Definition (Fraction-free elimination).** The function `Mathlib.Tactic.Echelon.bareissDecomp` computes the data of the certificate. It works over an abstract carrier $V$ with the operations of a `Mathlib.Tactic.Echelon.RingOps`: zero, one, multiplication, subtraction, an exact division and a test for zero. It returns a `Mathlib.Tactic.Echelon.BareissData` with the matrix $L$, the echelon form $U$, the list of row swaps and the list of pivot columns.

The method processes the columns from left to right. In column $c$ it looks for the first row $p \ge r$ with a nonzero entry, where $r$ is the current row. It swaps rows $p$ and $r$ if needed. Then, with the pivot $a = W_{rc}$ and the previous pivot $a'$ (first $1$), each lower row $i$ with entry $b = W_{ic}$ becomes

$$W_i \leftarrow \frac{a\, W_i - b\, W_r}{a'}.$$

The same step acts on the rows of $L$, so the invariant $L A_\sigma = W$ holds at each step. The theorem of Sylvester on determinants of minors shows that each division is exact: after step $k$, each entry of $W$ is a minor of order $k + 1$ of $A_\sigma$. So over $\mathbb{Z}$ the method never leaves the integers, and the size of the entries stays bounded by the size of the minors. A plain Gaussian elimination would produce fractions or, without the division, numbers that double in length at each step.

Take $A = \begin{pmatrix} 2 & 3 \\ 4 & 5 \end{pmatrix}$. The pivot is $a = 2$, and row 2 becomes $(2 \cdot 4 - 4 \cdot 2,\ 2 \cdot 5 - 4 \cdot 3) / 1 = (0, -2)$. The same step on $L$ gives the row $(-4, 2)$. So $L = \begin{pmatrix} 1 & 0 \\ -4 & 2 \end{pmatrix}$ and $U = \begin{pmatrix} 2 & 3 \\ 0 & -2 \end{pmatrix}$. The product of the diagonal of $L$ is $2$ and that of $U$ is $-4$, so $\det A = -2$.

**Definition (Decomposition certifier).** The function `Mathlib.Tactic.Echelon.certifyDecomposition` builds the proof, since the computation itself proves nothing. It proves $L A_\sigma = U$ entry by entry, and it proves that $U$ has the pivots and that $L$ has the right shape. A `Mathlib.Tactic.Echelon.EntryCertifier` proves the single facts $a = b$ and $a \ne 0$ about entries. With no certifier, the kernel checks these facts by `decide`, as in `Mathlib.Tactic.Echelon.decideCertifier`. The result is a `Mathlib.Tactic.Echelon.DecompositionCert`, which also keeps $U$ and the product equation for the tactics that need them.

#### Checks on lists

The kernel checks a statement about a list faster than the same statement about a function `Fin m → Fin n → α`. So the module `Mathlib.Tactic.Echelon.Reflection` states the shape conditions on lists of rows. The predicate `Mathlib.Tactic.Echelon.IsPivotedList` says that each row has the form `List.replicate k 0 ++ d :: suffix` with $d \ne 0$, where $k$ is the pivot column of the row, and that the rows after the last pivot are zero. The kernel checks one such equation in one pass over the row. The predicate `Mathlib.Tactic.Echelon.IsLowerTriangularDiagList` checks the shape of $L$ in the same way. The function `Mathlib.Tactic.Echelon.pivotOfList` turns the list of pivot columns into a function with values in `WithTop (Fin n)`, with the value $\top$ for a row with no pivot. The bridge theorem `Mathlib.Tactic.Echelon.isPivotedBy_ofLists` states: if the list of pivot columns is strictly increasing and `IsPivotedList` holds, then the matrix of the lists satisfies `Matrix.IsPivotedBy`. The theorems `Mathlib.Tactic.Echelon.isLowerTriangular_ofLists` and `Mathlib.Tactic.Echelon.diag_ofLists_ne_zero` are the bridges for $L$.

#### Computation models

The carrier $V$ depends on the ring. A `Mathlib.Tactic.Echelon.Model` of a ring $\alpha$ gives the operations, a map `evalEntry` from an entry of $\alpha$ to a value of $V$ with a denominator if needed, a map `mkEntry` back to a term of $\alpha$, and an optional certifier. The structure `Mathlib.Tactic.Echelon.BareissExt` is an extension that offers a model for some rings, and the attribute `bareiss_ext` registers it in `Mathlib.Tactic.Echelon.bareissExt`. The function `Mathlib.Tactic.Echelon.modelFor` takes the first extension that handles the ring. If there is none, it uses the default model `Mathlib.Tactic.Echelon.ratModel`. The function `Mathlib.Tactic.Echelon.inferBareissRing` first checks that the ring is a commutative domain, and `Mathlib.Tactic.Echelon.mkBareissDecomposition` runs the full chain.

The rational model, in `Mathlib.Tactic.Echelon.Rat`, computes with integers. It evaluates each entry to a rational number with `norm_num`. Before the elimination, `Mathlib.Tactic.Echelon.scaleRows` multiplies each row by the least common multiple of its denominators, and after the elimination `Mathlib.Tactic.Echelon.restoreScaling` puts these factors back into $L$. In characteristic $p > 0$, the test for zero is divisibility by $p$. When the kernel cannot decide equality in the ring, the model uses `Mathlib.Tactic.Echelon.normNumCertifier`, which proves the facts on entries with `norm_num`.

The model of `Mathlib.Tactic.Echelon.Zsqrtd` is an example of an extension. The extension `Mathlib.Tactic.Echelon.zsqrtdExt` handles the ring `ℤ√d` for an integer literal $d$, and so also the Gaussian integers. Its exact division in `Mathlib.Tactic.Echelon.zsqrtdOps` multiplies by the conjugate: $x / y = x \bar y / N(y)$, where $N(y) = y \bar y$ is an integer.

#### Hessenberg reduction

A square matrix $H$ is upper Hessenberg when $H_{ij} = 0$ for $i > j + 1$: all entries below the first subdiagonal are zero. The certificate of `eval_charpoly` is a `Matrix.Hessenberg.Similarity A`: a permutation $\sigma$, a lower triangular matrix $L$ with a nonzero diagonal, and an upper Hessenberg matrix $H$ with $A_\sigma L = L H$. Over a domain, $L$ is invertible over the field of fractions, so $H$ is similar to $A_\sigma$ and has the same characteristic polynomial as $A$.

The function `Mathlib.Tactic.Hessenberg.reduce` computes such a triple over $\mathbb{Q}$ by Gaussian elimination with swaps of rows and columns. For each column $m - 1$, it finds a row $p \ge m$ with a nonzero entry and swaps row and column $p$ with row and column $m$. Then for each row $i > m$ it takes $u = H_{i, m-1} / H_{m, m-1}$, subtracts $u$ times row $m$ from row $i$, and adds $u$ times column $i$ to column $m$. The column step makes the operation a similarity, so the characteristic polynomial does not change. The factor $u$ goes into $L$ at position $(i, m)$. The result is a `Mathlib.Tactic.Hessenberg.Reduction`. The function `Mathlib.Tactic.Hessenberg.mkHessenbergSimilarity` proves $A_\sigma L = L H$ by two products checked on lists, and the kernel decides the shape conditions.

#### The recurrence for the characteristic polynomial

Let $p_k$ be the characteristic polynomial of the leading $k \times k$ block of $H$. Then $p_0 = 1$ and

$$p_{k+1} = (X - H_{kk})\, p_k - \sum_{t < k} \Big( H_{tk} \prod_{j = t}^{k-1} H_{j+1, j} \Big)\, p_t.$$

The definition `Mathlib.Tactic.Hessenberg.hessP` is this recurrence, on a matrix given as an array of entries in row order. The proof is a Laplace expansion of $\det(X I - H)$ along the last column. The minor that omits row $i$ and the last column is block triangular. Its upper left block is the leading $i \times i$ block of $X I - H$, and its lower right block is triangular, with the subdiagonal entries $-H_{j+1, j}$ on its diagonal. So each minor is $p_i$ times a product of subdiagonal entries, up to sign, and the expansion gives the recurrence. The theorem `Mathlib.Tactic.Hessenberg.charpoly_eq_hessCharpoly` states the result: for an upper Hessenberg matrix $H$, `H.charpoly` equals `Mathlib.Tactic.Hessenberg.hessCharpoly` of its array of entries. Section 11 of this chapter proves it in full.

For a $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$, which is always upper Hessenberg, the recurrence gives $p_1 = X - a$ and $p_2 = (X - d)(X - a) - b c$.

The polynomial ring is not a good data type for the kernel. So the definition `Mathlib.Tactic.Hessenberg.coeffHessCharpoly` runs the same recurrence on lists of coefficients, and `Mathlib.Tactic.Hessenberg.ofCoeffList_coeffHessCharpoly` states that `Polynomial.ofCoeffList` of the result is `hessCharpoly`. The kernel computes the list by `decide`.

#### The chain of eval_charpoly

The function `Mathlib.Tactic.Hessenberg.charpolyCoeffList` puts the parts together. The reduction divides by pivots, so it works over $\mathbb{Q}$. For a ring $S$, the structure `Mathlib.Tactic.Hessenberg.CharpolyRing` asks for an algebra map $S \to \mathbb{Q}$ that is injective, and `Mathlib.Tactic.Hessenberg.inferCharpolyRing` finds these instances. The chain is: the characteristic polynomial of $A$ mapped to $\mathbb{Q}$ is that of $H$, which is `hessCharpoly`, which is the list of coefficients. Since the map $S \to \mathbb{Q}$ is injective, so is the map of polynomials, and the equation comes back to $S$. The result `Mathlib.Tactic.Hessenberg.CoeffListResult` holds the list of coefficients, constant term first, and the proof of `Matrix.charpoly A = Polynomial.ofCoeffList cs`.

#### Common errors

1. `eval_rank` fails on a matrix with a variable entry. The models evaluate each entry to a value, and a variable has no value. Substitute the values first, or use the general theory of Volume 7.
2. `eval_charpoly` fails over `ZMod p` or over a polynomial ring. The Hessenberg chain needs an injective algebra map to $\mathbb{Q}$. Over `ZMod p`, compute the determinant of the characteristic matrix in another way.
3. A new ring is slow with `eval_rank`. The default rational model may not apply, or the kernel may check the entries by `decide` through slow instances. Register a model with `bareiss_ext` that gives a fast carrier and a certifier.

### Exercises

1. (A) Run the elimination of `Mathlib.Tactic.Echelon.bareissDecomp` by hand on $\begin{pmatrix} 0 & 1 \\ 2 & 3 \end{pmatrix}$. Give the swap, $L$, $U$ and the pivot columns.
2. (A) Use the recurrence of `Mathlib.Tactic.Hessenberg.hessP` to compute the characteristic polynomial of $\begin{pmatrix} 1 & 2 & 0 \\ 3 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}$.
3. (B) Show for a $3 \times 3$ integer matrix that the second step of the fraction-free elimination divides exactly: the entry $(a\, W_{ij} - b\, W_{rj})$ is divisible by the first pivot.
4. (B) Prove that the column step of `Mathlib.Tactic.Hessenberg.reduce` is a similarity: write the row step as $E H$ for an elementary matrix $E$, and show that the column step is $H E^{-1}$.
5. (C) Prove the rank formula of `Echelon.Decomposition.rank_eq` from the three fields of the structure, over a domain $R$, by passing to the field of fractions.

### Reference

<?reference?>
