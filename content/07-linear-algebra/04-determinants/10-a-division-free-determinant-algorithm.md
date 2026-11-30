---
title: A division free algorithm for the determinant
kind: theory
modules:
  - Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
  - Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
explains:
  E3: [BirdDet.det_eq_birdDet]
  E2: [BirdDet.Spec.birdDet, BirdDet.birdDet, BirdDet.birdDet_eq, BirdDet.birdDet_zero, BirdDet.get, BirdDet.stepEntry, BirdDet.sumFrom, BirdDet.sumFrom_step, BirdDet.sumFrom_stop]
  E1: auto
lower:
  BirdDet.Spec.birdDet: "the matrix form of the algorithm; its value is the subject of BirdDet.det_eq_birdDet"
  BirdDet.birdDet: "the array form of the algorithm; its value is given by BirdDet.det_eq_birdDet"
  BirdDet.birdDet_eq: "an unfolding equation of the definition BirdDet.birdDet"
  BirdDet.birdDet_zero: "the unfolding equation of BirdDet.birdDet for the empty matrix"
  BirdDet.get: "a helper that reads an entry of an array in row major order"
  BirdDet.stepEntry: "one entry of the recurrence step inside BirdDet.birdDet"
  BirdDet.sumFrom: "a helper for the finite sums inside BirdDet.stepEntry"
  BirdDet.sumFrom_step: "an unfolding equation of the helper BirdDet.sumFrom"
  BirdDet.sumFrom_stop: "the unfolding equation of the helper BirdDet.sumFrom for an empty range"
families: []
requires: [V07.C03, V05.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## A division free algorithm for the determinant

### Overview

The formula of Leibniz of Section 1 needs about $n \cdot n!$ operations, and the Laplace expansion is not faster. Row reduction needs about $n^3$ operations, but it divides by the pivots. Over a field this is fine. Over the integers, over a ring of polynomials or over $\mathbb{Z}/12$, a division is not available or leaves the ring. The characteristic polynomial of Chapter 5 is the determinant of a matrix of polynomials, so this case is common.

A division free algorithm uses only additions, subtractions and multiplications. The algorithm of Bird is one of the shortest. It repeats one simple step $n - 1$ times on an $n \times n$ matrix, and each step is the product of the matrix $A$ with an upper triangular matrix. The cost is $O(n^4)$ ring operations. The proof that it computes the determinant is a single invariant, proved by induction, which expresses each entry of the intermediate matrices as a signed sum of minors of $A$. The Laplace expansion of Section 1 is the main tool of the proof.

Mathlib has the algorithm in two forms. The matrix form `BirdDet.Spec.birdDet` is easy to reason about. The array form `BirdDet.birdDet` stores the entries in an array and is fast to evaluate. The main theorem of this section says that the array form computes `Matrix.det`.

### Definitions

In this section $R$ is a commutative ring and $A$ is an $n \times n$ matrix over $R$, with the indices $1, \dots, n$. Mathlib counts the indices from $0$; this changes no argument.

**Definition (The step of Bird).** For an $n \times n$ matrix $F$, let $\mu(F)$ be the upper triangular matrix with
$$\mu(F)_{ij} = \begin{cases} 0 & \text{if } i > j, \\ -\sum_{k > i} F_{kk} & \text{if } i = j, \\ F_{ij} & \text{if } i < j. \end{cases}$$
The step of Bird maps $F$ to $\mu(F) A$. In entries,
$$(\mu(F) A)_{ij} = -\Big(\sum_{k > i} F_{kk}\Big) A_{ij} + \sum_{k > i} F_{ik} A_{kj}.$$

So $\mu(F)$ keeps the strict upper part of $F$, deletes the lower part, and puts on the diagonal the negatives of the partial sums of the diagonal of $F$, from below. The last diagonal entry is $0$. Let $F_0 = A$ and $F_{p+1} = \mu(F_p) A$.

**Definition (The determinant of Bird).** For $n = 0$ the value is $1$. For $n = k + 1$ the value is $(-1)^k (F_k)_{11}$.

::: mathlib
`BirdDet.Spec.birdDet` · `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs`

The matrix form for `A : Matrix (Fin n) (Fin n) R`. The step is `BirdDet.Spec.stepEntry A F`, and for `n = k + 1` the value is `(-1) ^ k * (stepEntry A)^[k] A 0 0`, with the iterate `f^[k]` of a function.

<?decl BirdDet.Spec.birdDet?>
:::

The array form works with natural numbers as indices and with an array of $n^2$ entries in row major order: the entry $(i, j)$, counted from $0$, is at the place $n i + j$. Three helpers make this concrete.

**Definition (Helpers of the array form).** (a) The lookup $\operatorname{get}(n, A, i, j)$ is the entry at the place $n i + j$ of the array $A$, and $0$ if the place is outside the array. (b) The sum $\operatorname{sumFrom}(n, lo, f)$ is $f(lo) + f(lo + 1) + \dots + f(n - 1)$, and $0$ if $lo \ge n$. (c) The step $\operatorname{stepEntry}(n, A, F, i, j)$ is the entry formula of the step of Bird, with the two sums over $k$ from $i + 1$ to $n - 1$ written with $\operatorname{sumFrom}$ and the entries of $A$ read with $\operatorname{get}$.

The helpers exist for speed: a function on natural numbers and an array avoid the overhead of the type `Fin n` and of the function type of a matrix.

- `BirdDet.get`: `BirdDet.get n A i j = A.getD (n * i + j) 0`, a lookup without a bound check.
- `BirdDet.sumFrom`: the recursive sum `if lo < n then f lo + sumFrom n (lo + 1) f else 0`.
- `BirdDet.stepEntry`: the entry `-(sumFrom n (i + 1) fun k => F k k) * get n A i j + sumFrom n (i + 1) fun k => F i k * get n A k j`.

**Definition (The array form).** The value $\operatorname{birdDet}(n, A)$ is $1$ for $n = 0$, and for $n = k + 1$ it is $(-1)^k$ times the entry $(0, 0)$ of the $k$ times iterated step, applied to the function $(i, j) \mapsto \operatorname{get}(n, A, i, j)$.

::: mathlib
`BirdDet.birdDet` · `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs`

The function `BirdDet.birdDet n A` for `A : Array R`. It is a plain recursive function, so `#eval` and the kernel can compute it for a concrete array.

<?decl BirdDet.birdDet?>
:::

### Theorems and proofs

The first results only unfold the definitions. A proof about the algorithm, or a computation by rewriting, starts with them.

**Lemma (Unfolding equations).** (a) If $lo < n$, then $\operatorname{sumFrom}(n, lo, f) = f(lo) + \operatorname{sumFrom}(n, lo + 1, f)$. (b) If $lo \ge n$, then $\operatorname{sumFrom}(n, lo, f) = 0$. (c) $\operatorname{birdDet}(0, A) = 1$. (d) If $n = k + 1$, then $\operatorname{birdDet}(n, A) = (-1)^k \big(\operatorname{stepEntry}^k \operatorname{get}\big)(0, 0)$.

*Proof.* Each equation is the definition, read in one of its cases: (a) and (b) are the two branches of the test $lo < n$, and (c) and (d) are the two cases $0$ and $k + 1$ of the match on $n$. $\square$

- `BirdDet.sumFrom_step`: for `lo < n`, `sumFrom n lo f = f lo + sumFrom n (lo + 1) f`.
- `BirdDet.sumFrom_stop`: for `¬ lo < n`, `sumFrom n lo f = 0`.
- `BirdDet.birdDet_zero`: `birdDet 0 A = 1`, the determinant of the empty matrix.
- `BirdDet.birdDet_eq`: for `n = k + 1`, `birdDet n A = (-1) ^ k * (stepEntry n A)^[k] (get n A) 0 0`. The hypothesis `n = k + 1` is an argument, so that a rewrite works for each `n` with a known predecessor.

The proof of correctness needs some notation for minors. For an index $i$ and $p \ge 0$, let $S_p(i)$ be the set of the sequences $\alpha = (\alpha_1, \dots, \alpha_p)$ with $i < \alpha_1 < \alpha_2 < \dots < \alpha_p \le n$. For indices $i, j$ and $\alpha \in S_p(i)$, let $A[i\alpha \mid j\alpha]$ be the $(p + 1) \times (p + 1)$ matrix with the rows $i, \alpha_1, \dots, \alpha_p$ and the columns $j, \alpha_1, \dots, \alpha_p$ of $A$, in this order. Its determinant is a bordered minor of $A$. For $i = j$ it is the principal minor $\det A[\beta \mid \beta]$ of the sequence $\beta = (i, \alpha_1, \dots, \alpha_p)$.

**Lemma (The invariant of Bird).** For each $p \ge 0$ and all indices $i, j$,
$$(F_p)_{ij} = (-1)^p \sum_{\alpha \in S_p(i)} \det A[i\alpha \mid j\alpha].$$

*Proof.* By induction on $p$. For $p = 0$, the set $S_0(i)$ has only the empty sequence, and $\det A[i \mid j] = A_{ij} = (F_0)_{ij}$.

Suppose that the formula holds for $p$. Step 1, the diagonal sum. By the hypothesis,
$$\sum_{k > i} (F_p)_{kk} = (-1)^p \sum_{k > i} \sum_{\alpha \in S_p(k)} \det A[k\alpha \mid k\alpha].$$
A pair $(k, \alpha)$ with $k > i$ and $\alpha \in S_p(k)$ is the same as a sequence $\beta = (k, \alpha_1, \dots, \alpha_p)$ in $S_{p+1}(i)$. So the sum is $(-1)^p \sum_{\beta \in S_{p+1}(i)} \det A[\beta \mid \beta]$.

Step 2, the formula of the step. Put Step 1 and the hypothesis into the entry formula of the step of Bird:
$$(F_{p+1})_{ij} = (-1)^{p+1} \Big( \sum_{\beta \in S_{p+1}(i)} \det A[\beta \mid \beta] \, A_{ij} - \sum_{k > i} \sum_{\alpha \in S_p(i)} \det A[i\alpha \mid k\alpha] \, A_{kj} \Big). \qquad (1)$$

Step 3, the expansion of a bordered minor. Let $\beta \in S_{p+1}(i)$. Expand $\det A[i\beta \mid j\beta]$ along its first column, the column $j$. The first entry of this column is $A_{ij}$, with the sign $+1$ and the minor $\det A[\beta \mid \beta]$. The entry in the position $t + 1$ is $A_{\beta_t j}$, with the sign $(-1)^t$. Its minor has the rows $i$ and $\beta$ without $\beta_t$, and the columns $\beta_1, \dots, \beta_{p+1}$. Move the column $\beta_t$ to the front by $t - 1$ swaps of adjacent columns. This gives the sign $(-1)^{t-1}$ and the matrix $A[i\beta' \mid \beta_t \beta']$, where $\beta'$ is $\beta$ without $\beta_t$. The total sign is $(-1)^t (-1)^{t-1} = -1$, so
$$\det A[i\beta \mid j\beta] = \det A[\beta \mid \beta] \, A_{ij} - \sum_{t=1}^{p+1} \det A[i\beta' \mid \beta_t \beta'] \, A_{\beta_t j}. \qquad (2)$$

Step 4, the comparison. Sum (2) over $\beta \in S_{p+1}(i)$. The first terms give the first sum of (1). It remains to show that the double sum of (1) equals the double sum of (2). In the double sum of (1), take a term $(k, \alpha)$. If $k$ is one of the $\alpha_s$, then the matrix $A[i\alpha \mid k\alpha]$ has two equal columns, and its determinant is $0$ by Section 1. If $k$ is not one of the $\alpha_s$, insert $k$ into $\alpha$ at its place in the order. This gives a sequence $\beta \in S_{p+1}(i)$, since $k > i$, together with the position $t$ of $k$ in $\beta$, and then $\beta' = \alpha$ and $\beta_t = k$. The map $(k, \alpha) \mapsto (\beta, t)$ is a bijection onto all the pairs of a $\beta \in S_{p+1}(i)$ and a position $t$: the inverse deletes $\beta_t$. The terms agree under this bijection. So the two double sums are equal, and (1) and the sum of (2) give
$$(F_{p+1})_{ij} = (-1)^{p+1} \sum_{\beta \in S_{p+1}(i)} \det A[i\beta \mid j\beta].$$
This is the formula for $p + 1$. $\square$

**Theorem (Correctness of the algorithm of Bird).** For each commutative ring $R$ and each $n \times n$ matrix $A$ over $R$, the algorithm of Bird returns $\det A$. In the array form: if the array $A$ has $n^2$ entries, then $\det$ of the matrix with these entries in row major order is $\operatorname{birdDet}(n, A)$.

*Proof.* For $n = 0$ both sides are $1$. Let $n = k + 1$. Apply the lemma with $p = k$ and $i = j = 1$. A sequence in $S_k(1)$ has $k = n - 1$ strictly increasing entries in $\{2, \dots, n\}$, so $S_k(1)$ has the one element $(2, 3, \dots, n)$. The matrix $A[1, 2, \dots, n \mid 1, 2, \dots, n]$ is $A$. So $(F_k)_{11} = (-1)^k \det A$, and the value of the algorithm is $(-1)^k (F_k)_{11} = (-1)^{2k} \det A = \det A$.

For the array form, it remains to show that the array recurrence computes the same entries. Let $M$ be the matrix with $M_{ij} = \operatorname{get}(n, A, i, j)$ for $i, j < n$; it is the matrix of the array, since the place $n i + j$ is inside the array. The sum $\operatorname{sumFrom}(n, i + 1, f)$ is $\sum_{i < k < n} f(k)$, by induction on $n - i$ with the unfolding equations (a) and (b). So the formula of $\operatorname{stepEntry}$ is the entry formula of the step of Bird for $M$. By induction on the number of steps, the $t$ times iterated array step agrees with $F_t$ at each pair $i, j < n$. At $t = k$ and $(i, j) = (0, 0)$, the two forms give the same value. $\square$

::: mathlib
`BirdDet.det_eq_birdDet` · `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness`

For `A : Array R` and `hA : A.size = n * n`: `Matrix.det (.ofArray A hA) = birdDet n A`, where `Matrix.ofArray` reads the array as a matrix in row major order. The module proves the matrix form first and follows the equations of the paper of Bird, with a word `Fin p → Fin n` for a sequence $\alpha$.

<?decl BirdDet.det_eq_birdDet?>
:::

**Proposition (Cost).** The algorithm uses $O(n^4)$ additions and multiplications in $R$.

*Proof.* One step computes $n$ partial sums of the diagonal and then $n^2$ entries, each with at most $2n$ products. So one step costs $O(n^3)$ operations, and there are $n - 1$ steps. $\square$

### Examples

**Example (The $2 \times 2$ case).** Let $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. Here $n = 2$ and $k = 1$, so one step is needed. For $F_0 = A$, the diagonal of $\mu(A)$ is $-d$ and $0$, so
$$\mu(A) = \begin{pmatrix} -d & b \\ 0 & 0 \end{pmatrix}, \qquad F_1 = \mu(A) A = \begin{pmatrix} b c - a d & -b d + b d \\ 0 & 0 \end{pmatrix} = \begin{pmatrix} b c - a d & 0 \\ 0 & 0 \end{pmatrix}.$$
The value is $(-1)^1 (b c - a d) = a d - b c$, the formula of Section 1. No division occurs.

**Example (A $3 \times 3$ matrix over $\mathbb{Z}$).** Take the matrix of the first example of Section 1,
$$A = \begin{pmatrix} 2 & 1 & 3 \\ 0 & -1 & 4 \\ 1 & 2 & 0 \end{pmatrix}, \qquad \det A = -9.$$
Step 1. The diagonal of $\mu(A)$ is $-(A_{22} + A_{33}) = 1$, $-A_{33} = 0$ and $0$. So
$$\mu(A) = \begin{pmatrix} 1 & 1 & 3 \\ 0 & 0 & 4 \\ 0 & 0 & 0 \end{pmatrix}, \qquad F_1 = \mu(A) A = \begin{pmatrix} 5 & 6 & 7 \\ 4 & 8 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$
For example, the first row of $F_1$ is $1 \cdot (2, 1, 3) + 1 \cdot (0, -1, 4) + 3 \cdot (1, 2, 0) = (5, 6, 7)$. Step 2. The diagonal of $\mu(F_1)$ starts with $-(8 + 0) = -8$, and only the first row of $F_2$ matters:
$$(F_2)_{1 \cdot} = -8 \cdot (2, 1, 3) + 6 \cdot (0, -1, 4) + 7 \cdot (1, 2, 0) = (-9, 0, 0).$$
The value is $(-1)^2 (F_2)_{11} = -9 = \det A$. The invariant also checks: $(F_1)_{11} = -(\det A[1, 2 \mid 1, 2] + \det A[1, 3 \mid 1, 3]) = -((-2) + (-3)) = 5$.

**Example (The array form).** The matrix $A$ of the last example is the array $(2, 1, 3, 0, -1, 4, 1, 2, 0)$ of $9$ entries. With the indices from $0$, $\operatorname{get}(3, A, 2, 0)$ is the entry at the place $3 \cdot 2 + 0 = 6$, which is $1 = A_{31}$. The theorem says that $\operatorname{birdDet}(3, A) = -9$.

### The library around it

The module `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs` has the definitions and the unfolding equations, and `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness` has the proof. The step of the matrix form is `BirdDet.Spec.stepEntry`, and the matrix of an array is `Matrix.ofArray`. The other determinant algorithms of Mathlib are the formula of Leibniz `Matrix.det_apply` and the expansion `Matrix.det_succ_row_zero` of Section 1. Section 9 gives a way to check a determinant from an echelon certificate.

### Exercises

1. (A) Run the algorithm of Bird by hand on $\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ and check the value $-2$.
2. (A) Compute $\operatorname{sumFrom}(3, 0, f)$ with the unfolding equations, and show that $\operatorname{sumFrom}(n, lo, f) = 0$ for $lo \ge n$.
3. (A) In the $3 \times 3$ example, check the invariant for the entry $(F_1)_{12} = 6$. Hint: one of the two minors has two equal columns.
4. (B) Show that the last row of $F_p$ is zero for each $p \ge 1$. Hint: the last row of $\mu(F)$ is zero.
5. (B) Show that only the first row and the diagonal of $F_{n-2}$ are needed to compute the entry $(F_{n-1})_{11}$. Use this to save work in the last step.
6. (C) Use Step 1 of the proof of the lemma to show that $-\sum_{k \ge 1} (F_p)_{kk}$ is $(-1)^{p+1}$ times the sum of the principal minors of size $p + 1$ of $A$. Deduce that the algorithm also computes, up to sign, the coefficients of the characteristic polynomial of Chapter 5.

### Notes and history

The algorithm carries the name of Bird, who published it as a short functional program. Other division free methods, such as the algorithm of Berkowitz and the method of Samuelson, compute the characteristic polynomial and give the determinant as its constant coefficient. The proof of this section follows the numbered equations of the paper of Bird, which Mathlib also follows.

### Reference

<?reference?>
