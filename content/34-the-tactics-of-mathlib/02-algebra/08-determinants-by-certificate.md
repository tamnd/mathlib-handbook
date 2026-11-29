---
title: Determinants by certificate
kind: api
modules:
  - Mathlib.Tactic.Determinant.Bird.Cert
  - Mathlib.Tactic.Determinant.Bird.Meta
  - Mathlib.Tactic.Determinant.Echelon.Cert
  - Mathlib.Tactic.Determinant.Echelon.Reflection
explains:
  E2: [Mathlib.Tactic.Determinant.certBirdDet, Mathlib.Tactic.Determinant.reifyBirdDet, Mathlib.Tactic.Determinant.Cert, Mathlib.Tactic.Determinant.CertCache, Mathlib.Tactic.Determinant.proveEchelonDet, Mathlib.Tactic.Determinant.detValue, Mathlib.Tactic.Determinant.diagProd, Mathlib.Tactic.Determinant.det_eq_of_decomposition, Mathlib.Tactic.Determinant.prod_diag_ofLists]
  E1: auto
lower:
  Mathlib.Tactic.Determinant.certBirdDet: "the top step of the certificate chain of the tactic for BirdDet.det_eq_birdDet"
  Mathlib.Tactic.Determinant.reifyBirdDet: "a parser of the call BirdDet.birdDet n A for the evaluator Mathlib.Tactic.Determinant.certBirdDet"
  Mathlib.Tactic.Determinant.proveEchelonDet: "the meta program that applies Mathlib.Tactic.Determinant.det_eq_of_decomposition"
  Mathlib.Tactic.Determinant.detValue: "a helper of Mathlib.Tactic.Determinant.proveEchelonDet that guesses the value v of the determinant"
  Mathlib.Tactic.Determinant.diagProd: "a list form of the product of a diagonal, for kernel computation in Mathlib.Tactic.Determinant.det_eq_of_decomposition"
  Mathlib.Tactic.Determinant.det_eq_of_decomposition: "the soundness lemma of the tactic eval_det; the mathematics is the product rule for determinants"
  Mathlib.Tactic.Determinant.prod_diag_ofLists: "a bridge between Mathlib.Tactic.Determinant.diagProd and the product over Fin m"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Determinants by certificate

### Overview

The simproc `norm_det` and the tactic `eval_det` compute the determinant of a matrix that is written as a literal `!![a, b; c, d]` over a commutative ring. The tactic `eval_det` is `simp only [norm_det]`. For a matrix of numbers the result is a number. For a matrix with variables the result is a polynomial in the ring normal form of `ring` (Section 1), so a call of `ring` after `eval_det` usually closes the goal:

```lean
example : Matrix.det (R := ℤ) !![1, 2; 3, 4] = -2 := by
  eval_det

example {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  eval_det
  ring
```

The proof must be checked by the kernel, so the tactic cannot simply expand the Leibniz formula, which has $n!$ terms. It uses two methods. The fast method computes an echelon decomposition of the matrix outside the kernel, and gives the kernel the decomposition as a certificate. This method needs a domain and entries without variables. The general method computes the determinant with a division-free algorithm of $O(n^4)$ ring operations, and proves each step with the normal form of `ring`. The four modules of this section hold the certificates of the two methods. The section on matrix literals of this chapter describes the simproc itself, and the section on Bareiss elimination describes the elimination that finds the echelon form.

### The library around it

#### The two methods

The simproc first reads the entries of the literal in row-major order. If the matrix has no free variable and no metavariable, and an instance `IsDomain` exists for the ring, it tries the echelon method with `Mathlib.Tactic.Determinant.proveEchelonDet`. When this method fails or gives up, it uses the division-free method. The second method rewrites the determinant with the theorem `BirdDet.det_eq_birdDet`, which says that the determinant of a matrix stored in an array equals `BirdDet.birdDet n A`. Then it evaluates `BirdDet.birdDet n A` step by step.

| Method | Needs | Cost | Output |
| --- | --- | --- | --- |
| echelon decomposition | `IsDomain`, closed entries | $O(n^3)$ operations, one certificate | a numeral or a normalized fraction |
| division-free algorithm | `CommRing` only | $O(n^4)$ ring operations, each one proved | a ring normal form |

#### The division-free algorithm

The definition `BirdDet.birdDet` in `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs` works on a matrix $A$ of size $n \times n$, stored in an array. For a matrix $F$, let $\mu(F)$ be the upper triangular matrix with

$$\mu(F)_{ij} = \begin{cases} F_{ij} & i < j, \\ -\sum_{k > i} F_{kk} & i = j, \\ 0 & i > j. \end{cases}$$

Put $F_0 = A$ and $F_{t+1} = \mu(F_t) \cdot A$. The entry $(i, j)$ of one step is `BirdDet.stepEntry`:

$$(F_{t+1})_{ij} = -\Big(\sum_{k > i} (F_t)_{kk}\Big) A_{ij} + \sum_{k > i} (F_t)_{ik} A_{kj}.$$

The sums are `BirdDet.sumFrom n lo f`, the sum $f(lo) + \dots + f(n - 1)$. The algorithm returns $(-1)^{n-1} (F_{n-1})_{00}$, and `BirdDet.det_eq_birdDet` proves that this is the determinant. No step divides, so the algorithm works in each commutative ring. Each entry of $F_{t+1}$ needs $O(n)$ products, there are $n^2$ entries and $n - 1$ steps, so the cost is $O(n^4)$.

For $n = 2$ and $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, the matrix $\mu(F_0)$ is $\begin{pmatrix} -d & b \\ 0 & 0 \end{pmatrix}$, so $(F_1)_{00} = -da + bc$ and the result is $(-1)^1 (bc - ad) = ad - bc$.

#### The chain of certificates

The module `Mathlib.Tactic.Determinant.Bird.Meta` reads the call. The function `Mathlib.Tactic.Determinant.reifyBirdDet` takes an expression `BirdDet.birdDet n A` and checks that the dimension $n$ is a numeral and that the array $A$ is a literal with $n^2$ entries. It returns a value of `Mathlib.Tactic.Determinant.ReifiedBirdDet`: the ring instance and a context `Mathlib.Tactic.Determinant.Ctx`. The context holds the entries, the dimension and the cache of the normalizer of `ring`. The function `Mathlib.Tactic.Determinant.arrayLiteral?` reads an array literal, also after a reduction to weak head normal form.

The module `Mathlib.Tactic.Determinant.Bird.Cert` holds the evaluator. A certificate `Mathlib.Tactic.Determinant.Cert` is a triple: an expression $s$ (the field `Mathlib.Tactic.Determinant.Cert.subject`), its ring normal form $r$ (`Mathlib.Tactic.Determinant.Cert.norm`), and a proof of $s = r$ (`Mathlib.Tactic.Determinant.Cert.proof`). A flag records whether $r$ is zero. Each operation builds a larger certificate from smaller ones:

| Function | Subject |
| --- | --- |
| `Mathlib.Tactic.Determinant.certEntry` | an entry `BirdDet.get n A i j` |
| `Mathlib.Tactic.Determinant.certAdd`, `Mathlib.Tactic.Determinant.certMul`, `Mathlib.Tactic.Determinant.certNeg` | a sum, a product, a negation of two subjects |
| `Mathlib.Tactic.Determinant.certSumFromStop`, `Mathlib.Tactic.Determinant.certSumFromStep` | a sum `BirdDet.sumFrom`, by `BirdDet.sumFrom_stop` and `BirdDet.sumFrom_step` |
| `Mathlib.Tactic.Determinant.certIterStepEntry` | an entry $(F_t)_{ij}$ |
| `Mathlib.Tactic.Determinant.certDiag`, `Mathlib.Tactic.Determinant.certTail` | the two sums of one step |
| `Mathlib.Tactic.Determinant.certBirdSign` | the sign $(-1)^k$ |
| `Mathlib.Tactic.Determinant.certBirdDet` | the whole call, by `BirdDet.birdDet_zero` or `BirdDet.birdDet_eq` |

The function `Mathlib.Tactic.Determinant.certAdd` takes certificates $s_1 = r_1$ and $s_2 = r_2$, computes the normal form $r$ of $r_1 + r_2$ with the normalizer of `ring`, and returns $s_1 + s_2 = r$. The function `Mathlib.Tactic.Determinant.Cert.chainProof` puts an equation in front of a certificate: from $s = r$ and $l = s$ it gives $l = r$. So each unfolding lemma of the algorithm is one link of the chain, and the normalizer is called only on normal forms, which stay small.

The entry $(F_t)_{ij}$ occurs in many sums, so the evaluator keeps a cache `Mathlib.Tactic.Determinant.CertCache` with three tables: the entries of $A$, the entries $(F_t)_{ij}$ keyed by $(t, i, j)$, and the diagonal sums. The monad `Mathlib.Tactic.Determinant.CertM` carries this cache as a state and the context as a reader. Without the cache, the recursion would compute each entry once for each path that uses it, and the cost would grow exponentially in $n$. Two shortcuts use the zero flag: `Mathlib.Tactic.Determinant.zeroProdCert` proves $x \cdot s = 0$ from $s = 0$ without a normal form for $x$, and `Mathlib.Tactic.Determinant.zeroCertOfProof` makes a certificate from a proof of $s = 0$. A matrix with many zero entries is therefore cheap.

#### The echelon certificate

The module `Mathlib.Tactic.Determinant.Echelon.Reflection` holds the theorems of the fast method. The structure `Echelon.Decomposition A L σ pivot` says that $L$ is lower triangular with nonzero diagonal and that $L \cdot A_\sigma$ is in echelon form, where $A_\sigma$ is $A$ with its rows permuted by $\sigma$.

**Theorem** (`Mathlib.Tactic.Determinant.det_eq_of_decomposition`). Let $R$ be a commutative ring that is a domain, and let $L \cdot A_\sigma = U$ be a decomposition of this kind of a square matrix $A$. Let $l$ and $u$ be the products of the diagonal entries of $L$ and $U$, and let $s = \operatorname{sign}(\sigma)$. If $l \cdot (s \cdot v) = u$, then $\det A = v$.

*Proof.* The matrices $L$ and $U$ are triangular, so $\det L = l$ and $\det U = u$. By the product rule and the rule for a permutation of rows, $l \cdot s \cdot \det A = \det(L \cdot A_\sigma) = u = l \cdot s \cdot v$. The sign $s$ is a unit, and $l \neq 0$ because each diagonal entry of $L$ is nonzero and $R$ is a domain. So both factors cancel, and $\det A = v$. $\square$

The product of a diagonal is `Mathlib.Tactic.Determinant.diagProd k c rows`, the product of the entries at the positions $(i, k + i)$ for $i < c$, where a missing entry counts as $0$. It works on lists of rows, so the kernel computes it by a short recursion and not by a product over `Fin m`. The theorem `Mathlib.Tactic.Determinant.prod_diag_ofLists` connects the two: the product over $i$ of the entries $(i, i)$ of `Mathlib.Tactic.Matrix.ofLists m m rows` is `Mathlib.Tactic.Determinant.diagProd 0 m rows`. Its proof is short: the closed form `Mathlib.Tactic.Determinant.diagProd_eq` with $k = 0$ writes the right side as the product of the entries at the positions $(i, i)$, with $0$ for a missing entry, and these are the diagonal entries of `Mathlib.Tactic.Matrix.ofLists m m rows`. The lemmas `Mathlib.Tactic.Determinant.diagProd_zero`, `Mathlib.Tactic.Determinant.diagProd_add_one_cons` and `Mathlib.Tactic.Determinant.diagProd_eq` give the recursion and the closed form.

The module `Mathlib.Tactic.Determinant.Echelon.Cert` builds the certificate. The function `Mathlib.Tactic.Determinant.proveEchelonDet` asks the fraction-free elimination of `Mathlib.Tactic.Echelon.mkBareissDecomposition` for $L$, $U$, the row swaps and the pivots. Then it proves the five hypotheses of the theorem: the decomposition, the product $L \cdot A_\sigma = U$, the two diagonal products by `Mathlib.Tactic.Determinant.certifyDiagProd`, the sign of the permutation, and the last equation $l \cdot (s \cdot v) = u$. The value $v$ comes from `Mathlib.Tactic.Determinant.detValue`:

1. If there are fewer than $m$ pivots, the matrix is singular and $v = 0$.
2. Otherwise $v = \pm u / l$, with the sign from the parity of the number of swaps, if the division is exact.
3. If the division is not exact and the ring is a division ring, $v$ is the fraction $\pm u / l$, put in the normal form of `norm_num`.
4. Otherwise the function returns nothing, and the simproc uses the division-free method.

#### Common errors

1. `eval_det` acts only on a literal `!![...]` whose size is a numeral. For a matrix such as `Matrix.of fun i j => (i + j : ℤ)` it does nothing. Rewrite the matrix as a literal first, or use `Matrix.det_fin_two` and `Matrix.det_fin_three`.
2. For a matrix with variables, the result is a ring normal form and does not have the shape of the stated right side. Close the goal with `ring` after `eval_det`, not with `rfl`.
3. Over a ring that is not a domain, such as `ZMod 4`, the fast method is skipped. The division-free method still works, but for a large matrix it is slower by a factor of about $n$.

### Exercises

1. (A) Run the division-free algorithm by hand on $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$. Write $\mu(F_0)$, the entry $(F_1)_{00}$, and the result.
2. (A) Compute `Mathlib.Tactic.Determinant.diagProd 1 2 [[1, 2, 3], [4, 5, 6]]` from its definition.
3. (B) For a $3 \times 3$ matrix, write the two matrices $\mu(F_0)$ and $\mu(F_1)$ in terms of the entries of $A$ and $F_1$, and check that $(-1)^2 (F_2)_{00}$ is the determinant of an upper triangular $A$.
4. (B) Show where the proof of `Mathlib.Tactic.Determinant.det_eq_of_decomposition` uses that $R$ is a domain. In `ZMod 4`, take $L = \operatorname{diag}(2, 1)$ and $A = \operatorname{diag}(2, 1)$, and find a value $v \neq \det A$ with $l \cdot v = u$.
5. (B) Count the certificates that `Mathlib.Tactic.Determinant.certBirdDet` builds for an $n \times n$ matrix with and without the cache `Mathlib.Tactic.Determinant.CertCache`, as a function of $n$.
6. (C) Explain why `Mathlib.Tactic.Determinant.detValue` returns $0$ when the decomposition has fewer than $m$ pivots, without a division, in a ring of positive characteristic.

### Reference

<?reference?>
