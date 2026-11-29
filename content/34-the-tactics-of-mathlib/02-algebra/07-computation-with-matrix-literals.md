---
title: Computation with matrix literals
kind: api
modules:
  - Mathlib.Tactic.Matrix.Cert
  - Mathlib.Tactic.Matrix.ListMatrix
  - Mathlib.Tactic.Matrix.MulExpand
  - Mathlib.Tactic.Matrix.OfLists
  - Mathlib.Tactic.Matrix.Parsing
  - Mathlib.Tactic.Matrix.Swaps
  - Mathlib.Tactic.NormCharpoly
  - Mathlib.Tactic.NormDet
  - Mathlib.Tactic.NormMatMul
  - Mathlib.Tactic.NormRank
  - Mathlib.Tactic.Simproc.IsIndecomposable
  - Mathlib.Tactic.Simproc.VecPerm
  - Mathlib.Tactic.Simproc.FinsetInterval
explains:
  E2: [norm_det, norm_charpoly, norm_matmul, norm_rank, Matrix.reduceIsIndecomposable, Mathlib.Tactic.Matrix.ofLists_mul, Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps, Mathlib.Tactic.Matrix.IsIndecomposable.isIndecomposable_of_spansFrom, Mathlib.Tactic.FinVec.vecPerm, Finset.Icc_ofNat_ofNat]
  E1: auto
lower:
  Matrix.reduceIsIndecomposable: "a decision procedure for Matrix.IsIndecomposable on literals; its soundness rests on Mathlib.Tactic.Matrix.IsIndecomposable.isIndecomposable_of_spansFrom"
  Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps: "the list form of Equiv.Perm.sign_swap for a product of swaps, used for the sign in Echelon.Decomposition.prod_diag_mul_det"
families: []
requires: [V00]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Computation with matrix literals

### Overview

A matrix literal is a matrix written entry by entry, such as `!![1, 2; 3, 4]`. A proof about a small concrete matrix often needs its product with another matrix, its determinant, its characteristic polynomial or its rank. The definitions in Mathlib are not made for computation: the determinant is a sum over all permutations, and the rank is the dimension of a subspace. The simprocs of this section compute these values for literals and prove the result.

The section has three parts. The first part is the common library: a matrix as a list of rows, and the lemmas that move an operation from lists to matrices. The second part is the frontends `norm_matmul`, `norm_det`, `norm_charpoly` and `norm_rank`, with their tactics. The third part is three simprocs for other finite objects: the indecomposable matrices, the permuted vectors and the intervals of numerals. The certificates of the determinant are explained in the section "Determinants by certificate" of this chapter.

### The library around it

#### Matrices as lists of rows

The notation `!![a, b; c, d]` elaborates to nested vectors, and a lemma about it must unfold each entry. The library uses a second form: a list of rows, read as a matrix by `Mathlib.Tactic.Matrix.ofLists`. A missing entry reads as $0$. The two forms are equal by definition on literals, so a tactic can change one into the other with no proof step.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Matrix.ofLists` | the $m \times n$ matrix whose rows are the given lists |
| `Mathlib.Tactic.Matrix.ListMatrix.mul` | the product of two lists of rows |
| `Mathlib.Tactic.Matrix.ListMatrix.transpose` | the transpose of a list of rows |
| `Mathlib.Tactic.Matrix.ofLists_mul` | `ofLists l m A * ofLists m n B = ofLists l n (ListMatrix.mul l m n A B)` |
| `Mathlib.Tactic.Matrix.ofLists_transpose` | the transpose of `ofLists m n rows` is `ofLists n m` of the transposed rows |
| `Mathlib.Tactic.Matrix.ListMatrix.getD_mul` | the entry $(i, j)$ of the product is the dot product of row $i$ of $A$ and row $j$ of the transpose of $B$ |

The lemma `Mathlib.Tactic.Matrix.ofLists_mul` is the base of `norm_matmul`. It turns a product of matrices into a product of lists, which is a finite computation. The lemma `Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq` says that the dot product of lists is the dot product of vectors.

The module `Mathlib.Tactic.Matrix.MulExpand` builds the product of two literals one entry at a time. The function `Mathlib.Tactic.Matrix.proveMul` returns a value of `Mathlib.Tactic.Matrix.MulEq`: the rows of the product, and a proof. It unfolds the dot product one term at a time with `Mathlib.Tactic.Matrix.ListMatrix.dotProduct_add_one_cons_cons`. If the kernel unfolds the whole definition at once, it can start to evaluate the arithmetic of the entries too early, and the check becomes slow.

The module `Mathlib.Tactic.Matrix.Cert` has the common steps of the certificates. The function `Mathlib.Tactic.Matrix.certifyProductEq` proves that a product of two literals is a third literal. The function `Mathlib.Tactic.Matrix.certifyRowsEq` proves that two lists of rows are equal from the equations of their entries. The module `Mathlib.Tactic.Matrix.Parsing` has one function, `Mathlib.Tactic.Matrix.matchMatrixLit?`, which reads the size and the entries of a literal, or fails if the term is not a literal.

The module `Mathlib.Tactic.Matrix.Swaps` is about the permutations of rows. The function `Mathlib.Tactic.Matrix.permOfSwaps` makes the product of a list of transpositions. An elimination with row swaps needs the sign of this product for the sign of the determinant.

**Lemma.** Let $l$ be a list of $k$ pairs $(a, b)$ of indices with $a \ne b$ in each pair. Then the product of the transpositions $\mathrm{swap}(a, b)$ of $l$ has the sign $(-1)^k$.

*Proof.* By induction on $l$. The empty product is the identity, with sign $1 = (-1)^0$. The sign is multiplicative (`Equiv.Perm.sign_mul`), and a transposition of two distinct entries has sign $-1$ (`Equiv.Perm.sign_swap`). So each new pair multiplies the sign by $-1$. $\square$

This is `Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps`, with the sign cast to a ring. Section 10 of this chapter describes the certificates that apply it.

#### The frontends

| Lean name | Statement |
|---|---|
| `norm_matmul` | rewrites a product of literals to the literal of the product |
| `norm_det` | rewrites `Matrix.det A` for a square literal $A$ over a commutative ring |
| `norm_charpoly` | rewrites `Matrix.charpoly A` for a literal over a ring that embeds in `ℚ` |
| `norm_rank` | rewrites `Matrix.rank A` for a literal with no variables over a domain |

The simproc `norm_matmul` computes the entries with `norm_num` when it can. It is not in the default `simp` set, and it must be used with `simp only [norm_matmul]`. Some `simp` lemmas about nested vectors also rewrite a product, and they compete with the simproc.

```lean
example : !![1, 2; 3, 4] * !![0, 1; 1, 0] = !![2, 1; 4, 3] := by
  simp only [norm_matmul]
```

The tactic `eval_det` is `simp only [norm_det]`. The simproc first tries an echelon decomposition, which needs entries with no variables. If this fails, it uses a division-free algorithm that works with variables, and the result is a polynomial in the entries. A call of `ring` then often closes the goal.

```lean
example : Matrix.det (R := ℤ) !![1, 2; 3, 4] = -2 := by
  eval_det

example {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  eval_det
  ring
```

The tactic `eval_charpoly` reduces the matrix to Hessenberg form, a form with zeros below the first subdiagonal. The reduction divides by pivots, so it works over `ℚ`. For a ring $R$ with an injective map $R \to \mathbb{Q}$, such as `ℤ`, the tactic computes over `ℚ` and pulls the result back along this map. The result is in the normal form of `ring_nf`.

```lean
example : Matrix.charpoly (R := ℤ) !![1, 2; 3, 4] = X ^ 2 - 5 * X - 2 := by
  eval_charpoly
```

The tactic `eval_rank` uses the elimination of Bareiss, which needs no division, and counts the pivots. The entries must have no variables, and the ring must be a domain. The tactics `eval_charpoly` and `eval_rank` skip a term that they cannot evaluate. The option `set_option trace.Tactic.evalRank true` shows these terms.

#### Simprocs for other finite objects

A square matrix $M$ is indecomposable when no reordering of the indices puts it in block triangular form with two nonempty blocks. This is the case exactly when the directed graph with an edge $i \to j$ for each entry $M_{ij} \ne 0$ is strongly connected.

**Definition (Indecomposability simproc).** The simproc `Matrix.reduceIsIndecomposable` rewrites `M.IsIndecomposable` to `True` or `False` for a literal $M$ whose entries have a decidable equality. Section 10 of this chapter proves the facts behind its certificates.

| Lean name | Statement |
|---|---|
| `Mathlib.Tactic.Matrix.IsIndecomposable.isIndecomposable_of_spansFrom` | if a list of edges reaches each vertex from a root, and a list of reverse edges does too, then $M$ is indecomposable |
| `Mathlib.Tactic.Matrix.IsIndecomposable.not_isIndecomposable_of_isClosed` | if a set of vertices with at least one vertex inside and one outside has no edge out, then $M$ is not indecomposable |
| `Mathlib.Tactic.Matrix.IsIndecomposable.packRows` | the graph of a literal as the bits of one natural number |

The simproc runs two searches by breadth from vertex $0$, one forward and one backward. If both reach each vertex, the two search trees are the certificate. If not, a set of vertices with no edge out is the certificate of the other answer: the set that the forward search reaches, or the complement of the set that the backward search reaches. The graph is stored as the bits of one number, with the entry $(i, j)$ at bit $i n + j$, because the kernel reads one number faster than a literal entry by entry.

The simproc `Mathlib.Tactic.FinVec.vecPerm` computes a vector composed with a permutation. For example `simp [vecPerm, Equiv.swap_apply_def]` proves `![a, b, c] ∘ Equiv.swap 0 1 = ![b, a, c]`. The values of the permutation at each index must simplify by `dsimp`.

The simprocs `Finset.Icc_ofNat_ofNat`, `Finset.Ico_ofNat_ofNat`, `Finset.Ioc_ofNat_ofNat`, `Finset.Ioo_ofNat_ofNat`, `Finset.Iic_ofNat` and `Finset.Iio_ofNat` compute the interval of two numerals in `ℕ` or `ℤ` as an explicit finite set. So `simp [Finset.Icc_ofNat_ofNat]` proves `Finset.Icc 2 5 = {2, 3, 4, 5}`. They are not in the default set, because a goal such as `Finset.Iic (2 ^ 1024)` would make `simp` build a set that is too large.

#### Common errors

1. `simp [norm_matmul]` gives a term with nested vectors and no literal. The default `simp` lemmas about vectors rewrite the product first. Use `simp only [norm_matmul]`.
2. `eval_rank` leaves the goal unchanged on a matrix with a variable entry. The elimination needs entries that it can compare with $0$. Substitute the values first, or split on the cases where the variable is $0$.
3. `simp [Finset.Icc_ofNat_ofNat]` fails with the limit of recursion on an interval with more than about 250 elements. Split the interval, or use `decide` for the statement that needs it.

### Exercises

1. (A) Prove `!![1, 1; 0, 1] * !![1, 1; 0, 1] = !![1, 2; 0, 1]` with `simp only [norm_matmul]`.
2. (A) Prove `Matrix.det (R := ℤ) !![2, 1, 0; 1, 2, 1; 0, 1, 2] = 4` with `eval_det`.
3. (B) Compute the characteristic polynomial of `!![0, 1; -1, 0]` over `ℤ` with `eval_charpoly`, and check by hand that its value at the matrix is $0$.
4. (B) Show that `!![0, 1; 0, 0]` is not indecomposable. Give the closed set of vertices that the simproc finds.
5. (B) Prove `Finset.Icc 3 7 = {3, 4, 5, 6, 7}` in `ℕ` with `simp`, and name the simproc.
6. (C) Prove `Mathlib.Tactic.Matrix.intCast_sign_permOfSwaps` by induction on the list, with the fact that a transposition of two distinct entries has sign $-1$.

### Reference

<?reference?>
