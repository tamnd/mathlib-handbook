---
title: Exceptional Coxeter matrices and reindexing
kind: theory
modules:
  - Mathlib.GroupTheory.Coxeter.Matrix
  - Mathlib.GroupTheory.Coxeter.Basic
explains:
  E3: []
  E2: [CoxeterMatrix.E₆, CoxeterMatrix.E₇, CoxeterMatrix.E₈, CoxeterMatrix.F₄, CoxeterMatrix.H₃, CoxeterMatrix.H₄, CoxeterMatrix.reindex]
  E1: auto
lower:
  CoxeterMatrix.E₆: "an explicit 6 by 6 Coxeter matrix; the text gives its diagram and the determinant of its form"
  CoxeterMatrix.E₇: "an explicit 7 by 7 Coxeter matrix, the matrix CoxeterMatrix.E₆ with one more vertex at the end of the long arm"
  CoxeterMatrix.E₈: "an explicit 8 by 8 Coxeter matrix, the matrix CoxeterMatrix.E₇ with one more vertex at the end of the long arm"
  CoxeterMatrix.F₄: "an explicit 4 by 4 Coxeter matrix with the labels 3, 4, 3 on a path"
  CoxeterMatrix.H₃: "an explicit 3 by 3 Coxeter matrix with the labels 3, 5 on a path"
  CoxeterMatrix.H₄: "an explicit 4 by 4 Coxeter matrix with the labels 3, 3, 5 on a path"
  CoxeterMatrix.reindex: "the change of index set of a Coxeter matrix along a bijection, with the group isomorphism CoxeterMatrix.reindexGroupEquiv"
families: []
requires: [V05.C10, V07.C04, V07.C06, V08.C05, V29.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Exceptional Coxeter matrices and reindexing

### Overview

Section 1 defined a Coxeter matrix $M = (m_{ij})$ on an index set $B$ and its Coxeter group $W$, and treated the families $A_n$, $B_n$ and $I_2(m)$ and the matrix $G_2$. This section treats the six other named matrices of the library: $E_6$, $E_7$, $E_8$, $F_4$, $H_3$ and $H_4$. Together with $A_n$, $B_n$, $D_n$, $G_2$ and the dihedral matrices, they are, up to a change of index set, the Coxeter matrices with a finite irreducible Coxeter group. The library states this in a comment and does not prove it.

A Coxeter matrix depends on a labelling of the generators, and the same group can come from many labellings. So the section also treats reindexing: a bijection $e \colon B \to B'$ moves a Coxeter matrix on $B$ to one on $B'$, and the two Coxeter groups are isomorphic by an isomorphism that sends simple reflections to simple reflections.

The tool for finiteness is the bilinear form of a Coxeter matrix. The section computes its determinant for the exceptional matrices along paths in the Coxeter diagram, and compares the simply laced cases with the Cartan matrices `CartanMatrix.E n` of Volume 7.

### Definitions

**Definition (Reindexing).** Let $M$ be a Coxeter matrix on $B$ and $e \colon B \to B'$ a bijection. The *reindexed matrix* $M^e$ on $B'$ has the entries $m^e_{ij} = m_{e^{-1}(i)\, e^{-1}(j)}$.

**Definition (Coxeter diagram).** The *diagram* of a Coxeter matrix $M$ on a finite set $B$ is the graph with vertex set $B$ and an edge between $i \neq j$ when $m_{ij} \neq 2$. An edge carries the label $m_{ij}$ when $m_{ij} \geq 4$ or $m_{ij} = 0$, and no label when $m_{ij} = 3$.

**Definition (Bilinear form).** The *bilinear form* of a Coxeter matrix $M$ on a finite set $B$ is the symmetric form on $\mathbb{R}^B$ with $b_M(e_i, e_j) = -\cos(\pi / m_{ij})$, where the value for $m_{ij} = 0$ is $-1$. Its matrix $2 b_M$ has $2$ on the diagonal, $0$ for $m_{ij} = 2$, $-1$ for $m_{ij} = 3$, $-\sqrt{2}$ for $m_{ij} = 4$, $-c$ with $c = 2\cos(\pi/5) = (1 + \sqrt{5})/2$ for $m_{ij} = 5$, and $-\sqrt{3}$ for $m_{ij} = 6$.

**Definition (The exceptional matrices).** Write the index set $\{1, \ldots, n\}$; in Mathlib it is `Fin n`, and index $i$ is `i - 1`. Each matrix has $m_{ii} = 1$, the entries listed below in both orders, and $m_{ij} = 2$ for the other pairs.

* $E_6$: $m_{13} = m_{24} = m_{34} = m_{45} = m_{56} = 3$.
* $E_7$: the entries of $E_6$ and $m_{67} = 3$.
* $E_8$: the entries of $E_7$ and $m_{78} = 3$.
* $F_4$: $m_{12} = 3$, $m_{23} = 4$, $m_{34} = 3$.
* $H_3$: $m_{12} = 3$, $m_{23} = 5$.
* $H_4$: $m_{12} = 3$, $m_{23} = 3$, $m_{34} = 5$.

So the diagram of $E_n$ is the path $1, 3, 4, 5, \ldots, n$ with the vertex $2$ joined to $4$. The diagrams of $F_4$, $H_3$ and $H_4$ are paths, with the label $4$ on the middle edge of $F_4$ and the label $5$ on the last edge of $H_3$ and $H_4$.

### Theorems and proofs

**Proposition (Reindexing gives a Coxeter matrix).** $M^e$ is a Coxeter matrix on $B'$, and $(M^e)^{e^{-1}} = M$.

*Proof.* $m^e_{ji} = m_{e^{-1}(j)\, e^{-1}(i)} = m^e_{ij}$ by the symmetry of $M$, and $m^e_{ii} = m_{e^{-1}(i)\, e^{-1}(i)} = 1$. For $i \neq j$, $e^{-1}(i) \neq e^{-1}(j)$ because $e^{-1}$ is injective, so $m^e_{ij} \neq 1$. The last claim is the computation $m_{e(e^{-1}(i))\, e(e^{-1}(j))} = m_{ij}$. $\square$

::: mathlib
`CoxeterMatrix.reindex` · `Mathlib.GroupTheory.Coxeter.Matrix`

For `e : B ≃ B'` and `M : CoxeterMatrix B`, `M.reindex e : CoxeterMatrix B'` has the underlying matrix `Matrix.reindex e e M`. The formula of the definition is `CoxeterMatrix.reindex_apply : M.reindex e i i' = M (e.symm i) (e.symm i')`, which holds by `rfl`.

<?decl CoxeterMatrix.reindex?>
:::

**Proposition (Reindexing preserves the group).** There is a group isomorphism $W(M^e) \to W(M)$ that maps the simple reflection $s_i$ of $M^e$ to the simple reflection $s_{e^{-1}(i)}$ of $M$.

*Proof.* The bijection $e$ gives an isomorphism of free groups $F(B) \to F(B')$ with $i \mapsto e(i)$. It maps the relator $(i j)^{m_{ij}}$ of $M$ to $(e(i)\, e(j))^{m_{ij}}$, and $m_{ij} = m^e_{e(i)\, e(j)}$, so it maps the set of relators of $M$ onto the set of relators of $M^e$. So it maps the normal closure onto the normal closure, and it induces an isomorphism of the quotients by Volume 5, Chapter 10. Its inverse is the map of the statement. $\square$

::: mathlib
`CoxeterMatrix.reindexGroupEquiv` · `Mathlib.GroupTheory.Coxeter.Basic`

`M.reindexGroupEquiv e : (M.reindex e).Group ≃* M.Group` is the isomorphism of the proposition. The step on relators is `CoxeterMatrix.reindex_relationsSet`, with the free group map `FreeGroup.freeGroupCongr e`, and the values on generators are `CoxeterMatrix.reindexGroupEquiv_apply_simple` and `CoxeterMatrix.reindexGroupEquiv_symm_apply_simple`.

<?decl CoxeterMatrix.reindexGroupEquiv?>
:::

**Corollary (Reindexing a Coxeter system).** If $(W, s)$ is a Coxeter system for $M$, then $W$ with the generators $s'_i = s_{e^{-1}(i)}$ is a Coxeter system for $M^e$. In particular, the length function and the set of reflections do not change.

*Proof.* Compose the isomorphism $W \cong W(M)$ of the system with the inverse of the isomorphism of the proposition. The set $\{s'_i\}$ equals the set $\{s_i\}$, so lengths and reflections, which Section 1 defines from this set, are the same. $\square$

The corollary is `CoxeterSystem.reindex` with `CoxeterSystem.reindex_simple : (cs.reindex e).simple i' = cs.simple (e.symm i')`. A group isomorphism $W \cong W'$ moves a Coxeter system from $W$ to $W'$ by `CoxeterSystem.map`.

**Lemma (Determinant at a leaf).** Let $A$ be a symmetric $n \times n$ matrix with $n \geq 2$ whose last row is $(0, \ldots, 0, -c, 2)$. Let $A'$ be $A$ without its last row and column, and $A''$ be $A$ without its last two rows and columns. Then $\det A = 2 \det A' - c^2 \det A''$.

*Proof.* Expand $\det A$ along the last row, as in Volume 7, Chapter 4. The entry $2$ gives $2 \det A'$, and the entry $-c$ in column $n - 1$ gives $(-1)^{2n - 1}(-c) \det N = c \det N$, where $N$ is $A$ without row $n$ and column $n - 1$. The last column of $N$ is $(0, \ldots, 0, -c)^{T}$ by symmetry, and its expansion along that column gives $\det N = -c \det A''$. So $\det A = 2 \det A' - c^2 \det A''$. $\square$

In a Coxeter diagram, the lemma applies to a vertex $n$ with exactly one neighbour $n - 1$, and $c^2$ is $1$, $2$, $c^2 = c + 1$ or $3$ for the labels $3$, $4$, $5$ and $6$.

**Theorem (Determinants of the exceptional forms).** The matrices $2 b_M$ have the determinants $3$, $2$, $1$ for $E_6$, $E_7$, $E_8$, the determinant $1$ for $F_4$ and $G_2$, $3 - \sqrt{5}$ for $H_3$ and $(7 - 3\sqrt{5})/2$ for $H_4$. In the order $1, \ldots, n$ of the indices, all leading principal minors are positive.

*Proof.* Let $D_k$ be the leading principal minor of size $k$. For $E_n$, the first $k$ vertices form for $k = 1, 2, 3$ a point, two points and a path of $2$ vertices with a point, so $D_1 = 2$, $D_2 = 4$, $D_3 = 6$. For $k = 4$ they form the path $1, 3, 4, 2$, and the lemma along a path gives $D_4 = 5$. For $k \geq 5$, the vertex $k$ is a leaf on $k - 1$, so $D_k = 2 D_{k-1} - D_{k-2}$, which gives $4, 3, 2, 1$ for $k = 5, 6, 7, 8$. For the paths, the lemma gives $2, 3, 2, 1$ for $F_4$, $2, 3, 6 - 2c^2 = 4 - 2c = 3 - \sqrt{5}$ for $H_3$, and $2, 3, 4, 8 - 3c^2 = 5 - 3c = (7 - 3\sqrt{5})/2$ for $H_4$, and $G_2$ has $D_2 = 4 - 3 = 1$. All these numbers are positive, since $3\sqrt{5} < 7$. $\square$

By Sylvester's criterion, a real symmetric matrix with positive leading principal minors is positive definite, so the forms of the seven exceptional matrices are positive definite. A classical theorem, which the library does not have, states that the Coxeter group of $M$ is finite if and only if $b_M$ is positive definite. The orders are $51840$, $2903040$ and $696729600$ for $E_6$, $E_7$ and $E_8$, $1152$ for $F_4$, $120$ for $H_3$ and $14400$ for $H_4$.

For a matrix with entries in $\{2, 3\}$ off the diagonal, $2 b_M$ is an integer matrix, the Cartan matrix of the same diagram. For $E_n$ the vertices of Mathlib have the same labels in both files, so $2 b_{E_n}$ is `CartanMatrix.E n` entry by entry, and `CartanMatrix.E_det` of Volume 7 gives $\det = 9 - n$ for all $n \geq 3$. The recursion of the proof is `CartanMatrix.det_E_add_two`.

### Examples

**Example (Reindexing a path).** Let $M = A_3$ on $\{1, 2, 3\}$, with $m_{12} = m_{23} = 3$ and $m_{13} = 2$, and let $e$ exchange $1$ and $2$. Then $m^e_{12} = m_{21} = 3$, $m^e_{13} = m_{23} = 3$ and $m^e_{23} = m_{13} = 2$, so the diagram of $M^e$ is the path $2, 1, 3$. Both groups are isomorphic to the symmetric group on $4$ letters, and the isomorphism of the proposition exchanges $s_1$ and $s_2$.

**Example (D3 is A3).** In Mathlib, `CoxeterMatrix.D 3` has the diagram $2, 1, 3$: the vertex $1$ is joined to $2$ and to $3$. The matrix of the last example is this one, so `(CoxeterMatrix.D 3).reindex e = CoxeterMatrix.A 3` for the exchange $e$ of the first two indices, and the two Coxeter groups are isomorphic by `CoxeterMatrix.reindexGroupEquiv`.

**Example (A symmetry of E6).** The diagram of $E_6$ has the symmetry $e$ that exchanges $1$ and $6$, exchanges $3$ and $5$, and fixes $2$ and $4$. Then $E_6^{e} = E_6$, for example $m^e_{13} = m_{65} = 3$ and $m^e_{24} = m_{24} = 3$. So the proposition gives an automorphism of $W(E_6)$ that permutes the simple reflections.

**Counterexample (A triangle).** Let $m_{12} = m_{13} = m_{23} = 3$. Then $2 b_M$ has rows $(2, -1, -1)$, $(-1, 2, -1)$, $(-1, -1, 2)$, whose sum is $0$, so $\det(2 b_M) = 0$ and the form is not positive definite. The group is infinite: it is the group of the reflections in the sides of an equilateral triangle, which tile the plane.

**Counterexample (Beyond E8).** Mathlib has `CartanMatrix.E n` for all $n$, while `CoxeterMatrix.E₈` is the last matrix of the series. The recursion gives $\det = 0$ for $n = 9$ and $\det = -1$ for $n = 10$, so the forms are not positive definite, and these Coxeter groups are infinite.

### The library around it

::: mathlib
`CoxeterMatrix.E₈` · `Mathlib.GroupTheory.Coxeter.Matrix`

`CoxeterMatrix.E₆`, `CoxeterMatrix.E₇` and `CoxeterMatrix.E₈` are Coxeter matrices on `Fin 6`, `Fin 7` and `Fin 8`, each given by an explicit `!![...]` matrix. The vertex `1` of `Fin n`, the vertex $2$ of the text, is joined to the vertex `3`, as in the plates of Bourbaki.

<?decl CoxeterMatrix.E₈?>
:::

::: mathlib
`CoxeterMatrix.H₄` · `Mathlib.GroupTheory.Coxeter.Matrix`

`CoxeterMatrix.F₄`, `CoxeterMatrix.H₃` and `CoxeterMatrix.H₄` are the path matrices on `Fin 4`, `Fin 3` and `Fin 4` with the labels $3, 4, 3$, then $3, 5$, then $3, 3, 5$. Their Coxeter groups come from `CoxeterMatrix.Group`, as for every Coxeter matrix.

<?decl CoxeterMatrix.H₄?>
:::

The index has no declaration for the bilinear form $b_M$, for its relation with finiteness, or for the orders of the groups. The comment of `Mathlib.GroupTheory.Coxeter.Matrix` states the classification and says that the file does not prove it. On the side of Cartan matrices, `CartanMatrix.E`, `CartanMatrix.E_det`, `CartanMatrix.F₄_det` and `CartanMatrix.G₂_det` of Volume 7 give the determinants of the crystallographic cases, and `Matrix.IsFiniteCartan.det_pos` states that a finite Cartan matrix has a positive determinant. The non crystallographic matrices $H_3$, $H_4$ and $I_2(m)$ for $m \neq 2, 3, 4, 6$ have no Cartan matrix, because $2\cos(\pi/m)$ is not the square root of an integer.

Common errors of a learner: The first error is to read the indices of `CoxeterMatrix.E₆` as in the text; `Fin 6` starts at `0`, so $m_{13}$ of the text is `CoxeterMatrix.E₆ 0 2`. The second error is to write `M.reindex e` with the entries `M (e i) (e i')`; the formula `CoxeterMatrix.reindex_apply` uses `e.symm`. The third error is to expect `CoxeterMatrix.reindex` to change the group; it changes only the labels, and `CoxeterMatrix.reindexGroupEquiv` is the isomorphism. The fourth error is to forget that an entry `0` stands for $\infty$, so its form entry is $-1$.

### Exercises

1. (A) Write the $6 \times 6$ matrix of $E_6$ and draw its diagram. Check that it is symmetric and that no entry off the diagonal is $1$.
2. (A) Compute $\det(2 b_M)$ for $H_3$ with the rule $c^2 = c + 1$, and check that it is $3 - \sqrt{5}$.
3. (B) Use the lemma to show that $\det(2 b_M) = n + 1$ for $A_n$.
4. (B) Show that the reversal $i \mapsto 5 - i$ of $\{1, 2, 3, 4\}$ satisfies $F_4^{e} = F_4$, and find the automorphism of $W(F_4)$ that it gives.
5. (B) Let $e$ be a permutation of $B$ with $M^e = M$. Show that the isomorphism of the proposition is an automorphism of $W$ that maps the set of simple reflections onto itself, and that it preserves the length.
6. (B) Show that the path matrix on $\{1, 2, 3\}$ with $m_{12} = 3$ and $m_{23} = 6$ has $\det(2 b_M) = 0$. What does this say about its Coxeter group?
7. (C) Show that $\det(2 b_M) = 4$ for the matrix `CoxeterMatrix.D n` with $n \geq 4$. Hint: apply the lemma at the end of the long path.

### Notes and history

The finite irreducible Coxeter groups are the groups $A_n$, $B_n$, $D_n$, $E_6$, $E_7$, $E_8$, $F_4$, $H_3$, $H_4$ and $I_2(m)$, and the classification goes through the positive definiteness of $b_M$. Proofs are in Bourbaki, *Lie groups and Lie algebras*, Chapters 4 to 6, and in Humphreys, *Reflection groups and Coxeter groups*. The groups $H_3$ and $H_4$ are the symmetry groups of the regular icosahedron and of the regular $600$-cell, and they are not Weyl groups.

The Mathlib file `Coxeter.Matrix` (under `Mathlib.GroupTheory`) is by Newell Jensen and Mitchell Lee, and `Coxeter.Basic` is by Newell Jensen, Mitchell Lee and Óscar Álvarez, read from their headers.

### Reference

<?reference?>
