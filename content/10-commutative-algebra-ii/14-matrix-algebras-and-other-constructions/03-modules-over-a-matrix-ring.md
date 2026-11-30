---
title: Modules over a matrix ring
kind: theory
modules:
  - Mathlib.RingTheory.Morita.Matrix
explains:
  E3: [ModuleCat.matrixEquivalence]
  E2: [ModuleCat.toMatrixModCat, MatrixModCat.toModuleCat]
  E1: auto
lower:
  ModuleCat.toMatrixModCat: "one of the two functors of the equivalence ModuleCat.matrixEquivalence; its content is the action of matrices on column vectors"
  MatrixModCat.toModuleCat: "one of the two functors of the equivalence ModuleCat.matrixEquivalence; its content is the corner of a module cut out by a diagonal matrix unit"
families: []
requires: [V08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Modules over a matrix ring

### Overview

Let $R$ be a ring, not necessarily commutative, and let $\iota$ be a nonempty finite set. Section 1 states that the categories of $R$-modules and of $M_\iota(R)$-modules are equivalent. This section proves that theorem in full. It is the first and most important case of Morita equivalence, and it explains why the module theory of $M_n(R)$ is the module theory of $R$.

The equivalence has two functors. The first sends an $R$-module $M$ to the module $M^\iota$ of column vectors, on which matrices act by the usual product. The second sends an $M_\iota(R)$-module $N$ to its corner $E_{ii}N$, where $E_{ii}$ is a diagonal matrix unit. The proof only uses the multiplication rule of the matrix units, $E_{ij}E_{kl} = E_{il}$ if $j = k$ and $0$ otherwise, together with $\sum_j E_{jj} = 1$. These rules let one move each entry of a vector into the corner and back.

Throughout, modules are left modules, and $E_{ij} \in M_\iota(R)$ is the matrix with $1$ in position $(i, j)$ and $0$ elsewhere.

### Definitions

**Definition (Column vectors).** Let $M$ be an $R$-module. The $M_\iota(R)$-module $M^\iota$ is the set of families $v = (v_j)_{j \in \iota}$ of elements of $M$, with the action $(Av)_k = \sum_j A_{kj}v_j$. An $R$-linear map $f : M \to M'$ gives the map $f^\iota : M^\iota \to M'^\iota$ that applies $f$ to each entry.

The action is a module structure because the product of matrices is associative and distributes over sums. The map $f^\iota$ is $M_\iota(R)$-linear, since $f(\sum_j A_{kj}v_j) = \sum_j A_{kj}f(v_j)$. This gives a functor from $R$-modules to $M_\iota(R)$-modules.

**Definition (Corner of a module).** Let $N$ be an $M_\iota(R)$-module and $i \in \iota$. The corner $E_{ii}N$ is the set of elements $E_{ii}y$ with $y \in N$. An element $r \in R$ acts on $E_{ii}N$ by the scalar matrix $r \cdot 1$, the diagonal matrix with all diagonal entries $r$.

The corner is stable under this action. The scalar matrix $r \cdot 1$ commutes with $E_{ii}$, since both are diagonal and $E_{ii}$ has entries $0$ and $1$. So $(r \cdot 1)E_{ii}y = E_{ii}((r \cdot 1)y)$. An $M_\iota(R)$-linear map $g : N \to N'$ sends $E_{ii}y$ to $E_{ii}g(y)$. So it restricts to an $R$-linear map $E_{ii}N \to E_{ii}N'$, and the corner is a functor from $M_\iota(R)$-modules to $R$-modules.

The two functors are `ModuleCat.toMatrixModCat R ι` and `MatrixModCat.toModuleCat R i`. The module structure on column vectors is `Matrix.Module.matrixModule`, the entrywise map is `LinearMap.mapMatrixModule`, and the corner is the submodule `MatrixModCat.toModuleCatObj R N i`. In Mathlib the matrix unit $E_{ij}$ is `Matrix.single i j 1`.

### Theorems and proofs

#### The rules for matrix units

**Lemma.** For $i, j, k, l \in \iota$, $E_{ij}E_{kl} = E_{il}$ if $j = k$, and $E_{ij}E_{kl} = 0$ if $j \ne k$. Also $\sum_{j \in \iota} E_{jj} = 1$.

*Proof.* The entry of $E_{ij}E_{kl}$ at $(a, b)$ is $\sum_c (E_{ij})_{ac}(E_{kl})_{cb}$. A term is nonzero only if $a = i$, $c = j = k$ and $b = l$, and then it is $1$. The sum of the diagonal units has $1$ on the diagonal and $0$ elsewhere. $\square$

In Mathlib these are `Matrix.single_mul_single_same` and `Matrix.sum_single_one`.

**Lemma.** Let $N$ be an $M_\iota(R)$-module and $i, j \in \iota$. Then $E_{ij}y \in E_{ii}N$ for each $y \in N$, and $E_{jj}x = E_{ji}E_{ij}x$ for each $x \in N$.

*Proof.* By the first lemma, $E_{ij} = E_{ii}E_{ij}$, so $E_{ij}y = E_{ii}(E_{ij}y)$. Also $E_{ji}E_{ij} = E_{jj}$. $\square$

#### The equivalence

**Theorem (Morita equivalence for matrix rings).** Let $R$ be a ring, $\iota$ a finite set and $i \in \iota$. The functors $M \mapsto M^\iota$ and $N \mapsto E_{ii}N$ are inverse equivalences between the category of $R$-modules and the category of $M_\iota(R)$-modules.

::: mathlib
`ModuleCat.matrixEquivalence` · `Mathlib.RingTheory.Morita.Matrix`

`ModuleCat.matrixEquivalence R i : ModuleCat R ≌ ModuleCat (Matrix ι ι R)` has the functor `ModuleCat.toMatrixModCat R ι` and the inverse `MatrixModCat.toModuleCat R i`. The natural isomorphisms are `MatrixModCat.unitIso` and `MatrixModCat.counitIso`. The choice of $i$ is part of the data, and this is why `IsMoritaEquivalent.matrix` of Section 1 asks for `Nonempty ι`.

<?decl ModuleCat.matrixEquivalence?>
:::

*Proof.* There are two natural isomorphisms to construct.

Step 1: $E_{ii}(M^\iota) \cong M$ for an $R$-module $M$. The matrix $E_{ii}$ sends a vector $v$ to the vector with $v_i$ in position $i$ and $0$ elsewhere. So $E_{ii}(M^\iota)$ is the set of vectors that vanish outside position $i$. The map $\alpha : E_{ii}(M^\iota) \to M$, $v \mapsto \sum_j v_j = v_i$, is a bijection, with inverse $x \mapsto e_i(x)$, the vector with $x$ in position $i$. It is $R$-linear, since the scalar matrix $r \cdot 1$ multiplies each entry by $r$. For an $R$-linear map $f : M \to M'$, both ways around the square send $e_i(x)$ to $f(x)$. So $\alpha$ is natural in $M$.

Step 2: $(E_{ii}N)^\iota \cong N$ for an $M_\iota(R)$-module $N$. Define
$$\beta : N \to (E_{ii}N)^\iota, \quad \beta(y) = (E_{ij}y)_{j \in \iota},$$
which lands in $(E_{ii}N)^\iota$ by the second lemma. Define $\gamma : (E_{ii}N)^\iota \to N$ by $\gamma(x) = \sum_j E_{ji}x_j$. Then
$$\gamma(\beta(y)) = \sum_j E_{ji}E_{ij}y = \sum_j E_{jj}y = y.$$
For the other composite, let $x_j = E_{ii}z_j$. Then $E_{ik}E_{ji}x_j = 0$ for $j \ne k$, and $E_{ik}E_{ki}x_k = E_{ii}x_k = x_k$. So $\beta(\gamma(x))_k = \sum_j E_{ik}E_{ji}x_j = x_k$. Thus $\beta$ is a bijection.

It remains to see that $\beta$ is $M_\iota(R)$-linear. It is additive. Since both sides are additive in the matrix and the matrices $(r \cdot 1)E_{kl}$ span $M_\iota(R)$, it is enough to check the matrices $A = (r \cdot 1)E_{kl}$. The entry $j$ of $\beta(Ay)$ is $E_{ij}(r \cdot 1)E_{kl}y$. This is $0$ if $j \ne k$, and $(r \cdot 1)E_{il}y$ if $j = k$, because $r \cdot 1$ commutes with each $E_{ab}$. The entry $j$ of $A\beta(y)$ is $\sum_m A_{jm}\beta(y)_m$, where $A_{jm}$ acts through the scalar matrix. This is $0$ if $j \ne k$, and $(r \cdot 1)E_{il}y$ if $j = k$. So the two agree.

Naturality of $\beta$ is clear: an $M_\iota(R)$-linear $g$ satisfies $g(E_{ij}y) = E_{ij}g(y)$. The two natural isomorphisms show that the functors are inverse equivalences. $\square$

#### Consequences

An equivalence of categories preserves each notion that is defined by objects and maps alone. So the following hold for $R$ and $M_\iota(R)$, with $\iota$ nonempty.

1. A module is simple, projective, injective, finitely generated, Noetherian or Artinian over $R$ if and only if its image is so over $M_\iota(R)$. Each of these properties has a definition through maps, for example a module is finitely generated if and only if it is not the union of a directed family of proper submodules.
2. The lattice of submodules of $M$ is isomorphic to the lattice of submodules of $M^\iota$, through $L \mapsto L^\iota$. A submodule is the same as an isomorphism class of monomorphisms into $M$.
3. The free module $R$ goes to the module $R^\iota$ of column vectors, and $M_\iota(R) \cong (R^\iota)^\iota$ as a module over itself, by its columns. So $R^\iota$ is a projective generator of the $M_\iota(R)$-modules.

### Examples

**Example (The ring itself).** Take $M = R$ and $\iota = \{1, 2\}$. The functor gives $R^2$, the column vectors of length two, with $M_2(R)$ acting by the matrix product. The corner $E_{11}R^2$ is the set of vectors $(a, 0)$, and the map $(a, 0) \mapsto a$ recovers $R$.

**Example (A column ideal).** Take $N = M_2(R)$ as a module over itself. The corner $E_{11}M_2(R)$ is the set of matrices with zero second row. As an $R$-module through scalar matrices, it is $R^2$, one copy of $R$ for each column. So the inverse functor sends the free module of rank one over $M_2(R)$ to the free module of rank two over $R$. The first functor sends $R^2$ back to $(R^2)^2$, the pairs of rows, which is $M_2(R)$ again.

**Example (Matrices over a field).** Let $K$ be a field and $n \ge 1$. Each $K$-module is a direct sum of copies of $K$. The functor preserves direct sums, so each $M_n(K)$-module is a direct sum of copies of $K^n$. In particular $K^n$ is the only simple $M_n(K)$-module up to isomorphism, and $M_n(K) \cong (K^n)^n$ is semisimple. This is the base case of the Wedderburn theorem.

**Example (Left ideals).** The left module $M_n(R)$ is the image of the $R$-module $R^n$: a family $(v_j)_j$ of vectors $v_j \in R^n$ is the matrix with row $j$ equal to $v_j$, and $(Av)_k = \sum_j A_{kj}v_j$ is the row $k$ of the product. So by consequence 2 the left ideals of $M_n(R)$ correspond to the $R$-submodules $L \subseteq R^n$, through $L \mapsto$ the set of matrices whose rows all lie in $L$. Two-sided ideals are bimodules and are not covered by this argument.

### The library around it

- `ModuleCat.toMatrixModCat`: the functor $M \mapsto M^\iota$ from `ModuleCat R` to `ModuleCat (Matrix ι ι R)`.
- `MatrixModCat.toModuleCat`: the functor $N \mapsto E_{ii}N$ in the other direction, for a fixed index `i`.
- `MatrixModCat.unitIso` and `MatrixModCat.counitIso`: the two natural isomorphisms of the proof.
- `Matrix.Module.matrixModule`: the module structure of `Matrix ι ι R` on `ι → M`.
- `IsMoritaEquivalent.matrix`: the Morita equivalence of $R$ and $M_\iota(R)$ as a proposition, from Section 1.

The equivalence `ModuleCat.matrixEquivalence` is a term of type `ModuleCat R ≌ ModuleCat (Matrix ι ι R)`, so each result about equivalences of categories in `Mathlib.CategoryTheory` applies to it. The Morita framework of Section 1 asks for an equivalence that is additive and linear over a base ring, and `moritaEquivalenceMatrix` supplies this extra data.

### Exercises

1. (A) Write out $E_{11}$, $E_{12}$, $E_{21}$ and $E_{22}$ in $M_2(R)$, and check the rule $E_{ij}E_{kl} = \delta_{jk}E_{il}$ for four choices of indices.
2. (A) For $N = M_2(R)$, compute $\beta(A)$ for a matrix $A$, and show that $\gamma(\beta(A)) = A$ directly.
3. (B) Show that the corners $E_{11}N$ and $E_{22}N$ are isomorphic $R$-modules, through left multiplication by $E_{21}$. Conclude that the inverse functor does not depend on the choice of $i$ up to isomorphism.
4. (B) Use the equivalence to show that $M_n(R)$ is left Noetherian if $R$ is left Noetherian.
5. (B) Let $R$ be a commutative ring. Show that the centre of $M_n(R)$ is the set of scalar matrices. Use this to show that two commutative rings $R$ and $S$ are isomorphic if $M_n(R) \cong M_n(S)$ as rings, given that the centre of a ring is determined by its module category.
6. (C) Show that the equivalence sends the module $R^\iota$ of $R$ to a module isomorphic to $M_\iota(R)$ itself, and that $M_\iota(R) \cong \operatorname{End}_R(R^\iota)$. Then state the converse direction: each ring of the form $\operatorname{End}_R(P)$ with $P$ a finitely generated projective generator is Morita equivalent to $R$.

### Notes and history

The equivalence for matrix rings is the model case of the Morita theorems. These theorems say that two rings $R$ and $S$ have equivalent module categories if and only if $S \cong \operatorname{End}_R(P)$ for a finitely generated projective generator $P$ of $R$-modules. The matrix ring is the case $P = R^n$. A corner $eSe$ for an idempotent $e$ with $SeS = S$ is the other basic case, and the functor $N \mapsto E_{ii}N$ of this section is the corner functor for $e = E_{ii}$.

The Mathlib file proves the result directly from the matrix units, as in this section, and does not go through the general Morita theorems. The Stacks project gives the same argument at tag 074D.

### Reference

<?reference?>
