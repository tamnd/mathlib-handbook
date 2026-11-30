---
title: "Free modules of a given rank and unimodular vectors"
kind: theory
modules:
  - Mathlib.LinearAlgebra.Dimension.Free
  - Mathlib.LinearAlgebra.Unimodular
explains:
  E2: [Module.finBasisOfFinrankEq, Module.nonempty_linearEquiv_iff_lift_rank_eq, Module.Basis.span_repr_eq_range_applyₗ, Module.Basis.isUnimodular_iff_span_repr_eq_top, Module.Free.isUnimodular_one, Module.IsUnimodular.exists_basis_zero_eq]
  E1: auto
lower:
  Module.finBasisOfFinrankEq: "a basis of Module.finBasis with its index type changed along an equality of natural numbers, a step of bookkeeping with no new mathematics"
  Module.nonempty_linearEquiv_iff_lift_rank_eq: "the classification of free modules by their rank, which follows at once from the fact that a bijection of index sets moves one basis to another"
  Module.Basis.span_repr_eq_range_applyₗ: "a short computation: a functional is fixed by its values on the basis, so its value at a vector is a combination of the coordinates"
  Module.Basis.isUnimodular_iff_span_repr_eq_top: "the coordinate test for unimodular vectors, a direct consequence of Module.Basis.span_repr_eq_range_applyₗ"
  Module.Free.isUnimodular_one: "a fact about the unit of a free algebra with a short proof by a maximal ideal; Mathlib uses it in the study of faithfully flat algebras"
  Module.IsUnimodular.exists_basis_zero_eq: "the completion of a unimodular vector to a basis in rank two, a determinant computation with a matrix of size two"
families: []
requires: [V07.C01, V06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Free modules of a given rank and unimodular vectors

### Overview

A vector space over a field is fixed up to isomorphism by its dimension. Each nonzero vector is the first vector of a basis. Both facts are the start of linear algebra over a field. Over a commutative ring, the first fact stays true for free modules, and this section proves it. The second fact fails. In $\mathbb{Z}^2$ the vector $(2, 0)$ is not zero, but no basis of $\mathbb{Z}^2$ contains it.

The correct condition for the second fact is unimodularity. A vector $v$ is unimodular if a linear functional $f$ has $f(v) = 1$. Each vector of a basis is unimodular, since its coordinate functional takes the value $1$ on it. In a free module, a vector is unimodular if and only if its coordinates generate the unit ideal. In $\mathbb{Z}^n$ this means that the greatest common divisor of the coordinates is $1$. In rank two the converse also holds: each unimodular vector is the first vector of a basis. The proof is a determinant computation.

In higher rank the converse is a deep question. It is true over $\mathbb{Z}$ and over each field, but false over some rings. The Notes give an example.

### Definitions

Let $R$ be a ring and $M$ an $R$-module. Section 5 defines the rank $\operatorname{rank} M$ as a cardinal and the natural number $\operatorname{finrank} M$. When $M$ is free with a basis indexed by $\iota$, the rank is the cardinal of $\iota$ (`Module.Free.rank_eq_card_chooseBasisIndex`). For two modules in different universes, Mathlib compares the ranks after a lift to a common universe with `Cardinal.lift`.

**Definition (Unimodular vector).** Let $R$ be a semiring and $M$ an $R$-module. A vector $v \in M$ is unimodular if some linear map $f : M \to R$ has $f(v) = 1$.

::: mathlib
`Module.IsUnimodular` · `Mathlib.LinearAlgebra.Unimodular`

The predicate `Module.IsUnimodular R v` is the statement `∃ f : M →ₗ[R] R, f v = 1`. The lemma `Module.isUnimodular_iff` unfolds it, and `Module.isUnimodular_of_apply_eq_one` builds it from a functional. Section 4 of this chapter introduces the predicate.

<?decl Module.IsUnimodular?>
:::

Let $b$ be a basis of $M$ indexed by $\iota$. For $v \in M$, the coordinates of $v$ are the elements $b^*_i(v)$ of $R$, with $v = \sum_i b^*_i(v)\, b_i$. Mathlib writes them as `b.repr v`, a function $\iota \to R$ with finite support, and the coordinate functional $b^*_i$ is `b.coord i`. The ideal of the coordinates of $v$ is the ideal of $R$ that the coordinates generate, `Ideal.span (Set.range (b.repr v))`.

The evaluation at $v$ is the map from the dual $\operatorname{Hom}_R(M, R)$ to $R$ that sends $f$ to $f(v)$. Mathlib calls it `LinearMap.applyₗ v`. Its range is the set of all values $f(v)$, and it is an ideal of $R$.

### Theorems and proofs

**Theorem (Free modules are classified by their rank).** Let $R$ be a ring with the strong rank condition, and let $M$ and $M'$ be free $R$-modules. Then $M$ and $M'$ are isomorphic if and only if $\operatorname{rank} M = \operatorname{rank} M'$.

*Proof.* A linear isomorphism sends a basis to a basis, so it keeps the rank. For the converse, choose bases of $M$ and $M'$ indexed by $\iota$ and $\iota'$. The rank of a free module is the cardinal of the index set of each basis, so $\iota$ and $\iota'$ have the same cardinal. A bijection $\iota \to \iota'$ moves the first basis onto the index set of the second, and `Module.Basis.equiv` gives the linear isomorphism that sends each basis vector to its image. $\square$

::: mathlib
`Module.nonempty_linearEquiv_iff_lift_rank_eq` · `Mathlib.LinearAlgebra.Dimension.Free`

The statement is `Nonempty (M ≃ₗ[R] M') ↔ Cardinal.lift (Module.rank R M) = Cardinal.lift (Module.rank R M')`, for free modules over a ring with `StrongRankCondition`. The modules can live in different universes. For the same universe, `Module.nonempty_linearEquiv_iff_rank_eq` states the equality of ranks without the lift.

<?decl Module.nonempty_linearEquiv_iff_lift_rank_eq?>
:::

The strong rank condition makes the rank well defined: two bases of a free module have index sets of the same cardinal. Each nontrivial commutative ring satisfies it, as Section 5 explains. Without a condition of this type, the statement fails. Let $V$ be a vector space over a field $k$ with a basis indexed by $\mathbb{N}$, and let $R$ be the ring of the linear maps $V \to V$. Then $R \cong R^2$ as left $R$-modules, since $V \cong V \oplus V$. So the free modules $R$ and $R^2$ are isomorphic, but their bases have one and two vectors.

**Proposition (A basis indexed by $\{0, \dots, n - 1\}$).** Let $R$ have the strong rank condition, and let $M$ be a finite free $R$-module with $\operatorname{finrank} M = n$. Then $M$ has a basis indexed by $\{0, \dots, n - 1\}$.

*Proof.* Section 5 gives a basis `Module.finBasis R M` indexed by $\{0, \dots, \operatorname{finrank} M - 1\}$. The equality $\operatorname{finrank} M = n$ gives a bijection of this set onto $\{0, \dots, n - 1\}$, and the basis is reindexed along it. $\square$

::: mathlib
`Module.finBasisOfFinrankEq` · `Mathlib.LinearAlgebra.Dimension.Free`

The definition takes the proof `hn : finrank R M = n` and returns a `Basis (Fin n) R M`. It is `(Module.finBasis R M).reindex (finCongr hn)`. Use it when a statement fixes the number $n$, for example $n = 2$, and the proof needs a basis with indices in `Fin n`. The definition `Module.basisUnique` uses it for a module of rank one.

<?decl Module.finBasisOfFinrankEq?>
:::

**Lemma (The ideal of the coordinates).** Let $R$ be a commutative semiring, $b$ a basis of $M$ and $v \in M$. The ideal of the coordinates of $v$ in $b$ is the set of the values $f(v)$, for $f$ in the dual of $M$.

*Proof.* Each coordinate $b^*_i(v)$ is the value at $v$ of the functional $b^*_i$, so the coordinates lie in the set of values. This set is an ideal, as the range of the linear map $f \mapsto f(v)$, so it contains the ideal of the coordinates. For the other inclusion, write $v = \sum_i b^*_i(v)\, b_i$. Then $f(v) = \sum_i b^*_i(v)\, f(b_i)$, a combination of the coordinates with coefficients in $R$. $\square$

::: mathlib
`Module.Basis.span_repr_eq_range_applyₗ` · `Mathlib.LinearAlgebra.Unimodular`

The statement is `Ideal.span (Set.range (b.repr v)) = LinearMap.range (LinearMap.applyₗ v)`. The right side does not depend on $b$, so the ideal of the coordinates of $v$ is the same in all bases.

<?decl Module.Basis.span_repr_eq_range_applyₗ?>
:::

**Proposition (Coordinate test for unimodular vectors).** Let $R$ be a commutative semiring and $b$ a basis of $M$. A vector $v$ is unimodular if and only if its coordinates in $b$ generate the unit ideal of $R$.

*Proof.* The vector $v$ is unimodular if and only if $1$ is a value $f(v)$. By the lemma, the values form the ideal of the coordinates. An ideal contains $1$ if and only if it is the unit ideal. $\square$

::: mathlib
`Module.Basis.isUnimodular_iff_span_repr_eq_top` · `Mathlib.LinearAlgebra.Unimodular`

The statement is `Module.IsUnimodular R v ↔ Ideal.span (Set.range (b.repr v)) = ⊤`. For $R^n$ with the standard basis, the coordinates of $v$ are its entries. So a vector of $R^n$ is unimodular if and only if its entries generate the unit ideal.

<?decl Module.Basis.isUnimodular_iff_span_repr_eq_top?>
:::

Over $\mathbb{Z}$, the ideal of $a_1, \dots, a_n$ is $d \mathbb{Z}$, with $d$ the greatest common divisor. So a vector of $\mathbb{Z}^n$ is unimodular if and only if the greatest common divisor of its entries is $1$. Over a field, the ideal of the entries is the unit ideal if and only if some entry is not zero. So over a field, the unimodular vectors are the nonzero vectors.

**Proposition (The unit of a free algebra is unimodular).** Let $R$ be a commutative ring and $A$ a nontrivial $R$-algebra that is free as an $R$-module. Then $1 \in A$ is unimodular.

*Proof.* Let $b$ be a basis of $A$ and $I$ the ideal of the coordinates of $1$. Suppose that $I \ne R$, and choose a maximal ideal $\mathfrak{m}$ that contains $I$. For each $a \in A$, $a = a \cdot 1 = \sum_i b^*_i(1)\, (a b_i)$. Each coordinate of $a$ is then a combination of the elements $b^*_i(1)$, so it lies in $\mathfrak{m}$. But $A$ is not zero, so $b$ has a vector $b_j$, and its coordinate $b^*_j(b_j) = 1$ is not in $\mathfrak{m}$. This is a contradiction, so $I = R$, and the coordinate test applies. $\square$

::: mathlib
`Module.Free.isUnimodular_one` · `Mathlib.LinearAlgebra.Unimodular`

The statement is `Module.IsUnimodular R (1 : A)`, for `[Module.Free R A]` and `[Nontrivial A]`. The proof uses `Module.Basis.span_repr_one_eq_top`, which states that the coordinates of $1$ generate the unit ideal. That lemma belongs to the study of faithfully flat algebras: a functional $f$ with $f(1) = 1$ splits the map $R \to A$, so $R$ is a direct summand of $A$.

<?decl Module.Free.isUnimodular_one?>
:::

**Theorem (Completion in rank two).** Let $R$ be a commutative ring and $M$ a free $R$-module with $\operatorname{finrank} M = 2$. Each unimodular vector $v$ of $M$ is the first vector of a basis of $M$.

*Proof.* Choose a basis $(b_0, b_1)$ of $M$ and a functional $f$ with $f(v) = 1$. Write $v = v_0 b_0 + v_1 b_1$, so that $v_0 f(b_0) + v_1 f(b_1) = 1$. Let $N$ be the matrix with the columns $(v_0, v_1)$ and $(-f(b_1), f(b_0))$. Then $\det N = v_0 f(b_0) + v_1 f(b_1) = 1$, so $N$ is invertible. The linear map with the matrix $N$ in the basis $b$ is an automorphism of $M$, and it sends $b_0$ to $v$. The image of $b$ under this automorphism is a basis with the first vector $v$. $\square$

::: mathlib
`Module.IsUnimodular.exists_basis_zero_eq` · `Mathlib.LinearAlgebra.Unimodular`

The statement is `∃ e : Basis (Fin 2) R M, e 0 = v`, from the hypotheses `Module.finrank R M = 2` and `Module.IsUnimodular R v`. The proof reindexes the basis `Module.Free.chooseBasis R M` by `Fin 2` with `Fintype.equivFinOfCardEq`, builds the matrix $N$ above, and maps the basis with `Module.Basis.map` along `Matrix.toLinearEquiv b N`.

<?decl Module.IsUnimodular.exists_basis_zero_eq?>
:::

The converse is true in each rank: the first vector $e_0$ of a basis $e$ is unimodular, since $e^*_0(e_0) = 1$. So in rank two, the unimodular vectors are exactly the first vectors of the bases.

### Examples

**Example (A completion in $\mathbb{Z}^2$).** Let $v = (3, 5)$ in $\mathbb{Z}^2$. The greatest common divisor of $3$ and $5$ is $1$, and $2 \cdot 3 - 1 \cdot 5 = 1$. So the functional $f(x, y) = 2x - y$ has $f(v) = 1$, and $v$ is unimodular. With the standard basis, $f(b_0) = 2$ and $f(b_1) = -1$. The proof of the completion gives the matrix
$$N = \begin{pmatrix} 3 & 1 \\ 5 & 2 \end{pmatrix}, \qquad \det N = 6 - 5 = 1.$$
Its columns $(3, 5)$ and $(1, 2)$ form a basis of $\mathbb{Z}^2$ with the first vector $v$. To check it, solve $(x, y) = s (3, 5) + t (1, 2)$: the inverse matrix has integer entries, so $s = 2x - y$ and $t = -5x + 3y$.

**Counterexample (A vector that is not unimodular).** Let $v = (2, 0)$ in $\mathbb{Z}^2$. Each functional has the form $f(x, y) = a x + b y$, so $f(v) = 2a$ is even and never $1$. The coordinates of $v$ generate the ideal $2 \mathbb{Z}$. So $v$ is in no basis of $\mathbb{Z}^2$. Over $\mathbb{Q}$ the same vector is nonzero, so it is unimodular in $\mathbb{Q}^2$, and $(2, 0), (0, 1)$ is a basis.

**Example (Three entries with no common factor).** Let $v = (6, 10, 15)$ in $\mathbb{Z}^3$. No two of the entries are coprime: $\gcd(6, 10) = 2$, $\gcd(6, 15) = 3$ and $\gcd(10, 15) = 5$. But the three entries together have the greatest common divisor $1$, since $6 + 10 - 15 = 1$. So the functional $f(x, y, z) = x + y - z$ has $f(v) = 1$, and $v$ is unimodular. The theorem of this section is for rank two only, but over $\mathbb{Z}$ the vector is still in a basis. One basis is $v$, $(0, 1, 1)$ and $(1, 0, 1)$, since the determinant of these three columns is $6 \cdot 1 + 1 \cdot (10 - 15) = 1$.

**Example (The Gaussian integers).** The ring $\mathbb{Z}[i]$ is a free $\mathbb{Z}$-module with the basis $1, i$. The coordinates of $1$ are $(1, 0)$, and they generate $\mathbb{Z}$. So $1$ is unimodular, and the functional is the real part. The algebra $\mathbb{Z}[i]$ has rank two, so the completion theorem applies to each element $a + b i$ with $\gcd(a, b) = 1$. For example, $2 + 3i$ and $1 + 2i$ form a basis, since $2 \cdot 2 - 3 \cdot 1 = 1$.

**Example (Classification by rank).** The $\mathbb{Z}$-modules $\mathbb{Z}^2$ and $\mathbb{Z}[i]$ are free of rank two, so they are isomorphic. The modules $\mathbb{Z}[X]$ and $\mathbb{Z}^{(\mathbb{N})}$, the sequences with finite support, are free of rank $\aleph_0$, so they are isomorphic too. The map sends $X^k$ to the sequence with $1$ at the place $k$.

### The library around it

The module `Mathlib.LinearAlgebra.Dimension.Free` holds the results on the rank of free modules. Besides the classification above:

- `Module.nonempty_linearEquiv_iff_rank_eq`: the classification by rank for two modules in the same universe.
- `LinearEquiv.ofFinrankEq`: a linear isomorphism between two finite free modules with the same `Module.finrank`.
- `Module.basisUnique`: a basis indexed by a type with one element, for a free module of rank one.
- `Module.Free.rank_eq_card_chooseBasisIndex`: the rank of a free module is the cardinal of the index set of its chosen basis.

The module `Mathlib.LinearAlgebra.Unimodular` is short. It holds the definition, the two coordinate lemmas, the unimodularity of $1$ in a free algebra and the completion in rank two. The lemma `Module.Basis.span_repr_one_eq_top`, in `Mathlib.RingTheory.Flat.FaithfullyFlat.Basic`, is the core of the proof for $1$.

### Exercises

1. (A) Show that $(4, 7)$ is unimodular in $\mathbb{Z}^2$, find a functional $f$ with $f(4, 7) = 1$, and complete $(4, 7)$ to a basis with the matrix of the proof.
2. (A) Show that $(4, 6)$ is not unimodular in $\mathbb{Z}^2$. Find the ideal of its coordinates.
3. (A) Let $k$ be a field. Show that a vector of $k^n$ is unimodular if and only if it is not zero.
4. (B) Show that the ideal of the coordinates of a vector does not change when the basis changes, with a direct proof that uses the matrix of the change of basis.
5. (B) In $\mathbb{Z}/6$, show that the vector $(2, 3)$ of $(\mathbb{Z}/6)^2$ is unimodular, and complete it to a basis.
6. (B) Let $R = \mathbb{Z}[X]$ and $v = (2, X)$ in $R^2$. Show that $v$ is not unimodular, although $2$ and $X$ have no common factor that is not a unit.
7. (B) Show that $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[i]$ are isomorphic as $\mathbb{Z}$-modules, and give an isomorphism. Are they isomorphic as rings?
8. (C) Let $R$ be a commutative ring and $v \in R^n$ a unimodular vector. Show that $R^n = R v \oplus \ker f$ for each functional $f$ with $f(v) = 1$. Deduce that $\ker f$ is free when $v$ is the first vector of a basis.
9. (C) Prove by induction on $n$ that each unimodular vector of $\mathbb{Z}^n$ is the first vector of a basis. Use the division with remainder to make one entry equal to the greatest common divisor.

### Notes and history

Unimodular vectors are also called unimodular rows. Over a field and over $\mathbb{Z}$, each unimodular vector is the first vector of a basis, in each rank. Over a general commutative ring this fails in rank three. Let $R = \mathbb{R}[x, y, z] / (x^2 + y^2 + z^2 - 1)$, the ring of polynomial functions on the sphere. The vector $v = (x, y, z)$ of $R^3$ is unimodular, since the functional with the same entries sends $v$ to $x^2 + y^2 + z^2 = 1$. If $v$ were the first vector of a basis, the other two vectors would give a tangent vector field on the sphere with no zero. The hairy ball theorem of topology forbids this. Exercise 8 shows the link: the complement $\ker f$ is a projective module, and it is free if and only if $v$ completes to a basis.

This link explains the role of unimodular vectors in the study of projective modules. Serre asked if each finitely generated projective module over a polynomial ring $k[x_1, \dots, x_n]$, with $k$ a field, is free. Quillen and Suslin gave a positive answer. Their theorem implies that each unimodular vector over such a ring is the first vector of a basis. Lam's book on Serre's problem treats the subject in detail. Mathlib has the definition and the case of rank two. The case of rank two works over every commutative ring, since a matrix of size two with determinant $1$ has a direct formula.

### Reference

<?reference?>
