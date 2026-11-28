---
title: The rank of a set of vectors and of a linear map
kind: theory
modules:
  - Mathlib.LinearAlgebra.Dimension.Constructions
  - Mathlib.LinearAlgebra.Dimension.LinearMap
  - Mathlib.LinearAlgebra.Dimension.OrzechProperty
explains:
  E3: [Set.finrank, LinearMap.rank]
  E2: []
  E1: auto
families: []
requires: [V07.C01, V01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The rank of a set of vectors and of a linear map

### Overview

Section 3 of this chapter measures a vector space by its dimension. This section uses the dimension to measure two other objects. The rank of a set of vectors is the dimension of its span: it counts how many of the vectors are independent. The rank of a linear map is the dimension of its image: it counts how many independent directions the map keeps. The two notions are linked, since the image of a linear map is the span of the images of a basis.

The section proves the first inequalities on ranks. A set of $n$ vectors has rank at most $n$, with equality exactly when the vectors are independent. The rank of a map is at most the dimension of its source and of its target, the rank of a composite is at most the rank of each factor, and the rank of a sum is at most the sum of the ranks. Chapter 3 applies these results to matrices, where the rank of a matrix is the rank of the set of its columns.

Throughout, $K$ is a division ring and $V$, $W$ and $X$ are vector spaces over $K$. The theorems use the exchange theorem of Steinitz and the existence of bases of Section 2, and the rank-nullity theorem of Section 3.

### Definitions

**Definition (Rank of a set of vectors).** Let $s$ be a set of vectors of $V$. The rank of $s$ is the dimension of its span,
$$\operatorname{rank}_K s = \dim_K \operatorname{span}_K s,$$
as a natural number, with the convention of `Module.finrank` that an infinite dimension counts as $0$.

The motivation is to count the independent vectors of a set without a choice of an independent subset. For example, the set $\{(1, 2), (2, 4)\}$ in $\mathbb{Q}^2$ has two vectors, but the second is twice the first, and its rank is $1$. The first properties: the empty set and the set $\{0\}$ have rank $0$, a set $\{v\}$ with $v \neq 0$ has rank $1$, and if $s \subseteq t$ and $V$ is finite dimensional, then $\operatorname{rank} s \le \operatorname{rank} t$, since $\operatorname{span} s \subseteq \operatorname{span} t$ and a subspace has a smaller dimension by Section 3.

::: mathlib
`Set.finrank` · `Mathlib.LinearAlgebra.Dimension.Constructions`

The definition `Set.finrank R s = finrank R (span R s)`, a natural number, for a set `s : Set M` of a module over a semiring. The monotonicity in a finite dimensional space is `Set.finrank_mono`. For a family `b : ι → M`, the rank of the set of its values is `Set.finrank R (Set.range b)`.

<?decl Set.finrank?>
:::

**Definition (Rank of a linear map).** Let $f : V \to W$ be linear. The rank of $f$ is the dimension of its image,
$$\operatorname{rank} f = \dim_K \operatorname{im} f.$$
Here the dimension is the cardinal of Section 2, so the rank is defined also when the image has infinite dimension.

The motivation is that the rank measures how much of $V$ survives under $f$. By the rank-nullity theorem of Section 3, for a finite dimensional $V$, $\operatorname{rank} f = \dim V - \dim \ker f$: the rank is the dimension of $V$ minus the dimensions that $f$ kills. The first properties: the zero map has rank $0$, and a map has rank $0$ only if it is the zero map, since a subspace of dimension $0$ is $\{0\}$. An isomorphism $V \to W$ has rank $\dim V$. If $(b_i)$ is a basis of $V$, then $\operatorname{im} f = \operatorname{span}\{f(b_i)\}$, so $\operatorname{rank} f$ is the rank of the set of the images of the basis vectors.

::: mathlib
`LinearMap.rank` · `Mathlib.LinearAlgebra.Dimension.LinearMap`

The abbreviation `f.rank = Module.rank K (LinearMap.range f)`, a cardinal, for `f : V →ₗ[K] V'` over a semiring. The value at the zero map is `LinearMap.rank_zero`. For a natural number, use `Module.finrank K (LinearMap.range f)`, for example in `LinearMap.finrank_range_le`.

<?decl LinearMap.rank?>
:::

### Theorems and proofs

**Theorem (Rank of a finite set).** Let $v_1, \dots, v_n$ be vectors of $V$ and $s = \{v_1, \dots, v_n\}$. Then $\operatorname{rank} s \le n$. If the family $(v_1, \dots, v_n)$ is linearly independent, then $\operatorname{rank} s = n$. Conversely, if $\dim \operatorname{span}(v_1, \dots, v_n) = n$, then the family is linearly independent.

*Proof.* Let $U = \operatorname{span} s$. The family $(v_1, \dots, v_n)$ spans $U$. By the existence of bases of Section 2, applied in $U$ with the empty independent set and the spanning set $s$, some subset of $s$ is a basis of $U$. This basis has at most $n$ vectors, so $\dim U \le n$.

Let the family be independent. It spans $U$, so it is a basis of $U$. A basis of $U$ has $\dim U$ vectors by the invariance of dimension of Section 2, so $\dim U = n$.

Conversely, let $\dim U = n$, and suppose the family is dependent. Then some relation $\sum_i c_i v_i = 0$ has a coefficient $c_j \neq 0$. Then $v_j = -c_j^{-1} \sum_{i \neq j} c_i v_i$ lies in the span of the other $n - 1$ vectors. So these $n - 1$ vectors span $U$, and the first part gives $\dim U \le n - 1$, a contradiction. $\square$

The converse uses the inverse $c_j^{-1}$. Over a nonzero commutative ring the first two statements still hold, and Mathlib proves the converse over each ring with the Orzech property, a class that contains the commutative rings and the noetherian rings.

::: mathlib
`finrank_span_eq_card` · `Mathlib.LinearAlgebra.Dimension.Constructions`

For an independent family `b : ι → M` with a finite index type, `finrank R (span R (Set.range b)) = Fintype.card ι`. The bound for each family is `finrank_range_le_card`, and the forms for a set are `finrank_span_le_card` and `finrank_span_set_eq_card`. The strong rank condition of Section 5 is the hypothesis on the ring.

<?decl finrank_span_eq_card?>
:::

::: mathlib
`linearIndependent_iff_card_eq_finrank_span` · `Mathlib.LinearAlgebra.Dimension.OrzechProperty`

The equivalence `LinearIndependent R b ↔ Fintype.card ι = (Set.range b).finrank R` over a nontrivial ring with the Orzech property. The variant `linearIndependent_iff_card_le_finrank_span` has `≤` in place of `=`.

<?decl linearIndependent_iff_card_eq_finrank_span?>
:::

**Theorem (Bounds on the rank of a map).** Let $f : V \to W$ be linear. Then $\operatorname{rank} f \le \dim W$ and $\operatorname{rank} f \le \dim V$.

*Proof.* The image $\operatorname{im} f$ is a subspace of $W$. A basis of $\operatorname{im} f$ is an independent set of $W$, and it extends to a basis of $W$ by Section 2. So $\dim \operatorname{im} f \le \dim W$.

For the second bound, let $B$ be a basis of $V$. Each vector of $V$ is a combination of $B$, so each vector $f(x)$ is a combination of the set $f(B)$. So $f(B)$ spans $\operatorname{im} f$, and by Section 2 some subset of $f(B)$ is a basis of $\operatorname{im} f$. Its cardinal is at most $|f(B)| \le |B| = \dim V$. $\square$

When $V$ is finite dimensional, the second bound also follows from rank-nullity: $\operatorname{rank} f = \dim V - \dim \ker f \le \dim V$.

::: mathlib
`LinearMap.rank_le_domain` · `Mathlib.LinearAlgebra.Dimension.LinearMap`

The bound `f.rank ≤ Module.rank K V` by the source. The bound by the target is `LinearMap.rank_le_range`, `f.rank ≤ Module.rank K V₁`. The form with natural numbers for a finite source is `LinearMap.finrank_range_le`.

<?decl LinearMap.rank_le_domain?>
:::

**Theorem (Rank of a composite).** Let $f : V \to W$ and $g : W \to X$ be linear. Then
$$\operatorname{rank}(g \circ f) \le \operatorname{rank} g \quad \text{and} \quad \operatorname{rank}(g \circ f) \le \operatorname{rank} f.$$

*Proof.* Each vector $g(f(x))$ lies in $\operatorname{im} g$. So $\operatorname{im}(g \circ f) \subseteq \operatorname{im} g$, and the dimension of a subspace is at most the dimension of the space, as in the last proof. This gives the first bound.

For the second, let $g' : \operatorname{im} f \to X$ be the restriction of $g$ to the subspace $\operatorname{im} f$. Its image is $\{g(f(x)) : x \in V\} = \operatorname{im}(g \circ f)$. The last theorem, applied to $g'$, gives $\operatorname{rank}(g \circ f) = \operatorname{rank} g' \le \dim \operatorname{im} f = \operatorname{rank} f$. $\square$

::: mathlib
`LinearMap.rank_comp_le_left` · `Mathlib.LinearAlgebra.Dimension.LinearMap`

The bound `(f.comp g).rank ≤ f.rank` by the map applied last. The bound by the map applied first is `LinearMap.rank_comp_le_right`, with a `Cardinal.lift` when the types live in different universes (`LinearMap.lift_rank_comp_le_right`). The two together are `LinearMap.rank_comp_le`.

<?decl LinearMap.rank_comp_le_left?>
:::

**Theorem (Rank of a sum).** Let $f, g : V \to W$ be linear, with $W$ finite dimensional. Then $\operatorname{rank}(f + g) \le \operatorname{rank} f + \operatorname{rank} g$.

*Proof.* For $x \in V$, $(f + g)(x) = f(x) + g(x) \in \operatorname{im} f + \operatorname{im} g$. So $\operatorname{im}(f + g) \subseteq \operatorname{im} f + \operatorname{im} g$. By the dimension formula of a sum in Section 3,
$$\dim(\operatorname{im} f + \operatorname{im} g) = \dim \operatorname{im} f + \dim \operatorname{im} g - \dim(\operatorname{im} f \cap \operatorname{im} g) \le \operatorname{rank} f + \operatorname{rank} g.$$
The dimension of the subspace $\operatorname{im}(f + g)$ is at most the dimension of the larger subspace. $\square$

::: mathlib
`LinearMap.rank_add_le` · `Mathlib.LinearAlgebra.Dimension.LinearMap`

The bound `(f + g).rank ≤ f.rank + g.rank` for cardinals, over a ring with `HasRankNullity`, a class that contains the division rings. The proof in Mathlib uses `LinearMap.range_add_le` and `Submodule.rank_add_le_rank_add_rank`, the same two steps as the proof above.

<?decl LinearMap.rank_add_le?>
:::

**Theorem (Rank and independent images).** Let $f : V \to W$ be linear and $n$ a natural number. Then $n \le \operatorname{rank} f$ if and only if there are vectors $v_1, \dots, v_n$ of $V$ such that the family $(f(v_1), \dots, f(v_n))$ is linearly independent.

*Proof.* Let $(f(v_1), \dots, f(v_n))$ be independent. It is an independent family in the subspace $\operatorname{im} f$. By Section 2 it extends to a basis of $\operatorname{im} f$, so $n \le \dim \operatorname{im} f = \operatorname{rank} f$.

Conversely, let $n \le \operatorname{rank} f$. Choose a basis $B$ of $\operatorname{im} f$, by Section 2. Its cardinal is $\operatorname{rank} f \ge n$, so $B$ has $n$ different vectors $w_1, \dots, w_n$. Each lies in the image, so $w_i = f(v_i)$ for some $v_i \in V$. A subfamily of a basis is independent, so $(f(v_1), \dots, f(v_n))$ is independent. $\square$

::: mathlib
`LinearMap.le_rank_iff_exists_linearIndependent_finset` · `Mathlib.LinearAlgebra.Dimension.LinearMap`

The statement `↑n ≤ f.rank ↔ ∃ s : Finset V, s.card = n ∧ LinearIndependent K (fun x : s ↦ f x)`. The version for each cardinal is `LinearMap.le_rank_iff_exists_linearIndependent`. Both need a division ring.

<?decl LinearMap.le_rank_iff_exists_linearIndependent_finset?>
:::

### Examples

**Example (A set of three vectors of rank $2$).** In $\mathbb{Q}^3$, let $s = \{(1, 0, 1), (0, 1, 1), (1, 1, 2)\}$. The third vector is the sum of the first two, so $\operatorname{span} s$ is spanned by the first two vectors. These two are independent: $a(1, 0, 1) + b(0, 1, 1) = 0$ gives $a = 0$ and $b = 0$. So $\operatorname{rank} s = 2$. The theorem on finite sets shows that the three vectors are dependent, since $2 < 3$.

**Example (A projection).** Let $p : \mathbb{R}^3 \to \mathbb{R}^3$, $p(x, y, z) = (x, y, 0)$. Its image is the plane $\{z = 0\}$, so $\operatorname{rank} p = 2$. Its kernel is the line of the $z$ axis, and rank-nullity gives $2 + 1 = 3$. The images $p(e_1) = e_1$, $p(e_2) = e_2$ and $p(e_3) = 0$ form a set of rank $2$, as the definition predicts.

**Example (A composite of smaller rank).** In $\mathbb{R}^2$, let $f(x, y) = (x, 0)$ and $g(x, y) = (0, x)$. Both have rank $1$. The composite $g \circ f$ sends $(x, y)$ to $g(x, 0) = (0, x)$, so it has rank $1$. The composite $f \circ g$ sends $(x, y)$ to $f(0, x) = (0, 0)$, so it has rank $0$. So the bound $\operatorname{rank}(f \circ g) \le \min(\operatorname{rank} f, \operatorname{rank} g)$ can be strict, and the rank of a composite depends on the order of the factors.

**Example (The derivative on polynomials).** Let $D : P_n \to P_n$ be the derivative on the real polynomials of degree at most $n$. The image is $P_{n-1}$, spanned by $D(x^k) = k x^{k-1}$ for $1 \le k \le n$, so $\operatorname{rank} D = n$. The kernel is the space of the constants, of dimension $1$, and $n + 1 = n + 1$ checks rank-nullity. The map $D^2$ has rank $n - 1$ for $n \ge 1$, below the rank of $D$, as the theorem on composites allows.

**Example (A sum of two maps of rank $1$).** In $\mathbb{R}^2$, let $f(x, y) = (x, 0)$ and $g(x, y) = (0, y)$. Each has rank $1$, and $f + g$ is the identity, of rank $2 = 1 + 1$. With $g' = -f$, the sum $f + g'$ is $0$, of rank $0$. So the bound on the rank of a sum can be an equality, and it can be strict.

### The library around it

The rank of a set and its first lemmas are in `Mathlib.LinearAlgebra.Dimension.Constructions`, with the cardinal form `rank_span_le`, which says that the span of a set has rank at most the cardinal of the set. The rank of a linear map is in `Mathlib.LinearAlgebra.Dimension.LinearMap`. Most lemmas there hold over a semiring, and the ones that extend a family to a basis need a division ring. The Orzech property, defined in `Mathlib.RingTheory.OrzechProperty`, says that for a finitely generated module $M$, each surjective linear map from a submodule of $M$ onto $M$ is injective. It is what Mathlib needs for the converse of the theorem on finite sets.

Mathlib has three ranks that agree in the usual cases: `Module.rank` of a module, `LinearMap.rank` of a map and `Matrix.rank` of a matrix, the last in Chapter 3. The matrix rank is the `finrank` of the range of the map of the matrix. For a natural number, the usual form is `Module.finrank K (LinearMap.range f)`, and the tactic `omega` closes the arithmetic after the bounds of this section and the equation of rank-nullity are in the context.

### Exercises

1. (A) Compute the rank of the set $\{(1, 2, 3), (2, 4, 6), (1, 0, 1), (0, 2, 2)\}$ in $\mathbb{Q}^3$.
2. (A) Compute the rank of the map $f : \mathbb{R}^3 \to \mathbb{R}^2$, $f(x, y, z) = (x + y, y + z)$, and the dimension of its kernel.
3. (A) Show that a linear map $f : V \to W$ with $V$ finite dimensional is injective if and only if $\operatorname{rank} f = \dim V$.
4. (B) Let $f : V \to W$ be linear and $e : W \to W$ an isomorphism. Show that $\operatorname{rank}(e \circ f) = \operatorname{rank} f$. Hint: apply the theorem on composites to $e$ and to $e^{-1}$.
5. (B) Let $f, g : V \to W$ be linear with $W$ finite dimensional. Show that $|\operatorname{rank} f - \operatorname{rank} g| \le \operatorname{rank}(f - g)$.
6. (B) Let $f : V \to W$ and $g : W \to X$ be linear, with $W$ finite dimensional. Prove the inequality of Sylvester, $\operatorname{rank} f + \operatorname{rank} g - \dim W \le \operatorname{rank}(g \circ f)$. Hint: apply rank-nullity to the restriction of $g$ to $\operatorname{im} f$.
7. (C) Let $V$ be finite dimensional and $f \in \operatorname{End}(V)$. Show that the ranks of $f, f^2, f^3, \dots$ decrease, and that once two consecutive ranks are equal, all the later ranks are equal.

### Notes and history

The rank of a set of vectors comes from the study of systems of linear equations, where the number of the independent equations decides the number of the free unknowns. The rank of a linear map is the same idea seen from the map, and the inequalities of this section are the abstract form of rules for the rank of products of matrices.

In Mathlib, `LinearMap.rank` is a cardinal, so that the lemmas hold also in infinite dimension, while `Set.finrank` is a natural number, so that it is simple to use in finite dimension. A proof that mixes the two passes through `Module.finrank`, which is the natural number of the cardinal `Module.rank`.

### Reference

<?reference?>
