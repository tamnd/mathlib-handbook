---
title: Bounds on the rank and finite dimensional spaces
kind: theory
modules:
  - Mathlib.LinearAlgebra.Dimension.Basic
  - Mathlib.LinearAlgebra.Dimension.StrongRankCondition
  - Mathlib.LinearAlgebra.Dimension.Constructions
  - Mathlib.LinearAlgebra.Dimension.Finrank
  - Mathlib.LinearAlgebra.FiniteDimensional.Defs
  - Mathlib.LinearAlgebra.FiniteDimensional.Basic
explains:
  E2: [LinearMap.rank_le_of_injective, LinearMap.rank_le_of_surjective, lift_rank_add_lift_rank_le_rank_prod, linearIndependent_le_span, linearIndependent_le_basis, Module.Basis.le_span, Submodule.inductionOnRank, Module.Basis.finiteDimensional_of_finite, FiniteDimensional.of_finite_basis, FiniteDimensional.fintypeBasisIndex, FiniteDimensional.finiteDimensional_submodule, FiniteDimensional.of_finrank_pos, LinearEquiv.finiteDimensional, LinearEquiv.finrank_eq, LinearMap.comp_eq_id_comm]
  E1: auto
lower:
  LinearMap.rank_le_of_injective: "a monotonicity property of Module.rank with a two line proof, around the invariance theorem mk_eq_mk_of_basis of Section 2"
  LinearMap.rank_le_of_surjective: "the dual of LinearMap.rank_le_of_injective, with a proof by lifting independent families"
  lift_rank_add_lift_rank_le_rank_prod: "an inequality for Module.rank of a product, with the equality rank_prod for free modules"
  linearIndependent_le_span: "the form of linearIndependent_le_span_finset of Section 2 for a spanning set with a Fintype instance"
  linearIndependent_le_basis: "a bound that follows from linearIndependent_le_span and gives the invariance theorem mk_eq_mk_of_basis of Section 2"
  Module.Basis.le_span: "the companion of linearIndependent_le_span for a basis and a spanning set, under RankCondition"
  Submodule.inductionOnRank: "a recursion principle on submodules, the tool of the proof of Submodule.nonempty_basis_of_pid in Chapter 7"
  Module.Basis.finiteDimensional_of_finite: "a direct consequence of the definition of FiniteDimensional, which has the full treatment in Section 3"
  FiniteDimensional.of_finite_basis: "the form of Module.Basis.finiteDimensional_of_finite for a basis indexed by a finite set"
  FiniteDimensional.fintypeBasisIndex: "the converse of Module.Basis.finiteDimensional_of_finite, a corollary of linearIndependent_le_span in the form of a Fintype instance"
  FiniteDimensional.finiteDimensional_submodule: "an instance that follows from the bound linearIndependent_le_span and the extension of independent families in Section 2"
  FiniteDimensional.of_finrank_pos: "a consequence of the convention that Module.finrank is 0 in infinite dimension"
  LinearEquiv.finiteDimensional: "the invariance of FiniteDimensional under a linear equivalence, a two line proof"
  LinearEquiv.finrank_eq: "the invariance of Module.finrank under a linear equivalence, a corollary of LinearEquiv.rank_eq"
  LinearMap.comp_eq_id_comm: "a corollary of LinearMap.injective_iff_surjective of Section 3 for endomorphisms"
families: []
requires: [V07.C01, V01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bounds on the rank and finite dimensional spaces

### Overview

Section 2 defines the rank of a module $M$ over a ring $R$ as the supremum of the cardinals of the linearly independent families in $M$, and it proves that each basis has this cardinal. Section 3 defines a finite dimensional space and its dimension $\dim V$, a natural number. This section collects the inequalities that compare ranks, and the facts that make finite dimension stable under the usual constructions.

The first part treats the rank. An injective linear map does not make the rank smaller, and a surjective linear map does not make it larger. The rank of a product is at least the sum of the ranks. Over a ring with the strong rank condition, an independent family has at most as many vectors as a finite spanning set, or as a basis. Over a ring with the rank condition, a basis has at most as many vectors as a spanning set. These are the inequalities behind the invariance of the rank in Section 2. The part ends with a recursion principle on the submodules of a free module of finite rank.

The second part treats vector spaces of finite dimension over a division ring $K$. A space with a finite basis is finite dimensional, and each basis of a finite dimensional space is finite. Subspaces of a finite dimensional space are finite dimensional. A linear equivalence preserves finite dimension and the dimension. For an endomorphism $f$ of a finite dimensional space, a right inverse is also a left inverse.

### Definitions

**Definition (Recursion on the rank).** Let $R$ be a domain with the strong rank condition, and $M$ a free $R$-module with a finite basis. Let $P$ be a property of submodules of $M$. Suppose that $P(N)$ holds for each submodule $N$ for which $P(N')$ holds for each $N' \subseteq N$ such that some $x \in N$ is independent of $N'$: $c x + y = 0$ with $y \in N'$ forces $c = 0$. Then $P(N)$ holds for each submodule $N$.

The principle is an induction on the rank of $N$. Each step goes from $N$ to a submodule $N'$ with a vector $x$ outside it in a strong sense, and the rank of $N'$ is then at least one less. The chain of steps stops because an independent family in $M$ has at most as many vectors as a basis. The principle is the tool of the proof in Chapter 7 that each submodule of a free module of finite rank over a principal ideal domain is free.

::: mathlib
`Submodule.inductionOnRank` · `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

The recursion principle `Submodule.inductionOnRank b P ih N : P N` for `b : Module.Basis ι R M` with `[Finite ι]`. The hypothesis `ih` is the step of the definition. It is a `def` and not a theorem, since `P` may take values in each `Sort`, so it can build data as well as proofs. The work is in `Submodule.inductionOnRankAux`, a recursion on a bound `n` for the size of the independent families in `N`.

<?decl Submodule.inductionOnRank?>
:::

**Definition (Finite index of a basis).** Let $V$ be finite dimensional over a division ring $K$, and $(b_i)_{i \in \iota}$ a basis. Then $\iota$ is a finite set, with a list of its elements.

The theorem behind this definition is below: a basis of a finite dimensional space is finite. The definition puts this theorem in a form that lets sums over $\iota$ be written.

::: mathlib
`FiniteDimensional.fintypeBasisIndex` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The value `Fintype ι`, from `[FiniteDimensional K V]` and `b : Module.Basis ι K V`. It is a `def` and not an instance, since `b` is not a class argument. Use it with `letI` when a proof needs `∑ i : ι` for a basis `b`. The form for each finite module over a ring is `Module.Finite.finite_basis`.

<?decl FiniteDimensional.fintypeBasisIndex?>
:::

### Theorems and proofs

**Proposition (Injective maps).** Let $f : M \to M_1$ be an injective linear map. Then $\operatorname{rank} M \le \operatorname{rank} M_1$.

*Proof.* Let $(v_i)$ be independent in $M$. If $\sum_i c_i f(v_i) = 0$, then $f(\sum_i c_i v_i) = 0$, so $\sum_i c_i v_i = 0$ because $f$ is injective, and each $c_i = 0$. So $(f(v_i))$ is an independent family in $M_1$ with the same index set. Each cardinal in the supremum for $M$ is a cardinal in the supremum for $M_1$. $\square$

::: mathlib
`LinearMap.rank_le_of_injective` · `Mathlib.LinearAlgebra.Dimension.Basic`

The statement `Injective f → Module.rank R M ≤ Module.rank R M₁` for `f : M →ₗ[R] M₁`, over each semiring. The two modules are in the same universe. For modules in two universes, `LinearMap.lift_rank_le_of_injective` compares the ranks after `Cardinal.lift`.

<?decl LinearMap.rank_le_of_injective?>
:::

**Proposition (Surjective maps).** Let $f : M \to M_1$ be a surjective linear map. Then $\operatorname{rank} M_1 \le \operatorname{rank} M$.

*Proof.* Let $(w_i)$ be independent in $M_1$, and choose $v_i \in M$ with $f(v_i) = w_i$. If $\sum_i c_i v_i = 0$, then $\sum_i c_i w_i = f(\sum_i c_i v_i) = 0$, so each $c_i = 0$. So $(v_i)$ is an independent family in $M$ with the same index set. $\square$

::: mathlib
`LinearMap.rank_le_of_surjective` · `Mathlib.LinearAlgebra.Dimension.Basic`

The statement `Surjective f → Module.rank R M₁ ≤ Module.rank R M`. The proof rewrites `M₁` as the range of `f` and applies `rank_range_le`, which lifts the independent families of the range with a choice of preimages.

<?decl LinearMap.rank_le_of_surjective?>
:::

**Proposition (Products).** Let $R$ be a nontrivial ring. Then $\operatorname{rank} M + \operatorname{rank} M' \le \operatorname{rank}(M \times M')$.

*Proof.* Let $(v_i)_{i \in I}$ be independent in $M$ and $(w_j)_{j \in J}$ independent in $M'$. A relation $\sum_i a_i (v_i, 0) + \sum_j b_j (0, w_j) = 0$ is the pair of relations $\sum_i a_i v_i = 0$ and $\sum_j b_j w_j = 0$, so each $a_i$ and each $b_j$ is $0$. So the family of the $(v_i, 0)$ and the $(0, w_j)$ is independent, with $|I| + |J|$ vectors. They are distinct, since each $v_i \neq 0$ in a module over a nontrivial ring. Take the supremum over $(v_i)$ and over $(w_j)$. $\square$

For free modules the inequality is an equality, since the two bases together form a basis of the product.

::: mathlib
`lift_rank_add_lift_rank_le_rank_prod` · `Mathlib.LinearAlgebra.Dimension.Constructions`

The statement `lift (Module.rank R M) + lift (Module.rank R M') ≤ Module.rank R (M × M')` for `[Nontrivial R]`. The function `Cardinal.lift` moves the two ranks to a common universe. The form for one universe is `rank_add_rank_le_rank_prod`, and the equality for free modules is `rank_prod`.

<?decl lift_rank_add_lift_rank_le_rank_prod?>
:::

**Theorem (Independent families and spanning sets).** Let $R$ satisfy the strong rank condition. Let $(v_i)_{i \in \iota}$ be independent in $M$ and $w$ a finite set of $n$ vectors that spans $M$. Then $|\iota| \le n$.

*Proof.* The map $g : R^n \to M$, $(c_j) \mapsto \sum_j c_j w_j$, is surjective. Let $v_{i_1}, \dots, v_{i_m}$ be distinct vectors of the family, and choose $u_k \in R^n$ with $g(u_k) = v_{i_k}$. If $\sum_k a_k u_k = 0$, then $\sum_k a_k v_{i_k} = g(\sum_k a_k u_k) = 0$, so each $a_k = 0$. So $(a_k) \mapsto \sum_k a_k u_k$ is an injective linear map $R^m \to R^n$, and $m \le n$ by the strong rank condition. Each finite part of $\iota$ has at most $n$ elements, so $\iota$ is finite with $|\iota| \le n$. $\square$

::: mathlib
`linearIndependent_le_span` · `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

The statement `#ι ≤ Fintype.card w` for `v : ι → M` independent and `w : Set M` with `[Fintype w]` and `span R w = ⊤`. Section 2 has the form `linearIndependent_le_span_finset` for a `Finset`, and `linearIndependent_le_span'` takes a family instead of a set.

<?decl linearIndependent_le_span?>
:::

**Corollary (Independent families and bases).** Let $R$ satisfy the strong rank condition, $(b_i)_{i \in \iota}$ a basis of $M$ and $(v_k)_{k \in \kappa}$ an independent family. Then $|\kappa| \le |\iota|$.

*Proof.* If $\iota$ is finite, the basis vectors form a finite spanning set, and the theorem applies. Let $\iota$ be infinite. Each $v_k$ is a combination of the $b_i$ with $i$ in a finite set $S_k \subseteq \iota$. For a fixed finite $S$, the $v_k$ with $S_k = S$ are independent in the span of $(b_i)_{i \in S}$, which has a basis of $|S|$ vectors, so there are at most $|S|$ of them. There are $|\iota|$ finite subsets of $\iota$, so $|\kappa| \le |\iota| \cdot \aleph_0 = |\iota|$. $\square$

With the roles of two bases exchanged, the corollary gives the invariance of the rank `mk_eq_mk_of_basis` of Section 2.

::: mathlib
`linearIndependent_le_basis` · `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

The statement `#κ ≤ #ι` for `b : Module.Basis ι R M` and an independent `v : κ → M`, with `ι` and `κ` in the same universe. The infinite case is `linearIndependent_le_infinite_basis`, and the finite case is `Module.Basis.card_le_card_of_linearIndependent`.

<?decl linearIndependent_le_basis?>
:::

**Proposition (Bases and spanning sets).** Let $R$ satisfy the rank condition: a surjective linear map $R^n \to R^m$ forces $m \le n$. Let $(b_i)_{i \in \iota}$ be a basis of $M$ and $J$ a set that spans $M$. Then the set of the $b_i$ has at most $|J|$ elements.

*Proof idea.* Each $x \in J$ is a combination of the $b_i$ with $i$ in a finite set $S_x$. The union $S$ of the $S_x$ has at most $|J| \cdot \aleph_0$ elements. The $b_i$ with $i \in S$ span the span of $J$, which is $M$, so $S = \iota$, since a basis vector outside $S$ would be a combination of the others. If $J$ is infinite, this gives the bound. If $J$ is finite with $n$ elements, then $\iota$ is finite with $m$ elements, and the map $R^n \to M \cong R^m$ given by $J$ is surjective, so $m \le n$. $\square$

::: mathlib
`Module.Basis.le_span` · `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`

The statement `#(range v) ≤ #J` for `v : Module.Basis ι R M` and `span R J = ⊤`, under `[RankCondition R]`. The class `RankCondition` is weaker than `StrongRankCondition`, and each nontrivial commutative ring satisfies both.

<?decl Module.Basis.le_span?>
:::

From here on, $K$ is a division ring and $V$, $V_2$ are vector spaces over $K$. Each division ring satisfies the strong rank condition.

**Proposition (A finite basis).** If $V$ has a basis indexed by a finite set, then $V$ is finite dimensional.

*Proof.* The basis vectors are a finite family that spans $V$, and a finite dimensional space is a space with a finite spanning family. $\square$

::: mathlib
`Module.Basis.finiteDimensional_of_finite` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The statement `FiniteDimensional K V` for `h : Module.Basis ι K V` and `[Finite ι]`. For each ring, the same fact for `Module.Finite` is `Module.Finite.of_basis`.

<?decl Module.Basis.finiteDimensional_of_finite?>
:::

::: mathlib
`FiniteDimensional.of_finite_basis` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The same statement for a basis indexed by a set `s : Set ι`, with the hypothesis `s.Finite` in place of an instance. Use it when the basis comes from `Module.Basis.ofVectorSpace` or from another set of vectors.

<?decl FiniteDimensional.of_finite_basis?>
:::

**Proposition (Bases are finite).** If $V$ is finite dimensional, then each basis $(b_i)_{i \in \iota}$ of $V$ has a finite index set $\iota$.

*Proof.* The space $V$ has a finite spanning set $w$. The basis is an independent family, so $|\iota| \le |w|$ by the theorem on independent families and spanning sets. $\square$

The definition `FiniteDimensional.fintypeBasisIndex` above is this proposition in Lean.

**Theorem (Subspaces).** If $V$ is finite dimensional, then each subspace $S$ of $V$ is finite dimensional.

*Proof.* Let $w$ be a finite spanning set of $V$ with $n$ vectors. A family in $S$ that is independent in $S$ is independent in $V$, so it has at most $n$ vectors by the theorem on independent families and spanning sets. Choose an independent family in $S$ with the largest number of vectors. No independent set of $S$ contains it strictly, so it is maximal, and Section 9 shows that it spans $S$. So $S$ has a finite spanning family. $\square$

Over a ring the theorem can fail. If $R$ has an ideal that is not finitely generated, then $R$ is a module generated by $1$ with a submodule that is not finitely generated.

::: mathlib
`FiniteDimensional.finiteDimensional_submodule` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The instance `FiniteDimensional K S` for each `S : Submodule K V` with `[FiniteDimensional K V]`. Since it is an instance, each lemma on finite dimensional spaces applies to a subspace with no extra argument. The quotient has the instance `FiniteDimensional.finiteDimensional_quotient`.

<?decl FiniteDimensional.finiteDimensional_submodule?>
:::

**Proposition (Positive dimension).** If $\dim V > 0$, then $V$ is finite dimensional.

*Proof.* Suppose $V$ is not finite dimensional. By Section 2, $V$ has a basis, and it is infinite by the proposition on a finite basis. So the rank of $V$ is an infinite cardinal, and $\dim V = 0$ by the convention of Section 3. $\square$

The converse fails for $V = 0$, which is finite dimensional of dimension $0$.

::: mathlib
`FiniteDimensional.of_finrank_pos` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The statement `0 < finrank K V → FiniteDimensional K V`. It lets a proof get the instance from a computation of the dimension. The lemma `Module.finrank_pos` goes the other way for a nontrivial finite module, and `Module.finrank_of_not_finite` gives `finrank R M = 0` for a module that is not finite.

<?decl FiniteDimensional.of_finrank_pos?>
:::

**Proposition (Linear equivalences).** Let $f : V \to V_2$ be a linear isomorphism. If $V$ is finite dimensional, so is $V_2$. Over each ring, isomorphic modules have the same rank, and so the same dimension $\dim$.

*Proof.* If $w_1, \dots, w_n$ span $V$, then $f(w_1), \dots, f(w_n)$ span $V_2$, since $f$ is surjective. For the second claim, $f$ and $f^{-1}$ are injective, so $\operatorname{rank} V \le \operatorname{rank} V_2 \le \operatorname{rank} V$ by the proposition on injective maps. The dimension $\dim$ is a function of the rank. $\square$

::: mathlib
`LinearEquiv.finiteDimensional` · `Mathlib.LinearAlgebra.FiniteDimensional.Defs`

The statement `FiniteDimensional K V₂` for `f : V ≃ₗ[K] V₂` and `[FiniteDimensional K V]`. It is not an instance, since `f` is data. The form for `Module.Finite` over each ring is `Module.Finite.equiv`.

<?decl LinearEquiv.finiteDimensional?>
:::

::: mathlib
`LinearEquiv.finrank_eq` · `Mathlib.LinearAlgebra.Dimension.Finrank`

The statement `finrank R M = finrank R N` for `f : M ≃ₗ[R] N`, over each semiring and for modules in two universes. It comes from `LinearEquiv.lift_rank_eq`. The form for a submodule and its image is `LinearEquiv.finrank_map_eq`.

<?decl LinearEquiv.finrank_eq?>
:::

**Theorem (One-sided inverses).** Let $V$ be finite dimensional and $f, g : V \to V$ linear. Then $f \circ g = \operatorname{id}$ if and only if $g \circ f = \operatorname{id}$.

*Proof.* Suppose $f \circ g = \operatorname{id}$. Then $g$ is injective, since $g(x) = g(y)$ gives $x = f(g(x)) = f(g(y)) = y$. By the corollary on injective and surjective maps in Section 3, $g$ is also surjective, so it has an inverse $g^{-1}$. Then $f = f \circ g \circ g^{-1} = g^{-1}$, and $g \circ f = g \circ g^{-1} = \operatorname{id}$. The converse is the same proof with $f$ and $g$ exchanged. $\square$

The theorem fails in infinite dimension. On $K[x]$, let $g(p) = x p$ and let $f$ send $\sum_k a_k x^k$ to $\sum_{k \ge 1} a_k x^{k-1}$. Then $f \circ g = \operatorname{id}$, but $g \circ f$ sends $1$ to $0$.

::: mathlib
`LinearMap.comp_eq_id_comm` · `Mathlib.LinearAlgebra.FiniteDimensional.Basic`

The statement `f ∘ₗ g = id ↔ g ∘ₗ f = id` for endomorphisms of a free module of finite rank over a ring with `IsStablyFiniteRing R`. The class asks that each ring of square matrices over `R` has this property. Mathlib gives instances for each division ring and each commutative semiring, so the theorem holds for $\mathbb{Z}^n$ too.

<?decl LinearMap.comp_eq_id_comm?>
:::

### Examples

**Example (A projection).** The map $\mathbb{Q}^3 \to \mathbb{Q}^2$, $(a, b, c) \mapsto (a, b)$, is surjective, so $\operatorname{rank} \mathbb{Q}^2 \le \operatorname{rank} \mathbb{Q}^3$. The map $\mathbb{Q}^2 \to \mathbb{Q}^3$, $(a, b) \mapsto (a, b, 0)$, is injective and gives the same inequality.

**Example (Too many vectors).** In $\mathbb{Q}^2$, spanned by the two standard vectors, each independent family has at most $2$ vectors. So the three vectors $(1, 0)$, $(0, 1)$ and $(1, 1)$ are dependent, with no computation.

**Example (A plane in space).** The subspace $S = \{(a, b, c) : a + b + c = 0\}$ of $\mathbb{Q}^3$ is finite dimensional by the theorem on subspaces. The vectors $(1, -1, 0)$ and $(0, 1, -1)$ are independent in $S$, and a third vector of $S$ would give with them and $(1, 1, 1) \notin S$ four independent vectors in $\mathbb{Q}^3$. So $\dim S = 2$.

**Example (A product over the integers).** The $\mathbb{Z}$-module $\mathbb{Z} \times \mathbb{Z}/2$ has rank $1$: the family $((1, 0))$ is independent, and each element $x$ satisfies $2 x \in \mathbb{Z} (1, 0)$, so no pair is independent. Here $\operatorname{rank} \mathbb{Z} + \operatorname{rank} \mathbb{Z}/2 = 1 + 0$, and the inequality for products is an equality, although the module is not free.

### The library around it

- `LinearIndependent.cardinal_le_rank`: the cardinal of each independent family is at most the rank. It is the definition of the rank as a supremum, in one direction.
- `rank_range_le`: the range of a linear map has a rank at most the rank of the domain.
- `Module.Basis.card_le_card_of_linearIndependent`: the finite form of `linearIndependent_le_basis`, with `Fintype.card`.
- `Module.rank_lt_aleph0`: a finitely generated module has a rank less than $\aleph_0$, under the strong rank condition. It follows from `linearIndependent_le_span`.
- `Module.finrank_fin_fun`: the dimension of `Fin n → R` is `n`. With `LinearEquiv.finrank_eq`, it gives the dimension of each module isomorphic to it.
- `LinearMap.injective_iff_surjective_of_finrank_eq_finrank`: the corollary of Section 3 for two spaces of the same dimension.

### Exercises

1. (A) Use the proposition on surjective maps to show that $\operatorname{rank} (M / N) \le \operatorname{rank} M$ for each submodule $N$ of $M$.
2. (A) Show that each list of $n + 1$ vectors in $K^n$ is dependent.
3. (A) Let $f, g : K^n \to K^n$ be linear with $f \circ g = \operatorname{id}$. Show that $g \circ f \circ g \circ f = g \circ f$ and that $g \circ f = \operatorname{id}$.
4. (B) Let $S \subseteq V$ be a subspace of a finite dimensional space. Show that $\dim S \le \dim V$, with equality only if $S = V$.
5. (B) Show that the $\mathbb{Q}$-vector space $\mathbb{R}$ is not finite dimensional. Hint: a finite dimensional space over $\mathbb{Q}$ is countable.
6. (C) Let $\mathbb{Q}^{(\mathbb{N})}$ be the space of the finitely supported sequences, with the shift $g(a_0, a_1, \dots) = (0, a_0, a_1, \dots)$. Find a left inverse $f$ of $g$, and show that no right inverse of $g$ exists.

### Notes and history

The inequalities of this section are the content of the invariance of the dimension. For vector spaces they go back to the exchange lemma of Steinitz. The rank condition and the strong rank condition are the names of the ring theory for the rings where the inequalities hold, and the literature on noncommutative rings studies the rings where they fail.

Mathlib states each inequality over the weakest class of rings that it needs, and it states the facts on finite dimension as instances where it can. So a subspace of a finite dimensional space, or a quotient, gets its instance with no proof term. The theorem on one-sided inverses is in the form of a statement on Dedekind finite monoids, through `IsStablyFiniteRing`.

### Reference

<?reference?>
