---
title: Building bases and growing independent families
kind: theory
modules:
  - Mathlib.LinearAlgebra.Basis.Defs
  - Mathlib.LinearAlgebra.LinearIndependent.Defs
  - Mathlib.LinearAlgebra.LinearIndependent.Lemmas
explains:
  E2: [Module.Basis.ofRepr, Module.Basis.ofEquivFun, Module.Basis.map, Module.Basis.reindex, Module.Basis.ext, LinearIndependent.Maximal, linearIndependent_empty_type, linearIndependent_option, linearIndependent_finCons, linearIndependent_finSnoc, linearIndependent_finSucc]
  E1: auto
lower:
  Module.Basis.ofRepr: "the constructor of the structure Module.Basis, whose full treatment is in Section 1"
  Module.Basis.ofEquivFun: "the converse of Module.Basis.equivFun for a finite index, a constructor with a one line proof"
  Module.Basis.map: "the transport of a basis along a linear equivalence, a short construction around Module.Basis"
  Module.Basis.reindex: "the change of the index type of a basis along a bijection, a short construction around Module.Basis"
  Module.Basis.ext: "the uniqueness half of the universal property Module.Basis.constr, proved in Section 1"
  LinearIndependent.Maximal: "a definition of maximality for LinearIndependent, used by Module.Basis.maximal and the extension theorems of Section 2"
  linearIndependent_empty_type: "the base case of the inductions on linearIndependent_finCons, with a one line proof"
  linearIndependent_option: "the test for one added vector, the step that the exchange lemma mem_span_insert_exchange of Section 2 also uses"
  linearIndependent_finCons: "the form of linearIndependent_option for a tuple Fin.cons, with the same proof"
  linearIndependent_finSnoc: "the form of linearIndependent_option for a tuple Fin.snoc, with the same proof"
  linearIndependent_finSucc: "a restatement of linearIndependent_finCons for a tuple written as its head and its tail"
families: []
requires: [V07.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Building bases and growing independent families

### Overview

Section 1 defines a basis of a module $M$ over a ring $R$ as an isomorphism $M \cong R^{(\iota)}$ with the module of the finitely supported coordinate vectors. This section gives the ways to make a new basis from data that is already there, and the tests that tell when an independent family stays independent after one more vector is added.

The first part treats five constructions. A basis comes from an isomorphism with $R^{(\iota)}$, or with $R^\iota$ when $\iota$ is finite. A basis moves along a linear equivalence $M \cong M'$. A basis can change the names of its indices along a bijection $\iota \cong \iota'$. Two linear maps that agree on a basis are equal. Each construction is short, but each is in constant use, because a proof often needs a basis in a special form.

The second part treats the growth of independent families. The empty family is independent. Over a division ring, a family $v$ stays independent after one new vector $x$ is added if and only if $x$ is not in the span of $v$. This test is the step of each proof that builds a basis one vector at a time, and it is the reason why a maximal independent family spans. The section gives the test for families indexed by a type with one new point, and for tuples of a finite length, where the new vector goes at the start or at the end.

The ring $R$ is a semiring in the first part. In the second part the ring is a division ring $K$, since the test fails over $\mathbb{Z}$: the family $(2)$ in $\mathbb{Z}$ is independent, and $3 \notin 2\mathbb{Z}$, but $(2, 3)$ is not independent, because $3 \cdot 2 - 2 \cdot 3 = 0$.

### Definitions

**Definition (Basis from coordinates).** Let $\varphi : M \to R^{(\iota)}$ be a linear isomorphism. The basis defined by $\varphi$ is the family $b_i = \varphi^{-1}(e_i)$, where $e_i$ is the function that is $1$ at $i$ and $0$ elsewhere. Its coordinate map is $\varphi$.

This is the definition of Section 1 seen from the other side. A basis is the same as an isomorphism with the coordinate module, so each isomorphism gives a basis, and the vectors $b_i$ are the preimages of the standard vectors.

::: mathlib
`Module.Basis.ofRepr` · `Mathlib.LinearAlgebra.Basis.Defs`

The constructor of the structure `Module.Basis ι R M`. It takes `repr : M ≃ₗ[R] (ι →₀ R)` and gives the basis whose coordinate map is `repr`. The vector `b i` is `repr.symm (Finsupp.single i 1)`, and `Module.Basis.repr_self` states that its coordinates are `Finsupp.single i 1`.

<?decl Module.Basis.ofRepr?>
:::

**Definition (Basis from a finite coordinate map).** Let $\iota$ be finite and $\varphi : M \to R^\iota$ a linear isomorphism with the module of all functions $\iota \to R$. The basis defined by $\varphi$ is $b_i = \varphi^{-1}(e_i)$.

For a finite $\iota$, each function $\iota \to R$ has finite support, so $R^\iota = R^{(\iota)}$, and this definition is the previous one. It is the converse of the coordinate isomorphism $M \cong R^\iota$ of Section 1, and the two constructions are inverse to each other.

::: mathlib
`Module.Basis.ofEquivFun` · `Mathlib.LinearAlgebra.Basis.Defs`

The basis `Module.Basis.ofEquivFun e` for `e : M ≃ₗ[R] (ι → R)` and `[Finite ι]`. It is `Module.Basis.ofRepr` applied to `e` followed by `Finsupp.linearEquivFunOnFinite`. The lemma `Module.Basis.equivFun_ofEquivFun` gives back `e`, and `Module.Basis.coe_ofEquivFun` computes the vectors as `e.symm (Pi.single i 1)`.

<?decl Module.Basis.ofEquivFun?>
:::

**Definition (Image of a basis).** Let $(b_i)_{i \in \iota}$ be a basis of $M$ and $f : M \to M'$ a linear isomorphism. The image basis of $M'$ is the family $(f(b_i))_{i \in \iota}$. Its coordinate map is the coordinate map of $b$ composed with $f^{-1}$.

A linear isomorphism carries each linear property of $M$ to $M'$, and the image basis is the form of this fact for bases. The coordinates of $f(x)$ in the image basis are the coordinates of $x$ in $b$.

::: mathlib
`Module.Basis.map` · `Mathlib.LinearAlgebra.Basis.Defs`

The basis `b.map f : Module.Basis ι R M'` for `b : Module.Basis ι R M` and `f : M ≃ₗ[R] M'`. Its field `repr` is `f.symm.trans b.repr`, which is the lemma `Module.Basis.map_repr`, and `Module.Basis.map_apply` gives `b.map f i = f (b i)`.

<?decl Module.Basis.map?>
:::

**Definition (Reindexed basis).** Let $(b_i)_{i \in \iota}$ be a basis of $M$ and $e : \iota \to \iota'$ a bijection. The reindexed basis is the family $(b_{e^{-1}(j)})_{j \in \iota'}$.

The vectors are the same, and only their names change. The construction is needed when two bases must have the same index type, for example to compare a basis indexed by a set with a basis indexed by $\{0, \dots, n - 1\}$.

::: mathlib
`Module.Basis.reindex` · `Mathlib.LinearAlgebra.Basis.Defs`

The basis `b.reindex e : Module.Basis ι' R M` for `e : ι ≃ ι'`. The lemma `Module.Basis.reindex_apply` gives `b.reindex e i' = b (e.symm i')`, and `Module.Basis.repr_reindex` describes the coordinates. The basis `Module.Basis.reindexRange` indexes a basis by its own set of vectors.

<?decl Module.Basis.reindex?>
:::

**Definition (Maximal independent family).** Let $(v_i)_{i \in \iota}$ be a linearly independent family in $M$. It is maximal if no independent set of vectors contains its range strictly: for each set $S \subseteq M$ that contains $\{v_i\}$ and is linearly independent, $S = \{v_i\}$.

Over a division ring the maximal independent families are exactly the bases. One direction holds over each nontrivial ring. The other direction is the content of the extension theorem of Section 2, and the test of the next part is its key step.

::: mathlib
`LinearIndependent.Maximal` · `Mathlib.LinearAlgebra.LinearIndependent.Defs`

The predicate `hv.Maximal` for `hv : LinearIndependent R v`. It is stated with sets: `∀ s, LinearIndependent R ((↑) : s → M) → range v ≤ s → range v = s`. The lemma `LinearIndependent.maximal_iff` gives a form with families instead of sets, and `Module.Basis.maximal` states that a basis over a nontrivial ring is maximal.

<?decl LinearIndependent.Maximal?>
:::

### Theorems and proofs

**Theorem (Maps that agree on a basis).** Let $(b_i)_{i \in \iota}$ be a basis of $M$, and let $f_1, f_2 : M \to N$ be linear maps with $f_1(b_i) = f_2(b_i)$ for each $i$. Then $f_1 = f_2$.

*Proof.* The set $\{x \in M : f_1(x) = f_2(x)\}$ is a submodule, since $f_1$ and $f_2$ are linear. It contains each $b_i$, so it contains their span, which is $M$. $\square$

This is the uniqueness half of the universal property of a basis in Section 1. The proof uses only that the $b_i$ span $M$, so it holds for each spanning family.

::: mathlib
`Module.Basis.ext` · `Mathlib.LinearAlgebra.Basis.Defs`

The statement `(∀ i, f₁ (b i) = f₂ (b i)) → f₁ = f₂` for `f₁ f₂ : M →ₛₗ[σ] M₁`. The maps may be semilinear over a ring map `σ : R →+* R₁`, so the theorem also applies to conjugate linear maps. The form `Module.Basis.ext'` is for linear equivalences, and `Module.Basis.ext_elem` compares two vectors by their coordinates.

<?decl Module.Basis.ext?>
:::

**Proposition (Empty family).** Each family indexed by an empty type is linearly independent.

*Proof.* A finitely supported function on the empty type is the zero function, so the only linear relation is the trivial one. $\square$

::: mathlib
`linearIndependent_empty_type` · `Mathlib.LinearAlgebra.LinearIndependent.Defs`

The statement `LinearIndependent R v` for `v : ι → M` and `[IsEmpty ι]`, over each semiring. The form for the empty set of vectors is `linearIndependent_empty`. It is the start of each induction that adds one vector at a time.

<?decl linearIndependent_empty_type?>
:::

**Theorem (One more vector).** Let $K$ be a division ring, $V$ a vector space over $K$, $(v_i)_{i \in \iota}$ a family in $V$ and $x \in V$. The family $v$ with $x$ added at a new index is linearly independent if and only if $v$ is linearly independent and $x \notin \operatorname{span}\{v_i : i \in \iota\}$.

*Proof.* Suppose the larger family is independent. Then $v$ is independent, since a relation among the $v_i$ is a relation of the larger family with coefficient $0$ at $x$. If $x = \sum_i c_i v_i$, then $1 \cdot x - \sum_i c_i v_i = 0$ is a relation with coefficient $1 \neq 0$ at $x$, which is not possible. Conversely, suppose $v$ is independent and $x$ is not in the span. Let $a x + \sum_i c_i v_i = 0$. If $a \neq 0$, then $x = \sum_i (-a^{-1} c_i) v_i$ is in the span, which is not possible. So $a = 0$, then $\sum_i c_i v_i = 0$, and each $c_i = 0$ because $v$ is independent. $\square$

The proof divides by $a$, and this is where it needs a division ring. The example of the overview shows that the converse fails over $\mathbb{Z}$.

::: mathlib
`linearIndependent_option` · `Mathlib.LinearAlgebra.LinearIndependent.Lemmas`

The statement `LinearIndependent K v ↔ LinearIndependent K (v ∘ some) ∧ v none ∉ span K (range (v ∘ some))` for `v : Option ι → V`. The type `Option ι` is `ι` with one new point `none`. The form `linearIndependent_option'` takes the family and the new vector apart, and `LinearIndependent.option` is the direction that builds the larger family.

<?decl linearIndependent_option?>
:::

**Corollary (Tuples).** Let $K$ be a division ring, $v_0, \dots, v_{n-1} \in V$ and $x \in V$. Each of the tuples $(x, v_0, \dots, v_{n-1})$ and $(v_0, \dots, v_{n-1}, x)$ is linearly independent if and only if $(v_0, \dots, v_{n-1})$ is linearly independent and $x \notin \operatorname{span}\{v_0, \dots, v_{n-1}\}$. In particular, a tuple $(w_0, \dots, w_n)$ is independent if and only if $(w_1, \dots, w_n)$ is independent and $w_0$ is not in its span.

*Proof.* The index set $\{0, \dots, n\}$ is the set $\{0, \dots, n - 1\}$ with one new point, either $0$ with a shift of the other indices or $n$. Linear independence does not change when the indices are renamed along a bijection, since the relations correspond. So the theorem on one more vector gives the first two claims. For the last claim, write $(w_0, \dots, w_n)$ as $w_0$ followed by the tail $(w_1, \dots, w_n)$, and apply the first claim. $\square$

By induction on $n$, the corollary gives a test for a finite list: $(w_0, \dots, w_{n-1})$ is independent if and only if no $w_k$ is in the span of the vectors that come after it in the list.

::: mathlib
`linearIndependent_finCons` · `Mathlib.LinearAlgebra.LinearIndependent.Lemmas`

The statement `LinearIndependent K (Fin.cons x v) ↔ LinearIndependent K v ∧ x ∉ span K (range v)` for `v : Fin n → V`. The tuple `Fin.cons x v : Fin (n + 1) → V` puts `x` at the index `0`.

<?decl linearIndependent_finCons?>
:::

::: mathlib
`linearIndependent_finSnoc` · `Mathlib.LinearAlgebra.LinearIndependent.Lemmas`

The same statement for `Fin.snoc v x`, which puts `x` at the last index `Fin.last n`. Use it when a proof adds the vectors in their order.

<?decl linearIndependent_finSnoc?>
:::

::: mathlib
`linearIndependent_finSucc` · `Mathlib.LinearAlgebra.LinearIndependent.Lemmas`

The statement `LinearIndependent K v ↔ LinearIndependent K (Fin.tail v) ∧ v 0 ∉ span K (range (Fin.tail v))` for `v : Fin (n + 1) → V`. The tuple `Fin.tail v` drops the first entry. The form `linearIndependent_finSucc'` tests the last entry.

<?decl linearIndependent_finSucc?>
:::

**Corollary (Maximal families span).** Over a division ring $K$, a maximal linearly independent family $(v_i)_{i \in \iota}$ in $V$ spans $V$, so it is a basis.

*Proof.* Let $x \in V$, and suppose $x \notin \operatorname{span}\{v_i\}$. By the theorem on one more vector, the set $\{v_i\} \cup \{x\}$ is linearly independent. It contains $\{v_i\}$ strictly, since $x$ is not in the span and so is not one of the $v_i$. This contradicts maximality. $\square$

### Examples

**Example (A test vector by vector).** In $\mathbb{Q}^3$, let $w_0 = (1, 1, 1)$, $w_1 = (1, 1, 0)$ and $w_2 = (1, 0, 0)$. The vector $w_2$ is not zero, so $(w_2)$ is independent. The span of $w_2$ is the set of the vectors $(a, 0, 0)$, and $w_1$ is not in it, so $(w_1, w_2)$ is independent. The span of $w_1$ and $w_2$ is the set of the vectors $(a, b, 0)$, and $w_0$ is not in it, so $(w_0, w_1, w_2)$ is independent by the corollary on tuples. They form a basis of $\mathbb{Q}^3$, since the standard vectors are in their span: $e_0 = w_2$, $e_1 = w_1 - w_2$ and $e_2 = w_0 - w_1$.

**Example (A dependent list).** In $\mathbb{Q}^2$, let $w_0 = (1, 2)$, $w_1 = (0, 1)$ and $w_2 = (1, 0)$. The pair $(w_1, w_2)$ is the standard basis, so its span is $\mathbb{Q}^2$, and $w_0$ is in it. So $(w_0, w_1, w_2)$ is not independent. The relation is $w_0 - 2 w_1 - w_2 = 0$.

**Example (Image of a basis).** Let $f : \mathbb{Q}^2 \to \mathbb{Q}^2$ be $f(a, b) = (a + b, b)$. It is a linear isomorphism with inverse $(a, b) \mapsto (a - b, b)$. The image of the standard basis $e_0 = (1, 0)$, $e_1 = (0, 1)$ is the basis $f(e_0) = (1, 0)$, $f(e_1) = (1, 1)$. The coordinates of $(3, 2)$ in the image basis are the coordinates of $f^{-1}(3, 2) = (1, 2)$ in the standard basis, so $(3, 2) = 1 \cdot (1, 0) + 2 \cdot (1, 1)$.

**Example (Reindexing).** Let $\sigma$ be the bijection of $\{0, 1\}$ that exchanges $0$ and $1$. The standard basis $(e_0, e_1)$ of $\mathbb{Q}^2$ reindexed along $\sigma$ is the basis $(e_1, e_0)$. Its coordinate map sends $(a, b)$ to $(b, a)$. The set of the vectors is the same, but the coordinates change.

**Example (A map fixed by two values).** A linear map $f : \mathbb{Q}^2 \to \mathbb{Q}^3$ with $f(1, 0) = (1, 0, 1)$ and $f(1, 1) = (0, 2, 2)$ is unique, since $(1, 0)$ and $(1, 1)$ form a basis. From $(0, 1) = (1, 1) - (1, 0)$, it follows that $f(a, b) = a (1, 0, 1) + b (-1, 2, 1) = (a - b, 2b, a + b)$.

### The library around it

- `Module.Basis.mk`: the basis made from an independent family `v` and a proof that `v` spans. It is the form of a basis that the textbook definition gives, and it is at the depth of Section 1.
- `Module.Basis.mkFinCons`: a basis of a submodule indexed by `Fin (n + 1)`, made from a basis indexed by `Fin n` of a smaller submodule and one new vector. Section 4 lists it with the other constructions.
- `Module.Basis.reindexRange`: the basis indexed by the set of its own vectors. It is useful when a proof must treat a basis as a set.
- `Module.Basis.indexEquiv`: a bijection between the index types of two bases of the same module, over a ring with invariant basis number. With `Module.Basis.reindex`, it lets a proof move to one index type.
- `linearIndepOn_insert`: the test of one more vector for a family restricted to a set `s` and an index `a ∉ s`.
- `linearIndependent_fin2`: a pair `f` is independent over a division ring if and only if `f 1 ≠ 0` and no multiple of `f 1` is `f 0`.
- `exists_maximal_linearIndepOn`: each family `v` over a ring has an independent subfamily indexed by a set `s` such that, for each `i ∉ s`, a nonzero multiple `a • v i` is in the span of the subfamily. It is the form of the lemma of Zorn that Section 2 uses for the existence of bases.
- `Module.Basis.maximal`: a basis over a nontrivial ring is a maximal independent family. The converse is false over $\mathbb{Z}$: the family $(2)$ is maximal in $\mathbb{Z}$, but it does not span.

### Exercises

1. (A) Show that the vectors $(1, 2, 3)$, $(0, 1, 2)$ and $(0, 0, 1)$ are linearly independent in $\mathbb{Q}^3$ with the corollary on tuples.
2. (A) Let $b$ be a basis of $M$ and $f : M \to M'$ a linear isomorphism. Show that the coordinates of $f(x)$ in the image basis are the coordinates of $x$ in $b$.
3. (A) Let $(b_0, b_1)$ be a basis of $M$, and let $f, g : M \to M$ be linear with $f(b_0) = g(b_0) = b_1$ and $f(b_1) = g(b_1) = b_0$. Show that $f = g$ and $f \circ f = \operatorname{id}$.
4. (B) Show that the family $(2)$ is a maximal linearly independent family in the $\mathbb{Z}$-module $\mathbb{Z}$, and that it does not span $\mathbb{Z}$. Explain which step of the proof that maximal families span fails.
5. (B) Let $K$ be a division ring and $w_0, \dots, w_{n-1} \in V$. Show by induction on $n$ that the tuple is independent if and only if $w_k \notin \operatorname{span}\{w_{k+1}, \dots, w_{n-1}\}$ for each $k$.
6. (B) Let $\iota$ be finite and $\varphi : M \to R^\iota$ a linear isomorphism. Show that the coordinate isomorphism of the basis defined by $\varphi$ is $\varphi$.
7. (C) Let $V$ be a vector space over a division ring, with a finite spanning family $(w_1, \dots, w_m)$. Use the test of one more vector to show that a sub-list of the $w_j$ is a basis of $V$. Hint: take the vectors one at a time, and keep $w_j$ if it is not in the span of the vectors kept before it.

### Notes and history

The test of one more vector is the step of the classical proof that each finitely generated vector space has a basis: start with the empty family, and add the generators that are not yet in the span. The proof of Section 2 for spaces of each dimension replaces this induction by the lemma of Zorn, and the step that remains is the corollary on maximal families.

Mathlib states the test for three kinds of index. The type `Option ι` adds one point to each type. The tuples `Fin.cons` and `Fin.snoc` add a first or a last entry to a list of a finite length. Each form fits a different kind of induction, so each is a separate lemma. The constructions `Module.Basis.map` and `Module.Basis.reindex` change the data of a basis, and their lemmas with the suffix `_apply` give the new vectors, so the simplifier can compute with them.

### Reference

<?reference?>
