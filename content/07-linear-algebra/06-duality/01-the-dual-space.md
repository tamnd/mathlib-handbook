---
title: The dual space and the dual basis
kind: theory
modules:
  - Mathlib.LinearAlgebra.Dual.Defs
  - Mathlib.LinearAlgebra.Dual.Basis
  - Mathlib.LinearAlgebra.Dual.BaseChange
explains:
  E3: [Module.Dual, Module.Basis.dualBasis, Module.Dual.eval, Module.evalEquiv]
  E2: [Module.Basis.dualBasis_apply_self, Module.Basis.dualBasis_repr, Module.Basis.coe_dualBasis, Module.Basis.coord, Module.Basis.toDual, Module.Basis.toDualEquiv, Module.Dual.eval_apply, Module.IsReflexive, Module.Basis.sum_dual_apply_smul_coord, Module.DualBases.basis, Module.DualBases.coe_basis, Module.DualBases.coe_dualBasis, Module.mapEvalEquiv, LinearEquiv.dualMap]
  E1: auto
lower:
  Module.Basis.toDual: "the map from M to its dual given by a basis, a basis-dependent companion of the canonical map Module.Dual.eval; its main use is Module.Basis.toDualEquiv"
  Module.Basis.toDualEquiv: "the finite-basis form of Module.Basis.toDual, a direct consequence of the dual basis theorem for Module.Basis.dualBasis"
  Module.DualBases.basis: "a test that recognizes a basis from a dual family of functionals; the section treats the dual basis Module.Basis.dualBasis in full"
  Module.DualBases.coe_basis: "the API of the definition Module.DualBases.basis: it gives the vectors of the basis"
  Module.DualBases.coe_dualBasis: "the converse of Module.Basis.coe_dualBasis for a dual pair with a finite index type"
  Module.mapEvalEquiv: "the form of the canonical isomorphism Module.evalEquiv on the lattice of submodules"
  LinearEquiv.dualMap: "the form of LinearMap.dualMap for a linear equivalence"
  Module.Basis.coord: "A coordinate of Module.Basis.repr seen as a linear functional. The section treats Module.Basis.dualBasis, built from these functionals, in full."
families: []
requires: [V07.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The dual space and the dual basis

### Overview

A linear functional on a vector space $V$ over $K$ is a linear map $V \to K$. Examples are the coordinate functions in a basis, the trace of a matrix, the evaluation of a polynomial at a point, and the integral of a continuous function. The functionals form a vector space $V^*$, the dual space. This section constructs the dual basis of a basis, proves $\dim V^* = \dim V$ in finite dimension, shows that the equality fails in infinite dimension, and proves that the evaluation $V \to V^{**}$ is an isomorphism in finite dimension.

### Definitions

**Definition (Dual space).** For a module $M$ over a commutative ring $R$, the dual $M^* = \operatorname{Hom}_R(M, R)$ is the module of the linear maps $M \to R$, with the pointwise operations.

::: mathlib
`Module.Dual` · `Mathlib.LinearAlgebra.Dual.Defs`

The dual module `Module.Dual R M`, an abbreviation for `M →ₗ[R] R`. So each lemma on linear maps applies to a functional.

<?decl Module.Dual?>
:::

**Definition (Coordinate functionals).** Let $b = (b_i)_{i \in I}$ be a basis of $M$. Each $x \in M$ is a unique combination $x = \sum_i c_i b_i$. The coordinate functional $b_i^*$ sends $x$ to $c_i$. It is linear and satisfies $b_i^*(b_j) = \delta_{ij}$, which is $1$ if $i = j$ and $0$ otherwise.

::: mathlib
`Module.Basis.coord` · `Mathlib.LinearAlgebra.Basis.Defs`

The coordinate functional `b.coord i : M →ₗ[R] R`, defined from the coordinates `b.repr x i`. It exists for each basis, finite or not.

<?decl Module.Basis.coord?>
:::

**Definition (Dual basis).** If $I$ is finite, the family $(b_i^*)_{i \in I}$ is a basis of $M^*$, by the theorem below. It is the dual basis of $b$.

::: mathlib
`Module.Basis.dualBasis` · `Mathlib.LinearAlgebra.Dual.Basis`

The dual basis `b.dualBasis : Basis ι R (Dual R M)` of a basis with a finite index type.

<?decl Module.Basis.dualBasis?>
:::

::: mathlib
`Module.Basis.coe_dualBasis` · `Mathlib.LinearAlgebra.Dual.Basis`

The elements of the dual basis are the coordinate functionals: `⇑b.dualBasis = b.coord`.

<?decl Module.Basis.coe_dualBasis?>
:::

::: mathlib
`Module.Basis.dualBasis_apply_self` · `Mathlib.LinearAlgebra.Dual.Basis`

The defining property `b.dualBasis i (b j) = if j = i then 1 else 0`.

<?decl Module.Basis.dualBasis_apply_self?>
:::

**Definition (Evaluation).** The evaluation map $\operatorname{ev} : M \to M^{**}$ sends $x$ to the functional $\varphi \mapsto \varphi(x)$ on $M^*$. It is linear, and it needs no choice of a basis.

::: mathlib
`Module.Dual.eval` · `Mathlib.LinearAlgebra.Dual.Defs`

The evaluation `Dual.eval R M : M →ₗ[R] Dual R (Dual R M)`.

<?decl Module.Dual.eval?>
:::

::: mathlib
`Module.Dual.eval_apply` · `Mathlib.LinearAlgebra.Dual.Defs`

The formula `Dual.eval R M v a = a v`.

<?decl Module.Dual.eval_apply?>
:::

### Theorems and proofs

**Theorem (Dual basis).** Let $b_1, \dots, b_n$ be a finite basis of $M$. Then $b_1^*, \dots, b_n^*$ is a basis of $M^*$, and each $\varphi \in M^*$ has the expansion $\varphi = \sum_i \varphi(b_i) \, b_i^*$. In particular, $M^*$ is free of rank $n$, and $\dim V^* = \dim V$ for a space of finite dimension.

*Proof.* Spanning: both sides of the expansion are linear and agree on each $b_j$, since $\sum_i \varphi(b_i) b_i^*(b_j) = \varphi(b_j)$. A linear map is determined by its values on a basis, so they are equal. Independence: if $\sum_i c_i b_i^* = 0$, apply it to $b_j$ to get $c_j = 0$. $\square$

::: mathlib
`Module.Basis.sum_dual_apply_smul_coord` · `Mathlib.LinearAlgebra.Dual.Basis`

The expansion `∑ x, f (b x) • b.coord x = f` of a functional in the coordinate functionals.

<?decl Module.Basis.sum_dual_apply_smul_coord?>
:::

::: mathlib
`Module.Basis.dualBasis_repr` · `Mathlib.LinearAlgebra.Dual.Basis`

The coordinates of a functional in the dual basis: `b.dualBasis.repr l i = l (b i)`.

<?decl Module.Basis.dualBasis_repr?>
:::

**Theorem (Isomorphism with the dual).** With a finite basis $b$, the linear map $M \to M^*$ that sends $b_i$ to $b_i^*$ is an isomorphism.

*Proof.* It sends a basis to a basis. $\square$

This isomorphism depends on the basis. For $V = K$ with the basis $(1)$, it sends $1$ to the identity functional. With the basis $(2)$ over $\mathbb{Q}$, it sends $2$ to the functional $x \mapsto x/2$, so it sends $1$ to $x \mapsto x/4$. The two isomorphisms differ.

::: mathlib
`Module.Basis.toDual` · `Mathlib.LinearAlgebra.Dual.Basis`

The map `b.toDual : M →ₗ[R] Dual R M` that sends `b i` to `b.coord i`. It is defined for each basis, and it is injective.

<?decl Module.Basis.toDual?>
:::

::: mathlib
`Module.Basis.toDualEquiv` · `Mathlib.LinearAlgebra.Dual.Basis`

For a finite basis, `b.toDual` as a linear equivalence `M ≃ₗ[R] Dual R M`.

<?decl Module.Basis.toDualEquiv?>
:::

A basis gives a dual family. The converse also holds: a family of vectors with a dual family of functionals is a basis. This test is useful when the functionals are known first, as for the Lagrange polynomials of the examples.

**Definition (Dual pair).** Let $(e_i)_{i \in I}$ be vectors of $M$ and $(\varepsilon_i)_{i \in I}$ functionals on $M$. They form a dual pair if $\varepsilon_i(e_j) = \delta_{ij}$, if the $\varepsilon_i$ separate the points of $M$, and if for each $m \in M$ only finitely many $\varepsilon_i(m)$ are nonzero. A dual pair gives a basis of $M$, in which the coordinate of $m$ at $i$ is $\varepsilon_i(m)$.

**Proposition.** For a dual pair $(e, \varepsilon)$, the vectors of this basis are the $e_i$.

**Proposition.** For a dual pair $(e, \varepsilon)$ with a finite index set, the dual basis of this basis is $(\varepsilon_i)$.

*Proof.* Let $m \in M$ and put $m' = \sum_i \varepsilon_i(m) e_i$, a finite sum. Then $\varepsilon_j(m') = \varepsilon_j(m)$ for each $j$, so $m = m'$, because the functionals separate the points. So the $e_i$ span $M$. If $\sum_i c_i e_i = 0$, apply $\varepsilon_j$ to get $c_j = 0$. So $(e_i)$ is a basis, and the coordinate functional $e_i^*$ is $\varepsilon_i$. For a finite index set, the coordinate functionals are the dual basis. $\square$

::: mathlib
`Module.DualBases.basis` · `Mathlib.LinearAlgebra.Dual.Basis`

The basis `h.basis` built from a proof `h : Module.DualBases e ε` of the four conditions. The coordinates are `Module.DualBases.coeffs`, with the value `ε i m` at `i`.

<?decl Module.DualBases.basis?>
:::

- `Module.DualBases.coe_basis`: the vectors of `h.basis` are the family `e`.
- `Module.DualBases.coe_dualBasis`: for a finite index type, the dual basis of `h.basis` is the family `ε`.

**Theorem (Double dual).** For a space $V$ of finite dimension, the evaluation $V \to V^{**}$ is an isomorphism.

*Proof.* Injective: let $x \neq 0$. Extend $x$ to a basis $x = b_1, b_2, \dots, b_n$ by Chapter 2. Then $b_1^*(x) = 1$, so $\operatorname{ev}(x) \neq 0$. By the theorem on the dual basis applied twice, $\dim V^{**} = \dim V^* = \dim V$. An injective linear map between spaces of the same finite dimension is an isomorphism, by rank-nullity. $\square$

The proof of injectivity works in each dimension. Only the surjectivity needs finite dimension.

::: mathlib
`Module.IsReflexive` · `Mathlib.LinearAlgebra.Dual.Defs`

The class of the modules for which `Dual.eval` is bijective. Each free module of finite rank has an instance, and so each space of finite dimension.

<?decl Module.IsReflexive?>
:::

**Definition (Reflexive module and the canonical isomorphism).** A module $M$ over a commutative ring $R$ is reflexive if the evaluation $\operatorname{ev} : M \to M^{**}$ is bijective. Then $\operatorname{ev}$ is an isomorphism of modules, the canonical isomorphism $M \cong M^{**}$. Its inverse sends $g \in M^{**}$ to the unique $x \in M$ with $\varphi(x) = g(\varphi)$ for each $\varphi \in M^*$.

The motivation is the theorem above: a space of finite dimension and its double dual are isomorphic, and the isomorphism needs no basis. The definition gives this isomorphism a name for each module where it exists. The first properties are these:

1. A free module $M$ of finite rank $n$ is reflexive. Proof: let $b_1, \dots, b_n$ be a basis, $b^*$ its dual basis and $b^{**}$ the dual basis of $b^*$. Then $\operatorname{ev}(b_j)(b_i^*) = b_i^*(b_j) = \delta_{ij} = b_j^{**}(b_i^*)$. So $\operatorname{ev}(b_j) = b_j^{**}$, and $\operatorname{ev}$ sends a basis to a basis.
2. The inverse satisfies $\varphi(\operatorname{ev}^{-1}(g)) = g(\varphi)$, by the definition of $\operatorname{ev}$ applied to $x = \operatorname{ev}^{-1}(g)$.
3. The isomorphism commutes with linear maps: for $f : M \to N$ and $x \in M$, $f^{**}(\operatorname{ev}_M(x)) = \operatorname{ev}_N(f(x))$, where $f^{**}$ is the dual of the dual map of Section 2. Proof: for $\psi \in N^*$, both sides take the value $\psi(f(x))$ at $\psi$.

::: mathlib
`Module.evalEquiv` · `Mathlib.LinearAlgebra.Dual.Defs`

For a module with the class `Module.IsReflexive`, the evaluation as a linear equivalence `Module.evalEquiv R M : M ≃ₗ[R] Dual R (Dual R M)`. It is canonical: no basis enters its definition. The lemma `Module.evalEquiv_apply` says that it is `Dual.eval`, property 2 is `Module.apply_evalEquiv_symm_apply`, and property 3 is `Module.Dual.eval_naturality`.

<?decl Module.evalEquiv?>
:::

**Definition (Submodules of the double dual).** For a reflexive module $M$, the map $W \mapsto \operatorname{ev}(W)$ is an isomorphism of ordered sets from the submodules of $M$ to the submodules of $M^{**}$. It carries a statement about the subspaces of $V^{**}$ back to the subspaces of $V$.

::: mathlib
`Module.mapEvalEquiv` · `Mathlib.LinearAlgebra.Dual.Defs`

The order isomorphism `Module.mapEvalEquiv R M : Submodule R M ≃o Submodule R (Dual R (Dual R M))` for a module with `Module.IsReflexive`. By `Module.mapEvalEquiv_apply`, it sends `W` to `W.map (Dual.eval R M)`.

<?decl Module.mapEvalEquiv?>
:::

**Definition (Dual of an isomorphism).** For a linear isomorphism $f : M_1 \to M_2$, the map $f^* : M_2^* \to M_1^*$, $\psi \mapsto \psi \circ f$, is a linear isomorphism with the inverse $(f^{-1})^*$. Section 2 treats the dual map $f^*$ of a general linear map.

*Proof.* For $\psi \in M_2^*$, $(f^{-1})^*(f^*(\psi)) = \psi \circ f \circ f^{-1} = \psi$, and in the same way $f^*((f^{-1})^*(\varphi)) = \varphi$. $\square$

::: mathlib
`LinearEquiv.dualMap` · `Mathlib.LinearAlgebra.Dual.Defs`

For `f : M₁ ≃ₗ[R] M₂`, the equivalence `f.dualMap : Dual R M₂ ≃ₗ[R] Dual R M₁`. The value is `LinearEquiv.dualMap_apply`, `(f.dualMap g) x = g (f x)`, and the inverse is `LinearEquiv.dualMap_symm`.

<?decl LinearEquiv.dualMap?>
:::

### Examples

**Example (A dual basis in $\mathbb{Q}^2$).** Let $b_1 = (1, 1)$ and $b_2 = (1, -1)$. A vector $(x, y)$ is $\tfrac{x + y}{2} b_1 + \tfrac{x - y}{2} b_2$. So $b_1^*(x, y) = \tfrac{x + y}{2}$ and $b_2^*(x, y) = \tfrac{x - y}{2}$. Check: $b_1^*(b_1) = 1$, $b_1^*(b_2) = 0$, $b_2^*(b_1) = 0$, $b_2^*(b_2) = 1$. The first coordinate functional of the standard basis, $e_1^*(x, y) = x$, is not $b_1^*$, although $b_1$ has the first coordinate $1$: the functional $b_1^*$ depends on the whole basis, not only on $b_1$.

**Example (A dual basis by matrix inversion).** In $K^n$, write the basis vectors $b_j$ as the columns of an invertible matrix $P$. A functional is a row vector $\varphi$, with $\varphi(x) = \varphi x$. The conditions $b_i^*(b_j) = \delta_{ij}$ say that the rows of the matrix $Q$ with the rows $b_i^*$ satisfy $Q P = I$. So the dual basis is formed by the rows of $P^{-1}$. For the last example, $P = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ and $P^{-1} = \tfrac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, whose rows are $b_1^*$ and $b_2^*$.

**Example (Evaluation at points).** Let $V$ be the space of the polynomials of degree at most $2$ over $\mathbb{Q}$, and $\operatorname{ev}_a(p) = p(a)$. The functionals $\operatorname{ev}_0, \operatorname{ev}_1, \operatorname{ev}_2$ are a basis of $V^*$. They are the dual basis of the Lagrange polynomials $L_0 = \tfrac{(X - 1)(X - 2)}{2}$, $L_1 = -X(X - 2)$, $L_2 = \tfrac{X(X - 1)}{2}$, since $L_i(j) = \delta_{ij}$. The expansion of a functional reads $\varphi = \varphi(L_0) \operatorname{ev}_0 + \varphi(L_1) \operatorname{ev}_1 + \varphi(L_2) \operatorname{ev}_2$. For $\varphi(p) = \int_0^2 p$: $\varphi(L_0) = \tfrac13$, $\varphi(L_1) = \tfrac43$, $\varphi(L_2) = \tfrac13$, which is the rule of Simpson, exact for the degree at most $2$.

**Example (The double dual of $\mathbb{Q}^2$).** Let $V = \mathbb{Q}^2$ with the standard basis $e_1, e_2$ and the dual basis $e_1^*, e_2^*$. An element $g \in V^{**}$ is determined by the two numbers $g(e_1^*)$ and $g(e_2^*)$. The inverse of the canonical isomorphism sends $g$ to $x = (g(e_1^*), g(e_2^*))$, since $e_i^*(x) = g(e_i^*)$, as property 2 says. For example, let $g(\varphi) = \varphi(1, 0) + 2 \varphi(0, 1)$. Then $\operatorname{ev}^{-1}(g) = (1, 2)$, and indeed $g(\varphi) = \varphi(1, 2)$ by the linearity of $\varphi$.

**Example (The inverse in the basis $(1, 1)$, $(1, -1)$).** Let $b_1 = (1, 1)$ and $b_2 = (1, -1)$ in $\mathbb{Q}^2$, with the dual basis of the first example, and let $g = b_1^{**}$, the element of $V^{**}$ with $g(b_1^*) = 1$ and $g(b_2^*) = 0$. By property 1, $\operatorname{ev}^{-1}(g) = b_1$. Check with property 2: $b_1^*(b_1) = 1 = g(b_1^*)$ and $b_2^*(b_1) = 0 = g(b_2^*)$. The result does not depend on the basis that is used to compute it. In the standard dual basis, $e_1^* = b_1^* + b_2^*$ and $e_2^* = b_1^* - b_2^*$, since $x = \tfrac{x + y}{2} + \tfrac{x - y}{2}$ and $y = \tfrac{x + y}{2} - \tfrac{x - y}{2}$. So $g(e_1^*) = 1$ and $g(e_2^*) = 1$, and the first example gives again $\operatorname{ev}^{-1}(g) = (1, 1) = b_1$.

**Counterexample (Infinite dimension).** Let $V = K[X]$, with the basis $1, X, X^2, \dots$. A functional is determined by its values on this basis, and the values can be arbitrary. So $V^* \cong K^{\mathbb{N}}$, the space of all sequences. The coordinate functionals $e_k^*$ span only the sequences with finitely many nonzero terms, so they are not a basis of $V^*$. For $K = \mathbb{Q}$, $V$ is countable and $V^*$ is not, so $V \not\cong V^*$. Also $\operatorname{ev} : V \to V^{**}$ is not surjective.

### The library around it

The definitions are in `Mathlib.LinearAlgebra.Dual.Defs`, and the dual bases in `Mathlib.LinearAlgebra.Dual.Basis`. The file `Mathlib.LinearAlgebra.Dual.Lemmas` has the results that need a field, such as `Subspace.dual_finrank_eq`. The general notion of a dual pair of bases is `Module.DualBases`. For the matrices of $K^n$, `dotProductEquiv` identifies $K^n$ with its dual by the dot product.

The file `Mathlib.LinearAlgebra.Dual.BaseChange` compares the dual with a change of the ring of scalars. For an $R$-algebra $A$, a linear form $f$ on $V$ gives the linear form `Module.Dual.baseChange A f` on $A \otimes_R V$, with $a \otimes v \mapsto f(v) a$ (`Module.Dual.baseChange_apply_tmul`). When $V$ is free of finite rank, these forms span the dual: `IsBaseChange.toDualBaseChange` is the linear equivalence $A \otimes_R V^* \simeq (A \otimes_R V)^*$, and `IsBaseChange.dual` says that the dual of a base change is the base change of the dual. A linear equivalence $V \simeq W$ gives the equivalence `Module.Dual.congr` of the duals. The tensor products are in Volume 8.

Common errors of a learner:

- `Module.Dual R M` is `M →ₗ[R] R`, so a functional is applied as a function: `φ x`.
- `b.toDual` depends on `b`. For a canonical statement, use `Dual.eval` or the dual map of the next section.

### Exercises

1. (A) Find the dual basis of $(1, 0, 0)$, $(1, 1, 0)$, $(1, 1, 1)$ in $\mathbb{Q}^3$. Hint: invert the matrix with these columns.
2. (A) Show that the trace is a nonzero functional on $M_n(K)$, and find its expansion in the dual basis of the matrix units $E_{ij}$.
3. (A) Show that for $x \neq y$ in a vector space there is a functional $\varphi$ with $\varphi(x) \neq \varphi(y)$.
4. (B) Let $a_0, \dots, a_n$ be distinct in $K$. Show that $\operatorname{ev}_{a_0}, \dots, \operatorname{ev}_{a_n}$ are a basis of the dual of the polynomials of degree at most $n$. Hint: the Vandermonde determinant of Chapter 4.
5. (B) Show that the double dual isomorphism commutes with linear maps: $f^{**} \circ \operatorname{ev}_V = \operatorname{ev}_W \circ f$, with the dual maps of the next section.
6. (A) Let $g \in (\mathbb{Q}^3)^{**}$ with $g(e_1^*) = 2$, $g(e_2^*) = 0$ and $g(e_3^*) = -1$. Find $\operatorname{ev}^{-1}(g)$, and check property 2 for the functional $\varphi(x) = x_1 + x_2 + x_3$.
7. (C) Show that $\mathbb{Z}/2$ is a $\mathbb{Z}$-module with dual $0$. Conclude that the evaluation map need not be injective over a ring.

### Notes and history

Dual spaces arose in the projective geometry of the nineteenth century, where the points and the hyperplanes are dual. In analysis, the dual of a normed space became central with the work of Riesz, Hahn and Banach in the 1910s and 1920s. The double dual and its canonical isomorphism were the motivating example of a natural transformation for Eilenberg and Mac Lane in 1945: the isomorphism $V \cong V^*$ depends on a basis, and the isomorphism $V \cong V^{**}$ does not.

The class `Module.IsReflexive` records the isomorphism with the double dual without a fixed basis.

### Reference

<?reference?>
