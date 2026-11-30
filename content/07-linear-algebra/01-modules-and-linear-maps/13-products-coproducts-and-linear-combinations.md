---
title: Products, coproducts and linear combinations
kind: theory
modules:
  - Mathlib.LinearAlgebra.Prod
  - Mathlib.LinearAlgebra.Pi
  - Mathlib.Algebra.Module.Pi
  - Mathlib.LinearAlgebra.Finsupp.LinearCombination
explains:
  E2: [LinearMap.fst, LinearMap.snd, LinearMap.inl, LinearMap.inr, LinearMap.prod, LinearMap.prodMap, LinearMap.proj, LinearMap.single, LinearMap.diag, LinearMap.pi, LinearMap.piMap, LinearEquiv.prodUnique, LinearEquiv.uniqueProd, LinearEquiv.skewProd, Fintype.linearCombination, Finsupp.linearCombinationOn]
  E1: auto
lower:
  LinearMap.fst: "a structure map of the product module Prod.instModule, the API of the product"
  LinearMap.snd: "a structure map of the product module Prod.instModule, the API of the product"
  LinearMap.inl: "a structure map of the product module Prod.instModule, seen as a coproduct with LinearMap.coprod"
  LinearMap.inr: "a structure map of the product module Prod.instModule, seen as a coproduct with LinearMap.coprod"
  LinearMap.prod: "the map of the universal property of the product Prod.instModule, the dual of LinearMap.coprod"
  LinearMap.prodMap: "the product of two maps, a special case of LinearMap.prod composed with LinearMap.fst and LinearMap.snd"
  LinearMap.proj: "a structure map of the product of a family of modules, the form of LinearMap.fst for a family"
  LinearMap.single: "a structure map of the product of a family of modules, the form of LinearMap.inl for a family"
  LinearMap.diag: "the composition of LinearMap.single and LinearMap.proj: the identity for equal indices and zero otherwise"
  LinearMap.pi: "the map of the universal property of the product of a family, the form of LinearMap.prod for a family"
  LinearMap.piMap: "the product of a family of maps, the form of LinearMap.prodMap for a family"
  LinearEquiv.prodUnique: "a canonical equivalence of the product Prod.instModule with the zero module as the second factor"
  LinearEquiv.uniqueProd: "a canonical equivalence of the product Prod.instModule with the zero module as the first factor"
  LinearEquiv.skewProd: "a triangular change of coordinates on a product, a construction of the API of LinearEquiv"
  Fintype.linearCombination: "the form of Finsupp.linearCombination for a finite index type and coefficients in a function type"
  Finsupp.linearCombinationOn: "the corestriction of Finsupp.linearCombination to the span, with the coefficients supported on a set"
families: []
requires: [V04, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products, coproducts and linear combinations

### Overview

Section 11 builds the product $M \times N$ of two modules, with the operations in each component. This section studies the linear maps that come with a product. There are four of them: two projections out of $M \times N$ and two injections into it. With these maps the product has two universal properties. A linear map into $M \times N$ is the same as a pair of linear maps into $M$ and into $N$. A linear map out of $M \times N$ is the same as a pair of linear maps out of $M$ and out of $N$. So the product of two modules is also their coproduct. This is a special feature of modules: for sets or for groups, the product and the coproduct are different objects.

The same holds for a family $(\varphi_i)_{i \in \iota}$ of modules, with one difference. The product $\prod_i \varphi_i$ always has the first universal property. It has the second one only when $\iota$ is finite. For an infinite family, the coproduct is the module of the families of finite support of Section 9.

The last part of the section connects products with linear combinations. A finite family of vectors $v_1, \dots, v_n$ of $M$ gives the linear map $R^n \to M$, $c \mapsto c_1 v_1 + \dots + c_n v_n$. It is the map out of the coproduct $R^n$ that sends the $i$-th standard vector to $v_i$. Its range is the span of the family, its kernel is the module of the linear relations between the $v_i$, and Chapter 2 defines a basis as a family for which this map is bijective.

### Definitions

**Definition (Projections and injections of a product).** Let $M$ and $N$ be modules over $R$. The projections are $\mathrm{fst} : M \times N \to M$, $(x, y) \mapsto x$, and $\mathrm{snd} : M \times N \to N$, $(x, y) \mapsto y$. The injections are $\mathrm{inl} : M \to M \times N$, $x \mapsto (x, 0)$, and $\mathrm{inr} : N \to M \times N$, $y \mapsto (0, y)$.

All four maps are linear, because the operations of $M \times N$ act in each component. They satisfy $\mathrm{fst} \circ \mathrm{inl} = \operatorname{id}_M$, $\mathrm{snd} \circ \mathrm{inr} = \operatorname{id}_N$, $\mathrm{snd} \circ \mathrm{inl} = 0$, $\mathrm{fst} \circ \mathrm{inr} = 0$ and $\mathrm{inl} \circ \mathrm{fst} + \mathrm{inr} \circ \mathrm{snd} = \operatorname{id}_{M \times N}$. The last identity says $(x, y) = (x, 0) + (0, y)$.

**Definition (Pair of maps into a product).** Let $f : P \to M$ and $g : P \to N$ be linear. The pair of $f$ and $g$ is the linear map $(f, g) : P \to M \times N$, $z \mapsto (f(z), g(z))$.

**Definition (Product of two maps).** Let $f : M \to M'$ and $g : N \to N'$ be linear. The product map is $f \times g : M \times N \to M' \times N'$, $(x, y) \mapsto (f(x), g(y))$.

The product map is the pair $(f \circ \mathrm{fst}, g \circ \mathrm{snd})$. It respects composition: $(f' \times g') \circ (f \times g) = (f' \circ f) \times (g' \circ g)$.

**Definition (Projections and injections of a family).** Let $(\varphi_i)_{i \in \iota}$ be a family of $R$-modules. The projection to the factor $i$ is $\mathrm{proj}_i : \prod_j \varphi_j \to \varphi_i$, $x \mapsto x_i$. The injection of the factor $i$ is $\mathrm{single}_i : \varphi_i \to \prod_j \varphi_j$, which sends $a$ to the family with $a$ at the place $i$ and $0$ at each other place.

The composition $\mathrm{proj}_j \circ \mathrm{single}_i : \varphi_i \to \varphi_j$ is the identity if $i = j$ and the zero map if $i \ne j$. This is a Kronecker delta for maps, and it is a linear map of its own.

**Definition (Family of maps into a product).** Let $f_i : P \to \varphi_i$ be linear for each $i \in \iota$. The map $(f_i)_i : P \to \prod_i \varphi_i$ sends $z$ to the family $(f_i(z))_i$.

**Definition (Product of a family of maps).** Let $f_i : \varphi_i \to \psi_i$ be linear for each $i$. The product map $\prod_i f_i : \prod_i \varphi_i \to \prod_i \psi_i$ sends $(x_i)_i$ to $(f_i(x_i))_i$.

**Definition (Product with the zero module).** For each module $M$, the maps $M \times 0 \to M$, $(x, 0) \mapsto x$, and $0 \times M \to M$, $(0, x) \mapsto x$, are linear equivalences.

These equivalences remove a factor that carries no information. They are the restrictions of $\mathrm{fst}$ and $\mathrm{snd}$, and their inverses are $\mathrm{inl}$ and $\mathrm{inr}$.

**Definition (Triangular equivalence).** Let $e_1 : M \to M'$ and $e_2 : N \to N'$ be linear equivalences, let $N'$ be an additive group, and let $f : M \to N'$ be linear. The triangular map is $M \times N \to M' \times N'$, $(x, y) \mapsto (e_1(x), e_2(y) + f(x))$.

In coordinates, this map has the block matrix $\begin{pmatrix} e_1 & 0 \\ f & e_2 \end{pmatrix}$, a lower triangular matrix with invertible blocks on the diagonal. The proposition below shows that it is a linear equivalence.

**Definition (Linear combination map of a finite family).** Let $\alpha$ be a finite set and let $v : \alpha \to M$ be a family of vectors. The linear combination map is $R^\alpha \to M$, $c \mapsto \sum_{a \in \alpha} c_a v_a$.

This is the map of Section 9 for a finite index set, with the coefficients in the plain product $R^\alpha$ in place of the functions of finite support. For a finite set the two modules are the same.

**Definition (Linear combinations on a subset).** Let $v : \alpha \to M$ be a family and let $s \subseteq \alpha$. The linear combination map on $s$ sends a function $c : \alpha \to R$ of finite support with support in $s$ to $\sum_a c_a v_a$, seen as an element of $\operatorname{span}\{v_a : a \in s\}$.

This map has the span of the vectors $v_a$, $a \in s$, as its codomain, and the proposition on ranges below shows that it is surjective.

### Theorems and proofs

**Proposition (Maps into a product).** Let $f : P \to M$ and $g : P \to N$ be linear. Then $(f, g)$ is the unique linear map $h : P \to M \times N$ with $\mathrm{fst} \circ h = f$ and $\mathrm{snd} \circ h = g$.

*Proof.* The map $(f, g)$ is linear, since each component is linear, and it satisfies the two equations by definition. Let $h$ be another such map. For $z \in P$, the first component of $h(z)$ is $f(z)$, and the second component is $g(z)$. So $h(z) = (f(z), g(z))$. $\square$

**Proposition (Maps out of a product).** Let $f : M \to P$ and $g : N \to P$ be linear. Then there is a unique linear map $h : M \times N \to P$ with $h \circ \mathrm{inl} = f$ and $h \circ \mathrm{inr} = g$, namely $h(x, y) = f(x) + g(y)$.

*Proof.* The map $h$ is linear, and $h(x, 0) = f(x)$, $h(0, y) = g(y)$. If $h'$ is another such map, then $h'(x, y) = h'(x, 0) + h'(0, y) = f(x) + g(y)$, since $(x, y) = (x, 0) + (0, y)$ and $h'$ is additive. $\square$

The map $h$ is the coproduct map of Section 8, and the uniqueness is the extensionality lemma proved there.

**Proposition (Maps into the product of a family).** Let $f_i : P \to \varphi_i$ be linear for each $i \in \iota$. Then $(f_i)_i$ is the unique linear map $h : P \to \prod_i \varphi_i$ with $\mathrm{proj}_i \circ h = f_i$ for each $i$. In particular, $(\mathrm{proj}_i)_i$ is the identity of $\prod_i \varphi_i$.

*Proof.* The proof of the proposition on maps into a product applies with one component for each $i$: an element of the product is fixed by its components. For the last claim, the identity satisfies $\mathrm{proj}_i \circ \operatorname{id} = \mathrm{proj}_i$ for each $i$, and the uniqueness applies. $\square$

**Proposition (Projections and injections of a finite family).** Let $\iota$ be finite. Then $\mathrm{proj}_j \circ \mathrm{single}_i$ is the identity for $i = j$ and $0$ for $i \ne j$, and
$$\sum_{i \in \iota} \mathrm{single}_i \circ \mathrm{proj}_i = \operatorname{id}.$$
So a linear map $h : \prod_i \varphi_i \to P$ is fixed by the family of maps $h \circ \mathrm{single}_i$.

*Proof.* The family $\mathrm{single}_i(a)$ has the entry $a$ at the place $i$ and $0$ elsewhere, so its entry at $j$ is $a$ for $j = i$ and $0$ for $j \ne i$. For $x \in \prod_i \varphi_i$, the sum $\sum_i \mathrm{single}_i(x_i)$ has the entry $x_j$ at each place $j$, since only the term $i = j$ contributes. So the sum is $x$. Then $h(x) = \sum_i (h \circ \mathrm{single}_i)(x_i)$. $\square$

The sum needs a finite set of indices. For an infinite family, the sum $\sum_i \mathrm{single}_i(x_i)$ has no meaning, and a map out of the product is not fixed by its restrictions to the factors.

**Proposition (The triangular map is an equivalence).** The triangular map $T(x, y) = (e_1(x), e_2(y) + f(x))$ is a linear equivalence, with inverse
$$T^{-1}(u, v) = \big(e_1^{-1}(u), \ e_2^{-1}(v - f(e_1^{-1}(u)))\big).$$

*Proof.* The map $T$ is linear because $e_1$, $e_2$ and $f$ are. Let $S$ be the map of the formula. Then $T(S(u, v))$ has the first component $e_1(e_1^{-1}(u)) = u$ and the second component $(v - f(e_1^{-1}(u))) + f(e_1^{-1}(u)) = v$. Also $S(T(x, y))$ has the first component $e_1^{-1}(e_1(x)) = x$ and the second component $e_2^{-1}(e_2(y) + f(x) - f(x)) = y$. $\square$

The formula subtracts in $N'$, so $N'$ must be an additive group.

**Proposition (Range of the linear combination map).** Let $v : \alpha \to M$ be a family with $\alpha$ finite. The range of the linear combination map $R^\alpha \to M$ is $\operatorname{span}\{v_a : a \in \alpha\}$. For any family $v$ and any $s \subseteq \alpha$, the linear combination map on $s$ is surjective onto $\operatorname{span}\{v_a : a \in s\}$.

*Proof.* The range consists of the sums $\sum_a c_a v_a$. Section 9 proves that the span of a set is the set of the finite linear combinations of its elements. A combination of the vectors $v_a$ with $a \in s$ is $\sum_a c_a v_a$ for a function $c$ of finite support in $s$. So each element of the span is a value of the map on $s$. $\square$

### Examples

**Example (A pair of maps).** Let $f, g : \mathbb{R} \to \mathbb{R}$, $f(t) = t$ and $g(t) = 2t$. The pair is $(f, g) : \mathbb{R} \to \mathbb{R}^2$, $t \mapsto (t, 2t)$. Its range is the line $\mathbb{R}(1, 2)$, and its kernel is $\ker f \cap \ker g = 0$. The product map $f \times g : \mathbb{R}^2 \to \mathbb{R}^2$ is $(x, y) \mapsto (x, 2y)$, with the diagonal matrix $\begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$.

**Example (The product of a family of maps).** Let $\iota = \{1, 2, 3\}$ and $\varphi_i = \mathbb{Q}$ for each $i$, so $\prod_i \varphi_i = \mathbb{Q}^3$. Let $f_i : \mathbb{Q} \to \mathbb{Q}$ be the product by $i$. Then $\prod_i f_i$ sends $(x_1, x_2, x_3)$ to $(x_1, 2 x_2, 3 x_3)$. The map $\mathrm{single}_2$ sends $a$ to $(0, a, 0)$, and $\mathrm{proj}_2 \circ \mathrm{single}_2 = \operatorname{id}$, while $\mathrm{proj}_3 \circ \mathrm{single}_2 = 0$. The identity $\sum_i \mathrm{single}_i \circ \mathrm{proj}_i = \operatorname{id}$ reads $(x_1, x_2, x_3) = (x_1, 0, 0) + (0, x_2, 0) + (0, 0, x_3)$.

**Example (A shear of $\mathbb{Z}^2$).** Take $M = N = M' = N' = \mathbb{Z}$, $e_1 = e_2 = \operatorname{id}$ and $f(x) = 3x$. The triangular map is $T(x, y) = (x, y + 3x)$, with the matrix $\begin{pmatrix} 1 & 0 \\ 3 & 1 \end{pmatrix}$. The formula for the inverse gives $T^{-1}(u, v) = (u, v - 3u)$. Check: $T(T^{-1}(u, v)) = (u, v - 3u + 3u) = (u, v)$. The inverse has integer entries, so $T$ is an automorphism of the $\mathbb{Z}$-module $\mathbb{Z}^2$.

**Example (A linear combination map).** In $\mathbb{Q}^2$, let $v_1 = (1, 2)$ and $v_2 = (3, 4)$. The linear combination map is $\mathbb{Q}^2 \to \mathbb{Q}^2$, $(c_1, c_2) \mapsto (c_1 + 3 c_2, 2 c_1 + 4 c_2)$. To reach $(a, b)$, solve $c_1 + 3 c_2 = a$ and $2 c_1 + 4 c_2 = b$. This gives $c_2 = (2a - b)/2$ and $c_1 = a - 3 c_2$. So the map is surjective, and the two vectors span $\mathbb{Q}^2$. For $v_1 = (1, 2)$ and $v_2 = (2, 4)$, the map is $(c_1, c_2) \mapsto (c_1 + 2 c_2)(1, 2)$. Its range is the line $\mathbb{Q}(1, 2)$, and its kernel is the line $\mathbb{Q}(2, -1)$, the relation $2 v_1 - v_2 = 0$.

### The library around it

The module `Mathlib.LinearAlgebra.Prod` has the maps of the binary product, and Section 8 gives its tables of kernels and ranges. The module `Mathlib.LinearAlgebra.Pi` has the maps of the product of a family, and `Mathlib.Algebra.Module.Pi` has the first ones of them.

- `LinearMap.fst` and `LinearMap.snd`: the projections `M × M₂ →ₗ[R] M` and `M × M₂ →ₗ[R] M₂`. The ring and the modules are explicit arguments. The lemmas `LinearMap.fst_apply` and `LinearMap.pair_fst_snd` give the value and the identity $(\mathrm{fst}, \mathrm{snd}) = \operatorname{id}$.
- `LinearMap.inl` and `LinearMap.inr`: the injections `M →ₗ[R] M × M₂` and `M₂ →ₗ[R] M × M₂`, with the value `LinearMap.inl_apply`. The lemmas `LinearMap.coprod_inl` and `LinearMap.coprod_inr` state the equations of the proposition on maps out of a product.
- `LinearMap.prod`: the pair `f.prod g : M →ₗ[R] M₂ × M₃`. The lemmas `LinearMap.fst_prod` and `LinearMap.snd_prod` give the two equations, and `LinearMap.prodEquiv` packs the universal property as a linear equivalence.
- `LinearMap.prodMap`: the product map `f.prodMap g : M × M₂ →ₗ[R] M₃ × M₄`, with the value `LinearMap.prodMap_apply` and the law `LinearMap.prodMap_comp` for compositions.
- `LinearMap.proj`: the projection `LinearMap.proj i : ((i : ι) → φ i) →ₗ[R] φ i`. The lemma `LinearMap.proj_pi` states the equation of the universal property, and `LinearMap.pi_proj` states that the family of projections gives the identity.
- `LinearMap.single`: the injection `LinearMap.single R φ i : φ i →ₗ[R] (i : ι) → φ i`, whose function is `Pi.single i` by `LinearMap.coe_single`. The lemmas `LinearMap.proj_comp_single_same` and `LinearMap.proj_comp_single_ne` give the Kronecker relations.
- `LinearMap.diag`: the map `LinearMap.diag i j : φ i →ₗ[R] φ j`, the identity when `i = j` and zero otherwise. It is defined with `Function.update`.
- `LinearMap.pi`: the map `LinearMap.pi f : M₂ →ₗ[R] (i : ι) → φ i` of a family of maps, with the value `LinearMap.pi_apply`.
- `LinearMap.piMap`: the product `LinearMap.piMap f : ((i : ι) → φ i) →ₗ[R] (i : ι) → ψ i` of a family of maps `f i : φ i →ₗ[R] ψ i`.
- `LinearEquiv.prodUnique` and `LinearEquiv.uniqueProd`: the equivalences `(M × M₂) ≃ₗ[R] M` and `(M₂ × M) ≃ₗ[R] M` when `M₂` has exactly one element, stated with the class `Unique`.
- `LinearEquiv.skewProd`: the triangular equivalence `(M × M₃) ≃ₗ[R] M₂ × M₄` built from `e₁ : M ≃ₗ[R] M₂`, `e₂ : M₃ ≃ₗ[R] M₄` and `f : M →ₗ[R] M₄`. The lemmas `LinearEquiv.skewProd_apply` and `LinearEquiv.skewProd_symm_apply` give the two formulas of the proposition.
- `Fintype.linearCombination`: the map `Fintype.linearCombination R v : (α → R) →ₗ[R] M` for a `Fintype α`, with the value `Fintype.linearCombination_apply`. The lemma `Fintype.range_linearCombination` states that its range is the span of the range of `v`, and `Finsupp.linearCombination_eq_fintype_linearCombination` compares it with `Finsupp.linearCombination`.
- `Finsupp.linearCombinationOn`: the map from `Finsupp.supported R R s` to `Submodule.span R (v '' s)`. The lemma `Finsupp.linearCombinationOn_range` states that it is surjective.

### Exercises

1. (A) Write the identities $\mathrm{fst} \circ \mathrm{inl} = \operatorname{id}$, $\mathrm{snd} \circ \mathrm{inl} = 0$ and $\mathrm{inl} \circ \mathrm{fst} + \mathrm{inr} \circ \mathrm{snd} = \operatorname{id}$ as matrices for $M = N = \mathbb{R}$.
2. (A) Let $f, g : \mathbb{Q}^2 \to \mathbb{Q}$, $f(x, y) = x - y$ and $g(x, y) = x + y$. Show that the pair $(f, g) : \mathbb{Q}^2 \to \mathbb{Q}^2$ is a linear equivalence, and find its inverse.
3. (A) In $\mathbb{Q}^3$, let $v_1 = (1, 0, 1)$, $v_2 = (0, 1, 1)$ and $v_3 = (1, 1, 2)$. Find the range and the kernel of the linear combination map $\mathbb{Q}^3 \to \mathbb{Q}^3$.
4. (B) Show that $\ker (f \times g) = \ker f \times \ker g$ and $\operatorname{im}(f \times g) = \operatorname{im} f \times \operatorname{im} g$.
5. (B) Let $\iota = \mathbb{N}$ and $\varphi_i = \mathbb{Q}$. Find a nonzero linear map $h : \mathbb{Q}^{\mathbb{N}} \to \mathbb{Q}$ with $h \circ \mathrm{single}_i = 0$ for each $i$. Hint: use a complement of the span of the standard vectors, which exists by Chapter 2.
6. (B) Prove that the triangular map with $e_1 = e_2 = \operatorname{id}$ and $f : M \to M$ is the map $(x, y) \mapsto (x, y + f(x))$, and that these maps for all $f$ form a group under composition, isomorphic to the additive group of $\operatorname{End}(M)$.
7. (C) Show that $\operatorname{Hom}(M \times N, P) \cong \operatorname{Hom}(M, P) \times \operatorname{Hom}(N, P)$ and $\operatorname{Hom}(P, M \times N) \cong \operatorname{Hom}(P, M) \times \operatorname{Hom}(P, N)$ as modules over a commutative ring $R$. Show that the first isomorphism fails for an infinite product of copies of $\mathbb{Q}$ in place of $M \times N$.

### Notes and history

The fact that a finite product of modules is also a coproduct is the starting point of the theory of additive categories. In that language, the four maps $\mathrm{fst}$, $\mathrm{snd}$, $\mathrm{inl}$ and $\mathrm{inr}$ with their five identities make $M \times N$ a biproduct, and the same identities define the direct sum in any additive category.

In Mathlib, the binary product and the product of a family have parallel names: `LinearMap.prod` and `LinearMap.pi`, `LinearMap.prodMap` and `LinearMap.piMap`, `LinearMap.inl` and `LinearMap.single`. The coproduct of an infinite family uses functions of finite support, in `Finsupp` and `DFinsupp`, as Section 9 explains.

### Reference

<?reference?>
