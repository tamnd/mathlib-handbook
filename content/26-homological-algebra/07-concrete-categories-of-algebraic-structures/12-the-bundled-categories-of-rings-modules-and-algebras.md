---
title: The bundled categories of rings, modules and algebras
kind: theory
modules:
  - Mathlib.Algebra.Category.Ring.Basic
  - Mathlib.Algebra.Category.ModuleCat.Basic
  - Mathlib.Algebra.Category.AlgCat.Basic
explains:
  E3: [RingCat, CommRingCat, ModuleCat, AlgCat]
  E1: auto
families: []
requires: [V24.C01, V24.C03, V24.C04, V24.C05, V06, V07.C01, V08.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The bundled categories of rings, modules and algebras

### Overview

Sections 1 to 3 of this chapter use four categories as a setting: rings $\mathbf{Ring}$, commutative rings $\mathbf{CRing}$, modules $\mathrm{Mod}_R$ over a ring $R$, and algebras $\mathrm{Alg}_R$ over a commutative ring $R$. This section studies the four categories themselves. It gives the definitions, shows how Mathlib bundles an object and wraps a morphism, and proves the first facts that a student checks before any homological algebra: an isomorphism is the same as a bijective homomorphism, the categories have initial and terminal objects, and the forgetful functor of each category is corepresented by a free object of rank one.

All rings have a unit, and a ring homomorphism sends $1$ to $1$. All modules are left modules. In the text $g \circ f$ is the composite of the textbook, and Mathlib writes `f ≫ g`.

### Definitions

**Definition (Category of rings).** The category $\mathbf{Ring}$ has as objects the rings $A$ (with unit, not necessarily commutative). A morphism $f \colon A \to B$ is a ring homomorphism: a map with $f(a + a') = f(a) + f(a')$, $f(aa') = f(a)f(a')$ and $f(1) = 1$. Composition is the composition of maps, and the identity of $A$ is the identity map.

::: mathlib
`RingCat` · `Mathlib.Algebra.Category.Ring.Basic`

`RingCat` is a structure with a field `carrier : Type u` and an instance field `Ring carrier`. The constructor `RingCat.of A` bundles a type with a ring instance. A morphism is a term of the structure `RingCat.Hom`, which wraps a `RingHom`: `RingCat.ofHom f` makes a morphism from `f : A →+* B`, `f.hom` recovers the homomorphism, and `RingCat.hom_ext` proves an equation of morphisms from an equation of homomorphisms. The object `RingCat.{u}` lives in `Type (u + 1)`, because its objects are types in `Type u`.

<?decl RingCat?>
:::

A ring homomorphism is a map that keeps the ring structure, and the category collects these maps. The first properties follow from the definition. The composite of two ring homomorphisms is a ring homomorphism, and composition is associative because composition of maps is associative. The forgetful functor $U \colon \mathbf{Ring} \to \mathbf{Set}$ is faithful: two morphisms with the same underlying map are equal. The functor $\mathbf{Ring} \to \mathbf{Ab}$ that keeps only the addition is also faithful. The category $\mathbf{Ring}$ is not preadditive. The sum of two ring homomorphisms sends $1$ to $1 + 1$, so it is not a ring homomorphism in general, and the zero map is not a ring homomorphism unless the target is the zero ring.

**Definition (Category of commutative rings).** The category $\mathbf{CRing}$ has as objects the commutative rings, and as morphisms the ring homomorphisms between them. It is the full subcategory of $\mathbf{Ring}$ on the commutative rings.

::: mathlib
`CommRingCat` · `Mathlib.Algebra.Category.Ring.Basic`

`CommRingCat` has the same form as `RingCat`, with an instance field `CommRing carrier`, the constructor `CommRingCat.of`, the wrapper `CommRingCat.Hom` and the maps `CommRingCat.ofHom` and `f.hom`. Mathlib does not define it as a subcategory of `RingCat`. It is a separate structure, with a forgetful functor given by `CommRingCat.hasForgetToRingCat`, and `CommRingCat.fullyFaithfulForget₂ToRingCat` proves that this functor is fully faithful.

<?decl CommRingCat?>
:::

Commutative rings are the rings of algebraic geometry and of commutative algebra. A ring homomorphism between commutative rings needs no extra condition, so the inclusion $\mathbf{CRing} \to \mathbf{Ring}$ is full and faithful. The category $\mathbf{CRing}$ has coproducts given by the tensor product $A \otimes_{\mathbb{Z}} B$ (Section 3 of this chapter proves this for commutative algebras, and the case $R = \mathbb{Z}$ gives commutative rings). The category $\mathbf{Ring}$ has coproducts too, but they are not tensor products, as Exercise 5 shows.

**Definition (Category of modules).** Let $R$ be a ring. The category $\mathrm{Mod}_R$ has as objects the left $R$-modules $M$, and as morphisms the $R$-linear maps $f \colon M \to N$, that is, maps with $f(m + m') = f(m) + f(m')$ and $f(rm) = r f(m)$. Composition is the composition of maps.

::: mathlib
`ModuleCat` · `Mathlib.Algebra.Category.ModuleCat.Basic`

`ModuleCat.{v} R` takes a ring `R : Type u` as a parameter. An object has a carrier in `Type v` and instances of `AddCommGroup` and `Module R`. The two universes are independent, so the type of the category is `Type (max u (v + 1))`. `ModuleCat.of R M` bundles a module, `ModuleCat.ofHom f` wraps a linear map `f : M →ₗ[R] N`, and `ModuleCat.homEquiv` is the bijection between morphisms and linear maps. The definition asks for an additive group, so a semimodule over a semiring lives in a different category.

<?decl ModuleCat?>
:::

Modules over $R$ are the main objects of homological algebra, and the category $\mathrm{Mod}_R$ is the first example of an abelian category (Section 2 of this chapter). The first properties are these. The set $\mathrm{Hom}_R(M, N)$ is an abelian group under pointwise addition, and composition is bilinear, so $\mathrm{Mod}_R$ is preadditive. The zero module is a zero object: it is both initial and terminal. The forgetful functors $\mathrm{Mod}_R \to \mathbf{Ab}$ and $\mathrm{Mod}_R \to \mathbf{Set}$ are faithful. For $R = \mathbb{Z}$ the functor $\mathrm{Mod}_{\mathbb{Z}} \to \mathbf{Ab}$ is an equivalence, because an abelian group has exactly one $\mathbb{Z}$-module structure.

**Definition (Category of algebras).** Let $R$ be a commutative ring. An $R$-algebra is a ring $A$ with a ring homomorphism $\eta_A \colon R \to A$ whose image lies in the centre of $A$. The category $\mathrm{Alg}_R$ has as objects the $R$-algebras. A morphism $f \colon A \to B$ is a ring homomorphism with $f \circ \eta_A = \eta_B$. Equivalently, $f$ is a ring homomorphism that is $R$-linear for the module structures $r \cdot a = \eta_A(r) a$ and $r \cdot b = \eta_B(r) b$.

::: mathlib
`AlgCat` · `Mathlib.Algebra.Category.AlgCat.Basic`

`AlgCat.{v} R` takes a commutative ring `R` as a parameter. An object has a carrier in `Type v` with instances `Ring carrier` and `Algebra R carrier`. A morphism wraps an algebra homomorphism `A →ₐ[R] B`, with `AlgCat.ofHom` and `f.hom` as for rings. The instances `AlgCat.hasForgetToRing` and `AlgCat.hasForgetToModule` give the forgetful functors to `RingCat` and to `ModuleCat R`.

<?decl AlgCat?>
:::

An $R$-algebra is a ring and an $R$-module at the same time, with compatible structures. The two equivalent forms of a morphism agree. If $f \circ \eta_A = \eta_B$, then $f(r \cdot a) = f(\eta_A(r) a) = \eta_B(r) f(a) = r \cdot f(a)$. Conversely, if $f$ is $R$-linear, then $f(\eta_A(r)) = f(r \cdot 1) = r \cdot f(1) = \eta_B(r)$. The forgetful functors $\mathrm{Alg}_R \to \mathbf{Ring}$ and $\mathrm{Alg}_R \to \mathrm{Mod}_R$ are faithful. For $R = \mathbb{Z}$ each ring has exactly one $\mathbb{Z}$-algebra structure, and each ring homomorphism is a morphism of $\mathbb{Z}$-algebras, so $\mathrm{Alg}_{\mathbb{Z}}$ is equivalent to $\mathbf{Ring}$ (Section 3 of this chapter proves this as `AlgCat.intEquivalence`).

### Theorems and proofs

**Proposition (Isomorphisms are bijective homomorphisms).** In each of the categories $\mathbf{Ring}$, $\mathbf{CRing}$, $\mathrm{Mod}_R$ and $\mathrm{Alg}_R$, a morphism is an isomorphism if and only if its underlying map is bijective. In other words, the forgetful functor to $\mathbf{Set}$ reflects isomorphisms.

*Proof.* Each functor sends an isomorphism to an isomorphism, and an isomorphism of $\mathbf{Set}$ is a bijection. This gives one direction.

For the converse, let $f \colon A \to B$ be a morphism with a bijective underlying map, and let $g \colon B \to A$ be the inverse map of sets. It suffices to show that $g$ is a morphism of the same category, because then $g \circ f$ and $f \circ g$ are identities. The idea is the same in each case: apply $f$, use that $f$ keeps the structure, and apply $g$.

Case $\mathbf{Ring}$. Let $b, b' \in B$. Then $f(g(b) + g(b')) = f(g(b)) + f(g(b')) = b + b'$. Apply $g$ to both sides: $g(b) + g(b') = g(b + b')$. In the same way $f(g(b) g(b')) = b b'$ gives $g(b) g(b') = g(bb')$. Finally $f(1) = 1$ gives $g(1) = g(f(1)) = 1$. So $g$ is a ring homomorphism. The case $\mathbf{CRing}$ is the same, because it is a full subcategory.

Case $\mathrm{Mod}_R$. Additivity of $g$ is the argument above. For $r \in R$ and $b \in B$, $f(r g(b)) = r f(g(b)) = rb$, so $r g(b) = g(rb)$. So $g$ is $R$-linear.

Case $\mathrm{Alg}_R$. By the case of rings, $g$ is a ring homomorphism. It commutes with the structure maps: $g \circ \eta_B = g \circ f \circ \eta_A = \eta_A$. So $g$ is a morphism of $R$-algebras. $\square$

The algebraic structure is needed: a continuous bijection of topological spaces need not be a homeomorphism.

**Proposition (Initial and terminal objects).** The ring $\mathbb{Z}$ is an initial object of $\mathbf{Ring}$ and of $\mathbf{CRing}$. The zero ring $0$ is a terminal object of both. Neither category has a zero object. For a commutative ring $R$, the algebra $R$ is an initial object of $\mathrm{Alg}_R$, and the zero algebra is a terminal object. The zero module is a zero object of $\mathrm{Mod}_R$.

*Proof.* Let $A$ be a ring. Define $\chi \colon \mathbb{Z} \to A$ by $\chi(n) = n \cdot 1_A$, where $n \cdot 1_A$ is the sum of $n$ copies of $1_A$ for $n \geq 0$ and its negative for $n < 0$. It is additive, and $\chi(1) = 1_A$. It is multiplicative: by distributivity $(m \cdot 1_A)(n \cdot 1_A) = (mn) \cdot 1_A$. So $\chi$ is a ring homomorphism. Let $f \colon \mathbb{Z} \to A$ be any ring homomorphism. Then $f(1) = 1_A$, and additivity gives $f(n) = n \cdot 1_A$ for each $n \in \mathbb{Z}$. So $f = \chi$, and $\mathbb{Z}$ is initial in $\mathbf{Ring}$. The ring $\mathbb{Z}$ is commutative, so it is also initial in the full subcategory $\mathbf{CRing}$.

The zero ring $0 = \{0\}$ has $1 = 0$. For each ring $A$ the constant map $A \to 0$ is a ring homomorphism, and it is the only map to a set with one element. So $0$ is terminal.

A zero object would be initial and terminal at the same time, so it would be isomorphic to both $\mathbb{Z}$ and $0$. But $\mathbb{Z}$ and $0$ are not isomorphic, because they have different numbers of elements. So there is no zero object. In fact a ring homomorphism $0 \to A$ exists only if $A = 0$: it sends $0 = 1$ to $0$ and to $1_A$, so $1_A = 0_A$, and then $a = a \cdot 1_A = 0$ for each $a$.

Let $R$ be commutative. The algebra $R$ has the structure map $\mathrm{id}_R$. For an algebra $A$, the map $\eta_A$ is a morphism $R \to A$, because $\eta_A \circ \mathrm{id}_R = \eta_A$. Each morphism $f \colon R \to A$ satisfies $f = f \circ \mathrm{id}_R = \eta_A$. So $R$ is initial. The zero ring with the zero structure map is terminal, by the argument for rings: the constant map $A \to 0$ commutes with the structure maps. For $\mathrm{Mod}_R$, the zero module has exactly one linear map to each module and from each module, so it is a zero object. $\square$

**Proposition (The forgetful functors are corepresentable).** Let $R$ be a ring, and let $S$ be a commutative ring. For each object, evaluation at the variable or at the unit element gives bijections, natural in the object:
$$\mathrm{Hom}_{\mathbf{Ring}}(\mathbb{Z}[x], A) \cong A, \qquad \mathrm{Hom}_{\mathbf{CRing}}(\mathbb{Z}[x], A) \cong A, \qquad \mathrm{Hom}_R(R, M) \cong M, \qquad \mathrm{Hom}_{\mathrm{Alg}_S}(S[x], A) \cong A.$$
So the forgetful functor to $\mathbf{Set}$ of each category is corepresented by $\mathbb{Z}[x]$, $\mathbb{Z}[x]$, $R$ and $S[x]$.

*Proof.* Case $\mathbf{Ring}$. The map is $\Phi(f) = f(x)$. Let $a \in A$. Define $\mathrm{ev}_a \colon \mathbb{Z}[x] \to A$ by $\mathrm{ev}_a(\sum_k c_k x^k) = \sum_k c_k a^k$, where $c_k a^k$ means $\chi(c_k) a^k$ with $\chi$ as in the previous proof. It is additive and sends $1$ to $1$. It is multiplicative. For monomials, $\mathrm{ev}_a(c x^k \cdot d x^l) = (cd) a^{k + l} = (c a^k)(d a^l)$, because the integer multiples $\chi(c)$ commute with each element of $A$ and the powers of $a$ commute with each other. The general case follows by distributivity. So $\mathrm{ev}_a$ is a ring homomorphism with $\mathrm{ev}_a(x) = a$, and $\Phi$ is surjective. Two ring homomorphisms that agree on $x$ agree on each $x^k$ and on each integer, so they agree on each polynomial. So $\Phi$ is injective. Naturality: for $g \colon A \to B$, $\Phi(g \circ f) = g(f(x)) = g(\Phi(f))$.

Case $\mathbf{CRing}$. This is the same statement, because $\mathbb{Z}[x]$ is commutative and $\mathbf{CRing}$ is a full subcategory.

Case $\mathrm{Mod}_R$. The map is $\Phi(f) = f(1)$. For $m \in M$, the map $r \mapsto rm$ is $R$-linear, because $(r'r) m = r'(rm)$. It sends $1$ to $m$. A linear map $f$ with $f(1) = m$ satisfies $f(r) = f(r \cdot 1) = r f(1) = rm$, so it is unique. Naturality is $\Phi(g \circ f) = g(f(1))$.

Case $\mathrm{Alg}_S$. The map is $\Phi(f) = f(x)$. For $a \in A$, define $\mathrm{ev}_a(\sum_k s_k x^k) = \sum_k \eta_A(s_k) a^k$. It is a ring homomorphism by the argument of the first case, because $\eta_A(s)$ is central in $A$. It commutes with the structure maps, because $\mathrm{ev}_a(s) = \eta_A(s)$ for a constant polynomial $s$. Uniqueness is as in the first case: a morphism of algebras is fixed on the constants by $f \circ \eta_{S[x]} = \eta_A$, and on $x$ by the condition $f(x) = a$. $\square$

The proposition says that $\mathbb{Z}[x]$, $R$ and $S[x]$ are free objects on one generator. Sections 1 and 3 of this chapter prove the general free and forgetful adjunctions. By the Yoneda lemma (Volume 24, Chapter 3), a corepresenting object is unique up to a unique isomorphism, so the polynomial ring is fixed by this property.

### Examples

**Example (Ring homomorphisms between cyclic rings).** Let $n, m \geq 1$. A ring homomorphism $f \colon \mathbb{Z}/n \to \mathbb{Z}/m$ satisfies $f(1) = 1$, so $f(k) = k$ for each $k$, by additivity. Such a map is well defined if and only if $n = 0$ in $\mathbb{Z}/m$, that is, if and only if $m$ divides $n$. So $\mathrm{Hom}_{\mathbf{Ring}}(\mathbb{Z}/n, \mathbb{Z}/m)$ has one element when $m \mid n$ and is empty otherwise. For example, there is exactly one ring homomorphism $\mathbb{Z}/6 \to \mathbb{Z}/3$, and there is none from $\mathbb{Z}/6$ to $\mathbb{Z}/4$. In $\mathrm{Mod}_{\mathbb{Z}}$ the same two groups have $\mathrm{Hom}(\mathbb{Z}/6, \mathbb{Z}/4) \cong \mathbb{Z}/2$, with two elements.

**Example (A matrix ring with no homomorphism to a commutative ring).** Let $A = M_2(\mathbb{Q})$ be the ring of $2 \times 2$ rational matrices, and let $K$ be a commutative ring with $1 \neq 0$. Suppose that $f \colon A \to K$ is a ring homomorphism. Let $E_{12}$ and $E_{21}$ be the matrix units, so that $E_{12} E_{21} = E_{11}$, $E_{21} E_{12} = E_{22}$ and $E_{11} + E_{22} = 1$. In $K$ the products commute, so $f(E_{11}) = f(E_{12}) f(E_{21}) = f(E_{21}) f(E_{12}) = f(E_{22})$. Also $E_{12}^2 = 0$, so $f(E_{12})^2 = 0$. Then $f(E_{11})^2 = f(E_{12})^2 f(E_{21})^2 = 0$. But $f(E_{11}) + f(E_{22}) = f(1) = 1$ gives $2 f(E_{11}) = 1$, so $1 = 4 f(E_{11})^2 = 0$. This is a contradiction. So $\mathrm{Hom}_{\mathbf{Ring}}(M_2(\mathbb{Q}), K) = \varnothing$. So $\mathbf{Ring}$ has empty hom-sets, and it is not preadditive.

**Example (Homomorphisms from the Gaussian integers).** The ring $\mathbb{Z}[i] \cong \mathbb{Z}[x]/(x^2 + 1)$ is commutative. By the corepresentability of the forgetful functor of $\mathbf{CRing}$, a homomorphism $\mathbb{Z}[x] \to A$ is an element $a \in A$, and it factors through $\mathbb{Z}[x]/(x^2+1)$ if and only if $a^2 + 1 = 0$. So $\mathrm{Hom}_{\mathbf{CRing}}(\mathbb{Z}[i], A)$ is the set of square roots of $-1$ in $A$. In $\mathbb{Z}/5$ these are $2$ and $3$, since $4 = -1$ and $9 = -1$ there. So there are exactly two homomorphisms $\mathbb{Z}[i] \to \mathbb{Z}/5$. In $\mathbb{Z}/3$ the squares are $0$ and $1$, and $-1 = 2$ is not a square, so there is no homomorphism $\mathbb{Z}[i] \to \mathbb{Z}/3$.

**Example (An isomorphism of modules from a bijection).** The map $f \colon \mathbb{Z}/6 \to \mathbb{Z}/2 \times \mathbb{Z}/3$, $f(k) = (k \bmod 2, k \bmod 3)$, is $\mathbb{Z}$-linear. It is injective, because $k \equiv 0$ modulo $2$ and modulo $3$ gives $k \equiv 0$ modulo $6$. Both sides have $6$ elements, so $f$ is bijective. By the first proposition, $f$ is an isomorphism in $\mathrm{Mod}_{\mathbb{Z}}$, with no need to write the inverse.

**Example (Endomorphisms in the category of modules).** By the corepresentability, $\mathrm{Hom}_R(R, M) \cong M$ through $f \mapsto f(1)$. For $M = R$ this gives the endomorphisms of $R$ in $\mathrm{Mod}_R$. Each one is $r \mapsto r a$ for some $a \in R$, a right multiplication. The composite of $r \mapsto ra$ and then $r \mapsto rb$ is $r \mapsto rab$. So the endomorphism ring of $R$ is the opposite ring $R^{\mathrm{op}}$. For $R = \mathbb{Z}/n$ the endomorphism ring of the module $\mathbb{Z}/n$ is $\mathbb{Z}/n$ itself.

**Example (Algebra maps from the complex numbers).** In $\mathrm{Alg}_{\mathbb{R}}$, $\mathbb{C} \cong \mathbb{R}[x]/(x^2 + 1)$. By the corepresentability for algebras, an $\mathbb{R}$-algebra map $\mathbb{C} \to A$ is an element $a \in A$ with $a^2 = -1$. For $A = \mathbb{C}$ the solutions are $a = i$ and $a = -i$. So there are two $\mathbb{R}$-algebra maps $\mathbb{C} \to \mathbb{C}$: the identity and complex conjugation. For $A = \mathbb{R}$ there is none, because $a^2 \geq 0$ for each real $a$.

**Counterexample (A ring map that is not an algebra map).** Complex conjugation $c \colon \mathbb{C} \to \mathbb{C}$ is a ring isomorphism. It is a morphism of $\mathrm{Alg}_{\mathbb{R}}$, because it fixes $\mathbb{R}$. It is not a morphism of $\mathrm{Alg}_{\mathbb{C}}$, because $c(\eta(i)) = c(i) = -i \neq \eta(i)$, where $\eta = \mathrm{id}_{\mathbb{C}}$. So the forgetful functor $\mathrm{Alg}_{\mathbb{C}} \to \mathbf{Ring}$ is faithful but not full.

### The library around it

::: mathlib
`RingCat.forgetReflectIsos` · `Mathlib.Algebra.Category.Ring.Basic`

The first proposition is the instance `RingCat.forgetReflectIsos`, with the versions `CommRingCat.forgetReflectIsos` and `AlgCat.forget_reflects_isos`. The translations between isomorphisms and equivalences are `RingEquiv.toRingCatIso` and `CategoryTheory.Iso.ringCatIsoToRingEquiv` for rings, `RingEquiv.toCommRingCatIso` and `CategoryTheory.Iso.commRingCatIsoToRingEquiv` for commutative rings, `LinearEquiv.toModuleIso` and `CategoryTheory.Iso.toLinearEquiv` for modules, and `AlgEquiv.toAlgebraIso` and `CategoryTheory.Iso.toAlgEquiv` for algebras.

<?decl RingCat.forgetReflectIsos?>
:::

::: mathlib
`CommRingCat.zIsInitial` · `Mathlib.Algebra.Category.Ring.Constructions`

`CommRingCat.zIsInitial` and `CommRingCat.punitIsTerminal` give the initial object $\mathbb{Z}$ and the terminal object of `CommRingCat`. The terminal object is the ring `PUnit` with one element. For modules, `ModuleCat.isZero_iff_subsingleton` says that an object is a zero object if and only if its carrier has at most one element.

<?decl CommRingCat.zIsInitial?>
:::

Common errors of a learner: The first error is to apply a lemma about `RingHom` to a morphism `f : A ⟶ B` of `RingCat`. The lemma needs `f.hom`, for example `map_mul f.hom x y`. The second error is to expect a term of `CommRingCat` to be a term of `RingCat`: the passage goes through `forget₂ CommRingCat RingCat`. The third error is to use `AlgCat R` for a noncommutative ring `R`. Mathlib asks for `CommRing R`, as the textbook definition does.

### Exercises

1. (A) Show that the inclusion $\mathbb{Z} \to \mathbb{Q}$ is a morphism of $\mathbf{Ring}$, and that it is not an isomorphism. Then show that $\mathrm{Hom}_{\mathbf{Ring}}(\mathbb{Q}, \mathbb{Z}/p) = \varnothing$ for each prime $p$. Hint: the image of $p \cdot (1/p)$.
2. (A) Count the ring homomorphisms $\mathbb{Z}[x] \to \mathbb{Z}/4$ and the ring homomorphisms $\mathbb{Z}[x]/(x^2) \to \mathbb{Z}/4$. Hint: the answers are $4$ and $2$.
3. (B) Show that the $\mathbb{Q}$-algebra $\mathbb{Q}(\sqrt{2})$ has exactly two morphisms to $\mathbb{R}$ in $\mathrm{Alg}_{\mathbb{Q}}$ and none to $\mathbb{Q}$. Hint: $\mathbb{Q}(\sqrt{2}) \cong \mathbb{Q}[x]/(x^2 - 2)$.
4. (B) Let $R$ be a ring and $n \geq 1$. Show that $\mathrm{Hom}_R(R^n, M) \cong M^n$, naturally in $M$. Deduce that the linear maps $R^n \to R^m$ correspond to the $n \times m$ matrices over $R$ that act by multiplication on the right of a row vector.
5. (B) Show that the coproduct of $\mathbb{Z}[x]$ and $\mathbb{Z}[y]$ in $\mathbf{Ring}$ is the ring $\mathbb{Z}\langle x, y \rangle$ of noncommutative polynomials, and that it is not isomorphic to $\mathbb{Z}[x] \otimes_{\mathbb{Z}} \mathbb{Z}[y] \cong \mathbb{Z}[x, y]$. Hint: use the corepresentability twice, and find a ring with two elements that do not commute.
6. (B) Show that a morphism $f$ of $\mathbf{CRing}$ is a monomorphism if and only if it is injective. Hint: test against the two maps $\mathbb{Z}[x] \to A$ given by elements with the same image.
7. (C) Show that the inclusion $\mathbb{Z} \to \mathbb{Q}$ is a monomorphism and an epimorphism of $\mathbf{CRing}$, and that it is not an isomorphism. Explain why this does not contradict the first proposition. Hint: the proof for $\mathbf{Ring}$ in Section 1 of this chapter works in $\mathbf{CRing}$, and the map is not surjective.

### Notes and history

The fact that the forgetful functor of an algebraic category reflects isomorphisms is a property of all varieties of algebras in the sense of universal algebra. The corepresentability of the forgetful functor by a free object on one generator is the first case of the free and forgetful adjunction.

The Mathlib files are by these authors, read from their headers: `Ring.Basic` by Kim Morrison, Johannes Hölzl and Yury Kudryashov; `ModuleCat.Basic` by Robert A. Spencer and Markus Himmel; `AlgCat.Basic` by Kim Morrison.

### Reference

<?reference?>
