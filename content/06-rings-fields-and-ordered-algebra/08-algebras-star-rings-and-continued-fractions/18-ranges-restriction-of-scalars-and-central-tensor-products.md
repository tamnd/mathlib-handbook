---
title: Ranges, restriction of scalars and central tensor products
kind: theory
modules:
  - Mathlib.Algebra.Algebra.Subalgebra.Basic
  - Mathlib.Algebra.Algebra.Pi
  - Mathlib.Algebra.Algebra.Tower
  - Mathlib.Algebra.Algebra.Subalgebra.Tower
  - Mathlib.Algebra.Algebra.RestrictScalars
  - Mathlib.Algebra.Algebra.Operations
  - Mathlib.Algebra.Algebra.Subalgebra.Centralizer
  - Mathlib.Algebra.Central.Basic
  - Mathlib.Algebra.Central.TensorProduct
explains:
  E2: [AlgHom.range, Pi.evalAlgHom, Pi.constAlgHom, Subalgebra.restrictScalars, AlgEquiv.restrictScalars, RestrictScalars.moduleOrig, Submodule.pointwiseMulSemiringAction, Algebra.IsCentral.self, Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct, Algebra.IsCentral.left_of_tensor_of_field, Algebra.IsCentral.right_of_tensor_of_field]
  E1: auto
lower:
  AlgHom.range: "the image subalgebra of an AlgHom of Section 1, a basic construction of the library of Subalgebra"
  Pi.evalAlgHom: "the projections of the product algebra Pi.algebra, part of its universal property AlgHom.pi"
  Pi.constAlgHom: "the diagonal map into the product algebra Pi.algebra, the case of AlgHom.pi for a family of identity maps"
  Subalgebra.restrictScalars: "the form of AlgHom.restrictScalars for subalgebras in a tower"
  AlgEquiv.restrictScalars: "the form of AlgHom.restrictScalars for isomorphisms in a tower"
  RestrictScalars.moduleOrig: "a technical instance of the type synonym RestrictScalars that puts back the original module structure"
  Submodule.pointwiseMulSemiringAction: "the semiring form of Submodule.pointwiseDistribMulAction, proved with Submodule.map_mul and Submodule.map_one"
  Algebra.IsCentral.self: "the trivial instance of the class Algebra.IsCentral, for a commutative ring over itself"
  Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct: "a computation of Subalgebra.centralizer in a tensor product, the right form of Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct"
  Algebra.IsCentral.left_of_tensor_of_field: "the case over a field of Algebra.IsCentral.left_of_tensor"
  Algebra.IsCentral.right_of_tensor_of_field: "the case over a field of Algebra.IsCentral.right_of_tensor"
families: []
requires: [V06.C01, V06.C02, V06.C03, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Ranges, restriction of scalars and central tensor products

### Overview

Sections 7 to 10 list the library of algebra maps, products, towers, subalgebras and central algebras. This section proves the supporting results of that library that have a short proof on paper. It has no main theorem. The results fit together in three groups.

The first group makes new algebras and maps from old ones: the range of an algebra map, the evaluation maps and the diagonal map of a product, and the action of automorphisms on the submodules of an algebra. The second group is about a tower $R \to S \to A$: a structure over $S$ is also a structure over $R$, by restriction of the scalars. The third group is about the tensor product $A \otimes_R B$ of two algebras. It computes the centralizer of the factor $1 \otimes B$, and it proves that the factors of a central tensor product over a field are central. These results use the ranges of the first group, since $1 \otimes B$ is the range of the map $b \mapsto 1 \otimes b$.

In this section $R$ is a commutative semiring, and the algebras are associative and unital, as in Section 1. The tensor product of two $R$-algebras is the algebra $A \otimes_R B$ with the product $(a \otimes b)(a' \otimes b') = aa' \otimes bb'$, which Section 10 uses.

### Definitions

**Definition (Range).** Let $f : A \to B$ be a homomorphism of $R$-algebras. The range of $f$ is the subalgebra $f(A) = \{f(a) : a \in A\}$ of $B$.

The range is the smallest subalgebra through which $f$ factors. It turns a question on the image of a map into a question on a subalgebra, with the lattice of subalgebras of Section 9.

::: mathlib
`AlgHom.range` · `Mathlib.Algebra.Algebra.Subalgebra.Basic`

`AlgHom.range f` is a `Subalgebra R B`, with `AlgHom.mem_range` and `AlgHom.coe_range` for its elements. The map onto the range is `AlgHom.rangeRestrict`, and `AlgHom.range_comp` gives the range of a composition.

<?decl AlgHom.range?>
:::

**Definition (Evaluation map).** Let $(A_i)_{i \in I}$ be a family of $R$-algebras and let $j \in I$. The evaluation map $\mathrm{ev}_j : \prod_i A_i \to A_j$ sends $(a_i)_i$ to $a_j$.

The evaluation maps are the projections of the product. They give the universal property of the product algebra, in the theorems below.

::: mathlib
`Pi.evalAlgHom` · `Mathlib.Algebra.Algebra.Pi`

`Pi.evalAlgHom R A j` is an `AlgHom` on the product algebra of `Pi.algebra`, and `Pi.evalAlgHom_apply` says that it evaluates at `j`.

<?decl Pi.evalAlgHom?>
:::

**Definition (Diagonal map).** Let $B$ be an $R$-algebra and $I$ a set. The diagonal map $d : B \to B^I$ sends $b$ to the constant function with value $b$.

It is the map that sees an element of $B$ as a constant family. For $B = R$ it is the structure map of the algebra $R^I$.

::: mathlib
`Pi.constAlgHom` · `Mathlib.Algebra.Algebra.Pi`

`Pi.constAlgHom R I B` is an `AlgHom` from `B` to the functions `I → B`, and `Pi.constAlgHom_apply` gives its value. The index type comes before $B$ in the arguments.

<?decl Pi.constAlgHom?>
:::

**Definition (Restriction of scalars of a subalgebra).** Let $R \to S \to A$ be a tower: $S$ is an $R$-algebra, $A$ is an $S$-algebra and an $R$-algebra, and $r a = (r \cdot 1_S) a$ for $r \in R$ and $a \in A$. Each $S$-subalgebra $U$ of $A$ is an $R$-subalgebra, with the same elements.

This lets a result on $R$-subalgebras apply to $S$-subalgebras. The proposition below proves that $U$ is an $R$-subalgebra.

::: mathlib
`Subalgebra.restrictScalars` · `Mathlib.Algebra.Algebra.Subalgebra.Tower`

`Subalgebra.restrictScalars R U` needs `IsScalarTower R S A`. `Subalgebra.mem_restrictScalars` and `Subalgebra.coe_restrictScalars` say that the elements do not change, and `Subalgebra.restrictScalars_injective` says that no information is lost.

<?decl Subalgebra.restrictScalars?>
:::

**Definition (Restriction of scalars of an isomorphism).** In a tower $R \to S \to A$ and $R \to S \to B$, each isomorphism of $S$-algebras $A \cong B$ is an isomorphism of $R$-algebras, with the same function.

This is the form for isomorphisms of `AlgHom.restrictScalars`, which Section 8 gives for homomorphisms.

::: mathlib
`AlgEquiv.restrictScalars` · `Mathlib.Algebra.Algebra.Tower`

`AlgEquiv.restrictScalars R f` has the same function as `f` by `AlgEquiv.restrictScalars_apply`, and `AlgEquiv.restrictScalars_injective` says that two $S$-isomorphisms with the same restriction are equal.

<?decl AlgEquiv.restrictScalars?>
:::

**Definition (The original module of a restriction of scalars).** Let $S$ be an $R$-algebra and $M$ an $S$-module. The type `RestrictScalars R S M` is a copy of $M$ that carries the $R$-module structure $r m = (r \cdot 1_S) m$. The original $S$-module structure on this copy is a separate definition, which the library uses as a local instance.

The copy exists so that the $R$-module structure from $S$ does not conflict with another $R$-module structure on $M$. The original structure is needed in a few proofs, for example to prove that the copy is a tower $R \to S \to M$.

::: mathlib
`RestrictScalars.moduleOrig` · `Mathlib.Algebra.Algebra.RestrictScalars`

This is a `def` and not an instance, so it acts only where a proof installs it. The usual instances of the copy are `RestrictScalars.module` and `RestrictScalars.algebra`, and `RestrictScalars.addEquiv` is the identity map to $M$.

<?decl RestrictScalars.moduleOrig?>
:::

**Definition (Pointwise action on submodules).** Let a monoid $G$ act on an $R$-algebra $A$ by ring automorphisms that commute with the scalars. Then $G$ acts on the $R$-submodules of $A$ by $g \cdot M = \{g(m) : m \in M\}$.

The submodules of $A$ form a semiring, with the product $MN$ of Section 9 and the unit $1 = R \cdot 1_A$. The action of $G$ respects this semiring structure, as the proposition below proves. So the Galois group of a field extension acts on the fractional ideals, for example.

::: mathlib
`Submodule.pointwiseMulSemiringAction` · `Mathlib.Algebra.Algebra.Operations`

It is a `MulSemiringAction` on `Submodule R A`, available as an instance in the `Pointwise` scope. It extends `Submodule.pointwiseDistribMulAction`, which acts only on the additive structure.

<?decl Submodule.pointwiseMulSemiringAction?>
:::

### Theorems and proofs

#### New algebras and maps

**Proposition (The range is a subalgebra).** Let $f : A \to B$ be a homomorphism of $R$-algebras. Then $f(A)$ is a subalgebra of $B$, and $f$ is surjective exactly when $f(A) = B$. For a second homomorphism $g : B \to C$, $(g \circ f)(A) = g(f(A))$.

*Proof.* The set $f(A)$ is closed under sums and products, since $f(a) + f(a') = f(a + a')$ and $f(a) f(a') = f(aa')$. It contains the scalars, since $r \cdot 1_B = f(r \cdot 1_A)$. The second claim is the definition of a surjective map, and the third is the equality of sets $\{g(f(a))\} = g(\{f(a)\})$. $\square$

**Proposition (Universal property of the product).** Each evaluation map $\mathrm{ev}_j$ is a homomorphism of $R$-algebras. For each family of homomorphisms $f_i : B \to A_i$ there is exactly one homomorphism $f : B \to \prod_i A_i$ with $\mathrm{ev}_i \circ f = f_i$ for each $i$, namely $f(b) = (f_i(b))_i$. The diagonal map $d : B \to B^I$ is the case $A_i = B$ and $f_i = \mathrm{id}$.

*Proof.* The operations of the product are taken in each coordinate, so $\mathrm{ev}_j$ preserves sums, products and scalars. The map $f$ is a homomorphism because each coordinate $f_i$ is one, and the condition $\mathrm{ev}_i \circ f = f_i$ fixes each coordinate of $f(b)$, so $f$ is unique. For $f_i = \mathrm{id}$, the element $f(b)$ is the constant family $b$. $\square$

In Mathlib the map $f$ is `AlgHom.pi`, and the structure of the product algebra is the instance `Pi.algebra` of Section 8.

**Proposition (The action on submodules respects products).** In the situation of the pointwise action, $g \cdot (MN) = (g \cdot M)(g \cdot N)$ and $g \cdot 1 = 1$ for each $g \in G$ and all submodules $M, N$.

*Proof.* The automorphism $g$ commutes with the scalars, so it is a homomorphism of $R$-algebras $A \to A$. The product $MN$ is the submodule spanned by the products $mn$, and the image of a span is the span of the images. So $g(MN)$ is spanned by the elements $g(mn) = g(m) g(n)$, and this is $(g \cdot M)(g \cdot N)$. Last, $g(R \cdot 1_A) = R \cdot g(1_A) = R \cdot 1_A$. $\square$

#### Towers

**Proposition (Restriction of scalars).** In a tower $R \to S \to A$, an $S$-subalgebra $U$ of $A$ is an $R$-subalgebra. An isomorphism $f : A \to B$ of $S$-algebras in two towers is an isomorphism of $R$-algebras.

*Proof.* The set $U$ is closed under sums and products. For $r \in R$, the element $r \cdot 1_A = (r \cdot 1_S) \cdot 1_A$ is the image of the scalar $r \cdot 1_S$ of $S$, so it is in $U$. For the isomorphism, $f(r a) = f((r \cdot 1_S) a) = (r \cdot 1_S) f(a) = r f(a)$, by the tower law in $A$ and in $B$. So $f$ is $R$-linear. It is a bijective ring homomorphism, so it is an isomorphism of $R$-algebras. $\square$

The converse is false: an isomorphism of $R$-algebras need not be $S$-linear. The example of complex conjugation below shows this.

#### Central algebras and tensor products

Recall from Section 10 that a $K$-algebra $D$ is central when its center $Z(D)$ is the image of $K$.

**Proposition (A ring is central over itself).** Each commutative semiring $K$ is a central $K$-algebra.

*Proof.* The structure map of $K$ over itself is the identity, so its image is all of $K$. So $Z(K) \subseteq K$ is the image of $K$. $\square$

::: mathlib
`Algebra.IsCentral.self` · `Mathlib.Algebra.Central.Basic`

An instance for each `CommSemiring K`. With `Algebra.IsCentral.of_algEquiv` it gives that each algebra isomorphic to $K$ is central.

<?decl Algebra.IsCentral.self?>
:::

**Theorem (Centralizer of a tensor factor).** Let $A$ and $B$ be $R$-algebras, with $A$ free as an $R$-module. In $A \otimes_R B$, the set of the elements that commute with each $1 \otimes b$ is the subalgebra $A \otimes Z(B)$, the range of the map $A \otimes Z(B) \to A \otimes B$ induced by the inclusion $Z(B) \to B$.

*Proof.* Let $(e_i)_{i \in I}$ be a basis of $A$. Each element of $A \otimes_R B$ has a unique form $x = \sum_i e_i \otimes b_i$ with finitely many $b_i \neq 0$, because $A \otimes_R B$ is the direct sum of the copies $e_i \otimes B$. For $b \in B$,
$$x(1 \otimes b) = \sum_i e_i \otimes b_i b, \qquad (1 \otimes b)x = \sum_i e_i \otimes b b_i.$$
By the uniqueness of the form, these are equal exactly when $b_i b = b b_i$ for each $i$. So $x$ commutes with each $1 \otimes b$ exactly when each $b_i$ is in $Z(B)$, that is, when $x$ is in the range of $A \otimes Z(B)$. $\square$

::: mathlib
`Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct` · `Mathlib.Algebra.Algebra.Subalgebra.Centralizer`

The left side is `Subalgebra.centralizer R` of the range of `Algebra.TensorProduct.includeRight`, the map $b \mapsto 1 \otimes b$. The right side is the range of `Algebra.TensorProduct.map (AlgHom.id R A) (Subalgebra.center R B).val`. The hypothesis is `Module.Free R A`, and the theorem `Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct` is the form for the left factor.

<?decl Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct?>
:::

**Theorem (Central factors of a tensor product).** Let $K$ be a field and let $B$ and $C$ be $K$-algebras with $C \neq 0$. If $B \otimes_K C$ is central over $K$, then $B$ is central over $K$. In the same way, if $B \neq 0$ and $B \otimes_K C$ is central, then $C$ is central.

*Proof.* Let $z \in Z(B)$. The element $z \otimes 1$ commutes with each pure tensor, since $(z \otimes 1)(b \otimes c) = zb \otimes c = bz \otimes c = (b \otimes c)(z \otimes 1)$. The pure tensors span $B \otimes_K C$, so $z \otimes 1$ is in the center, and there is $k \in K$ with $z \otimes 1 = k(1 \otimes 1) = (k \cdot 1_B) \otimes 1$. Now the map $b \mapsto b \otimes 1$ is injective: since $C \neq 0$, the element $1_C$ is not zero, so it is part of a basis of the vector space $C$. By the direct sum form of the last proof, $b \otimes 1$ is the coordinate of $b$ at this basis vector. So $z = k \cdot 1_B$, and $B$ is central. For $C$, the map $b \otimes c \mapsto c \otimes b$ is an isomorphism $B \otimes_K C \cong C \otimes_K B$, and an isomorphic algebra has the same center. So the first part applies to $C \otimes_K B$. $\square$

The hypothesis $C \neq 0$ is needed: if $C = 0$, then $B \otimes_K C = 0$ is central for each $B$.

::: mathlib
`Algebra.IsCentral.left_of_tensor_of_field` · `Mathlib.Algebra.Central.TensorProduct`

The hypotheses are `Field K`, `Nontrivial C` and the instance `Algebra.IsCentral K (TensorProduct K B C)`. The first step is `Algebra.TensorProduct.includeLeft_map_center_le`. Over a general ring, `Algebra.IsCentral.left_of_tensor` asks that $B$ is flat and that the structure map of $C$ is injective.

<?decl Algebra.IsCentral.left_of_tensor_of_field?>
:::

::: mathlib
`Algebra.IsCentral.right_of_tensor_of_field` · `Mathlib.Algebra.Central.TensorProduct`

The mirror form, with `Nontrivial B`. The proof uses `Algebra.TensorProduct.comm` and `Algebra.IsCentral.of_algEquiv`.

<?decl Algebra.IsCentral.right_of_tensor_of_field?>
:::

### Examples

**Example (A range in the real numbers).** Let $f : \mathbb{Q}[X] \to \mathbb{R}$ be the homomorphism of $\mathbb{Q}$-algebras with $f(X) = \sqrt{2}$. Division by $X^2 - 2$ writes each polynomial as $p = q(X^2 - 2) + a + bX$ with $a, b \in \mathbb{Q}$. Since $f(X^2 - 2) = 0$, $f(p) = a + b\sqrt{2}$. So the range of $f$ is the subalgebra $\{a + b\sqrt{2} : a, b \in \mathbb{Q}\}$. The proposition on ranges confirms that this set is closed under products: $(a + b\sqrt{2})(c + d\sqrt{2}) = (ac + 2bd) + (ad + bc)\sqrt{2}$.

**Example (Coordinates of $\mathbb{R}^3$).** Let $I = \{0, 1, 2\}$ and $A_i = \mathbb{R}$ for each $i$, so that $\prod_i A_i = \mathbb{R}^3$ with the operations in each coordinate. The map $\mathrm{ev}_1$ sends $(x, y, z)$ to $y$, and the diagonal map sends $r$ to $(r, r, r)$, which is the structure map of $\mathbb{R}^3$. By the universal property, the family $(\mathrm{ev}_0, \mathrm{ev}_1, \mathrm{ev}_2)$ gives the identity of $\mathbb{R}^3$, and the family $(\mathrm{ev}_1, \mathrm{ev}_0, \mathrm{ev}_2)$ gives the automorphism that exchanges the first two coordinates.

**Counterexample (Complex conjugation).** Take the tower $\mathbb{R} \to \mathbb{C} \to \mathbb{C}$. The map $z \mapsto \bar z$ is an isomorphism of $\mathbb{R}$-algebras $\mathbb{C} \to \mathbb{C}$. It is not an isomorphism of $\mathbb{C}$-algebras, since $\overline{i \cdot 1} = -i \neq i \cdot \bar 1$. So the restriction of scalars of isomorphisms is injective but not surjective. In the same way, the subalgebra $\mathbb{R}$ of $\mathbb{C}$ is an $\mathbb{R}$-subalgebra that is not the restriction of a $\mathbb{C}$-subalgebra.

**Example (A tensor product that is not central).** The field $\mathbb{C}$ is not central over $\mathbb{R}$, since $Z(\mathbb{C}) = \mathbb{C}$. By the theorem on central factors, $\mathbb{C} \otimes_{\mathbb{R}} C$ is not central over $\mathbb{R}$ for each nonzero $\mathbb{R}$-algebra $C$. For $C = \mathbb{C}$ this agrees with a direct computation: the element $i \otimes 1$ is central and it is not a real multiple of $1 \otimes 1$. The centralizer theorem gives more: the centralizer of $1 \otimes C$ in $\mathbb{C} \otimes_{\mathbb{R}} C$ is $\mathbb{C} \otimes Z(C)$, and it contains $\mathbb{C} \otimes 1$.

### The library around it

- `AlgHom.rangeRestrict`: the surjective map $A \to f(A)$ with the same values as $f$.
- `AlgHom.pi`: the map into a product from a family of maps, the existence part of the universal property.
- `AlgHom.restrictScalars`: the restriction of scalars for homomorphisms, in Section 8.
- `RestrictScalars.addEquiv`: the identity map from `RestrictScalars R S M` to $M$, as an additive isomorphism.
- `Submodule.map_mul`: the image of a product of submodules under an algebra map is the product of the images.
- `Subalgebra.centralizer` and `Subalgebra.center`: the centralizer of a set and the center, as subalgebras.
- `Algebra.IsCentral.of_algEquiv`: an algebra isomorphic to a central algebra is central.
- `Algebra.IsCentral.center_eq_bot`: the center of a central algebra is the image of $K$, in Section 10.

### Exercises

1. (A) Let $f : \mathbb{R}[X] \to \mathbb{C}$ be the $\mathbb{R}$-algebra map with $f(X) = i$. Show that the range of $f$ is $\mathbb{C}$.
2. (A) Show that the range of the diagonal map $B \to B^I$ is the set of constant families, and that the map is injective when $I$ is not empty.
3. (A) Let $U$ be a $\mathbb{C}$-subalgebra of the $2 \times 2$ complex matrices. Show directly that $U$ is an $\mathbb{R}$-subalgebra.
4. (B) Let $g$ be the automorphism $a + b\sqrt{2} \mapsto a - b\sqrt{2}$ of $\mathbb{Q}(\sqrt{2})$, and let $M = \mathbb{Z}[\sqrt{2}]$ as a $\mathbb{Z}$-submodule. Compute $g \cdot M$ and check $g \cdot (MM) = (g \cdot M)(g \cdot M)$.
5. (B) Prove the centralizer theorem for $A = R^n$, using the basis of the standard vectors and the isomorphism $R^n \otimes_R B \cong B^n$.
6. (B) Let $A$ be free over $R$. Find the centralizer of $1 \otimes B$ in $A \otimes_R B$ when $B$ is commutative, and explain the result with the centralizer theorem.
7. (C) Let $K$ be a field and $B$, $C$ two $K$-algebras. Use the centralizer theorem for both factors to prove that $Z(B \otimes_K C) = Z(B) \otimes Z(C)$.

### Notes and history

The centralizer theorem for tensor products is a step of the theory of central simple algebras, which leads to the double centralizer theorem and the Brauer group. The restriction of scalars is also called the forgetful functor from $S$-algebras to $R$-algebras. Its left adjoint is the extension of scalars $A \mapsto S \otimes_R A$.

### Reference

<?reference?>
