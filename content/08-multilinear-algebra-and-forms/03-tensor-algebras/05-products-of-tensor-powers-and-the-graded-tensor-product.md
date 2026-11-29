---
title: Products of tensor powers and the graded tensor product
kind: theory
modules:
  - Mathlib.LinearAlgebra.PiTensorProduct.Basic
  - Mathlib.LinearAlgebra.TensorPower.Basic
  - Mathlib.LinearAlgebra.PiTensorProduct.Dual
  - Mathlib.LinearAlgebra.TensorProduct.Graded.External
  - Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
explains:
  E3: [TensorProduct.gradedMul]
  E2: [PiTensorProduct.liftAddHom, PiTensorProduct.tmulEquiv, TensorPower.gsemiring, TensorPower.galgebra, PiTensorProduct.dualDistrib, TensorProduct.gradedComm, GradedTensorProduct.instAlgebra, GradedTensorProduct.liftEquiv]
  E1: auto
lower:
  PiTensorProduct.liftAddHom: "the additive step of the construction behind PiTensorProduct.lift"
  PiTensorProduct.tmulEquiv: "the form of TensorPower.mulEquiv for two index types and their disjoint union"
  TensorPower.gsemiring: "the graded semiring built from the product TensorPower.mulEquiv"
  TensorPower.galgebra: "the scalars of TensorPower.gsemiring in degree 0, by TensorPower.algebraMap₀"
  PiTensorProduct.dualDistrib: "the map behind PiTensorProduct.dualDistribEquiv, bijective only for finite free factors"
  TensorProduct.gradedComm: "the braiding with the Koszul sign, a step in the definition of TensorProduct.gradedMul"
  GradedTensorProduct.instAlgebra: "the algebra structure that TensorProduct.gradedMul gives to GradedTensorProduct"
  GradedTensorProduct.liftEquiv: "the bijection form of GradedTensorProduct.lift"
families: []
requires: [V08.C01, V08.C02, V07.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products of tensor powers and the graded tensor product

### Overview

Section 1 builds the tensor product $\bigotimes_i M_i$ of a family and the isomorphism $M^{\otimes n} \otimes M^{\otimes m} \cong M^{\otimes (n+m)}$. This section gives the supporting results that turn these constructions into rings. First, it describes how additive maps leave $\bigotimes_i M_i$, and how two families join into one family on a disjoint union of indices. Second, it proves that the tensor powers form a graded algebra, with the scalars in degree $0$. Third, it gives the pairing between the tensor product of the duals and the dual of the tensor product. The last part treats the graded tensor product $A \mathbin{\hat\otimes} B$ of two graded algebras, whose product has the Koszul sign. Section 3 of this chapter is a guide to the library of the graded tensor product. This section defines the product and proves that it is associative. Chapters 4 and 7 use it for exterior and Clifford algebras.

### Definitions

In this section $R$ is a commutative ring, and unmarked tensor products are over $R$.

**Definition (Additive maps out of $\bigotimes_i M_i$).** Section 1 builds $\bigotimes_i M_i$ as a quotient of the free additive monoid on the pairs $(r, f)$, with $r \in R$ and $f = (f_i) \in \prod_i M_i$. The pair $(r, f)$ stands for $r \bigotimes_i f_i$. Let $\varphi$ be a function on these pairs with values in an additive monoid $F$. Assume five rules: $\varphi(r, f) = 0$ if some $f_i = 0$; $\varphi(0, f) = 0$; $\varphi$ is additive in each $f_i$; $\varphi(r, f) + \varphi(r', f) = \varphi(r + r', f)$; and $\varphi$ of $(r, f)$ with $f_i$ replaced by $r' f_i$ is $\varphi(r' r, f)$. Then $\varphi$ gives an additive map $\bigotimes_i M_i \to F$ with $r \bigotimes_i f_i \mapsto \varphi(r, f)$. This is the step that the universal property of Section 1 uses: a multilinear map gives such a $\varphi$.

**Definition (Joining two families).** For index sets $\iota$ and $\iota_2$, the map
$$\Big(\bigotimes_{i \in \iota} M\Big) \otimes \Big(\bigotimes_{j \in \iota_2} M\Big) \to \bigotimes_{k \in \iota \sqcup \iota_2} M, \quad \Big(\bigotimes_i a_i\Big) \otimes \Big(\bigotimes_j b_j\Big) \mapsto \bigotimes_k c_k,$$
with $c_k = a_k$ for $k \in \iota$ and $c_k = b_k$ for $k \in \iota_2$, joins the two families. The proposition below proves that it is an isomorphism. For $\iota = \{1, \dots, n\}$ and $\iota_2 = \{1, \dots, m\}$, followed by a renaming of $\iota \sqcup \iota_2$ as $\{1, \dots, n + m\}$, it is the isomorphism $\mu$ of Section 1.

**Definition (Graded product of tensor powers).** For $x \in M^{\otimes i}$ and $y \in M^{\otimes j}$, let $x y = \mu(x \otimes y) \in M^{\otimes (i+j)}$. The unit is $1 \in R \cong M^{\otimes 0}$, where $M^{\otimes 0}$ is the tensor product of the empty family. The map $R \to M^{\otimes 0}$, $r \mapsto r \cdot 1$, puts the scalars in degree $0$. With these data, the direct sum $\bigoplus_n M^{\otimes n}$ is a graded algebra, by the theorem below.

**Definition (Product of linear forms).** Let $\iota$ be finite, and let $M_i^*$ be the dual of $M_i$. The map
$$\bigotimes_i M_i^* \to \Big(\bigotimes_i M_i\Big)^*, \quad \bigotimes_i f_i \mapsto \Big(\bigotimes_i m_i \mapsto \prod_i f_i(m_i)\Big),$$
is linear. It exists by the universal property of Section 1, twice: the product $\prod_i f_i(m_i)$ is multilinear in $(m_i)$ for fixed $f$, and the resulting form is multilinear in $(f_i)$. Section 4 proves that it is an isomorphism for finite free $M_i$.

For the graded tensor product, let $\iota$ be a commutative semiring of degrees, such as $\mathbb{N}$, $\mathbb{Z}$ or $\mathbb{Z}/2$, with signs $(-1)^i \in \{\pm 1\}$ that satisfy $(-1)^{i + j} = (-1)^i (-1)^j$. Then $(-1)^{(i + j) k} = (-1)^{i k} (-1)^{j k}$. Let $A = \bigoplus_i \mathcal{A}_i$ and $B = \bigoplus_j \mathcal{B}_j$ be graded $R$-algebras in the sense of Section 1. Write $|a| = i$ for $a \in \mathcal{A}_i$.

**Definition (Braiding with the Koszul sign).** The linear map $\tau : A \otimes B \to B \otimes A$ is given on homogeneous pure tensors by $\tau(a \otimes b) = (-1)^{|b| |a|} \, b \otimes a$. It exists since $A \otimes B = \bigoplus_{i, j} \mathcal{A}_i \otimes \mathcal{B}_j$ by Section 2 of Chapter 2, and it is defined on each summand. The braiding $\tau'$ of $B \otimes A$ is its inverse, since $(-1)^{|a| |b|} (-1)^{|b| |a|} = 1$.

**Definition (Graded tensor product).** The product on $A \otimes B$ is the bilinear map
$$(a \otimes b)(a' \otimes b') = (-1)^{|b| |a'|} \, (a a') \otimes (b b')$$
for homogeneous $b$ and $a'$. As a composite of linear maps, it is $A \otimes B \otimes A \otimes B \to A \otimes A \otimes B \otimes B \to A \otimes B$: the braiding $\tau$ on the middle factors $B \otimes A$, then the products of $A$ and of $B$. The unit is $1 \otimes 1$. With this product, $A \otimes B$ is the graded tensor product $A \mathbin{\hat\otimes} B$. The sign is the reason for the construction: in $A \mathbin{\hat\otimes} B$, odd elements of $A$ and of $B$ anticommute, as they do in an exterior algebra.

::: mathlib
`TensorProduct.gradedMul` · `Mathlib.LinearAlgebra.TensorProduct.Graded.External`

The bilinear map `TensorProduct.gradedMul R 𝒜 ℬ` on `(⨁ i, 𝒜 i) ⊗[R] (⨁ i, ℬ i)`, for `DirectSum.GRing` and `DirectSum.GAlgebra` structures on the families. The signs come from an instance `Module ι (Additive ℤˣ)`. The sign rule on pure tensors is `TensorProduct.tmul_of_gradedMul_of_tmul`.

<?decl TensorProduct.gradedMul?>
:::

On an internal grading, the type `GradedTensorProduct R 𝒜 ℬ` is a copy of $A \otimes B$ with this product. It is an $R$-algebra, with the scalars $r \mapsto r (1 \otimes 1)$ in degree $0$.

### Theorems and proofs

**Proposition (Joining is an isomorphism).** The map of the definition of joining two families is a linear isomorphism.

*Proof.* The map exists by the universal property of Section 1 in $a$, then in $b$, then by the universal property of Chapter 2. A family $c$ on $\iota \sqcup \iota_2$ restricts to a family on $\iota$ and a family on $\iota_2$, and $c \mapsto (\bigotimes_i c_i) \otimes (\bigotimes_j c_j)$ is multilinear. So it gives a linear map in the other direction. The two composites fix the pure tensors, which span. $\square$

**Theorem (Tensor powers form a graded algebra).** The product of the definition makes the family $(M^{\otimes n})_n$ a graded semiring, and $r \mapsto r \cdot 1$ makes it a graded $R$-algebra. So $\bigoplus_n M^{\otimes n}$ is an $R$-algebra.

*Proof.* The product is bilinear, since $\mu$ is linear. So it is additive in each factor and it kills $0$. On pure tensors, $(x_1 \otimes \dots \otimes x_i) (y_1 \otimes \dots \otimes y_j) = x_1 \otimes \dots \otimes x_i \otimes y_1 \otimes \dots \otimes y_j$. The concatenation of three lists does not depend on the brackets, so $(x y) z = x (y z)$ on pure tensors. Both sides are trilinear, and pure tensors span, so the law holds. The two sides lie in $M^{\otimes ((i + j) + k)}$ and $M^{\otimes (i + (j + k))}$, which are the same type only after the identification of the equal numbers. The empty list is a unit for concatenation, so $1 x = x = x 1$. For $r \in R$, $(r \cdot 1) x = r x = x (r \cdot 1)$ by bilinearity. So the scalars are central and the algebra laws hold. Section 1 turns these graded laws into a ring structure on the direct sum. $\square$

::: mathlib
`TensorPower.gsemiring` · `Mathlib.LinearAlgebra.TensorPower.Basic`

The instance `DirectSum.GSemiring fun i ↦ ⨂[R]^i M`, built on `TensorPower.gmonoid`. The laws `TensorPower.mul_assoc`, `TensorPower.one_mul` and `TensorPower.mul_one` hold up to `TensorPower.cast`, the identification of `⨂[R]^i M` with `⨂[R]^j M` for `i = j`. The rule `TensorPower.tprod_mul_tprod` is the concatenation with `Fin.append`.

<?decl TensorPower.gsemiring?>
:::

**Theorem (The graded tensor product is an algebra).** The product of the graded tensor product is associative, and $1 \otimes 1$ is a unit. So $A \mathbin{\hat\otimes} B$ is an $R$-algebra, and the braiding $\tau$ is multiplicative.

*Proof.* Both sides of the associative law are trilinear. So it suffices to check it on homogeneous pure tensors $x_k = a_k \otimes b_k$ for $k = 1, 2, 3$. Write $\alpha_k = |a_k|$ and $\beta_k = |b_k|$. Since $|b_1 b_2| = \beta_1 + \beta_2$,
$$(x_1 x_2) x_3 = (-1)^{\beta_1 \alpha_2} \, (a_1 a_2 \otimes b_1 b_2)(a_3 \otimes b_3) = (-1)^{\beta_1 \alpha_2 + (\beta_1 + \beta_2) \alpha_3} \, a_1 a_2 a_3 \otimes b_1 b_2 b_3.$$
Since $|a_2 a_3| = \alpha_2 + \alpha_3$,
$$x_1 (x_2 x_3) = (-1)^{\beta_2 \alpha_3} \, (a_1 \otimes b_1)(a_2 a_3 \otimes b_2 b_3) = (-1)^{\beta_2 \alpha_3 + \beta_1 (\alpha_2 + \alpha_3)} \, a_1 a_2 a_3 \otimes b_1 b_2 b_3.$$
Both exponents equal $\beta_1 \alpha_2 + \beta_1 \alpha_3 + \beta_2 \alpha_3$, by the rule $(-1)^{(i + j) k} = (-1)^{i k} (-1)^{j k}$. So the two products are equal. The unit $1 \otimes 1$ has degree $0$ in both factors, and $(-1)^{0} = 1$, so $(1 \otimes 1) x = x = x (1 \otimes 1)$. The product is bilinear, so the distributive laws hold, and $r (1 \otimes 1)$ commutes with each element since the scalars of $A$ and $B$ are central and of degree $0$. For the braiding, on homogeneous pure tensors $\tau(x_1 x_2)$ and $\tau(x_1) \tau(x_2)$ are both $\pm \, b_1 b_2 \otimes a_1 a_2$. The sign of the first is $(-1)^{\beta_1 \alpha_2 + (\beta_1 + \beta_2)(\alpha_1 + \alpha_2)}$, and the sign of the second is $(-1)^{\beta_1 \alpha_1 + \beta_2 \alpha_2 + \alpha_1 \beta_2}$. The exponents differ by $2 \beta_1 \alpha_2$, so the signs agree. $\square$

::: mathlib
`GradedTensorProduct.instAlgebra` · `Mathlib.LinearAlgebra.TensorProduct.Graded.Internal`

The instance `Algebra R (GradedTensorProduct R 𝒜 ℬ)` for internal gradings `𝒜 : ι → Submodule R A` and `ℬ : ι → Submodule R B` with `GradedAlgebra` instances, over a commutative ring `R`. The ring structure `GradedTensorProduct.instRing` is the product `TensorProduct.gradedMul` transported along `GradedTensorProduct.auxEquiv`. The laws are `TensorProduct.gradedMul_assoc`, `TensorProduct.one_gradedMul` and `TensorProduct.gradedMul_one`.

<?decl GradedTensorProduct.instAlgebra?>
:::

**Theorem (Universal property, bijective form).** Let $C$ be an $R$-algebra. The map $(f, g) \mapsto h$, with $h(a \otimes b) = f(a) g(b)$, is a bijection from the pairs of algebra maps $f : A \to C$ and $g : B \to C$ with $f(a) g(b) = (-1)^{|b| |a|} g(b) f(a)$ for homogeneous $a$ and $b$, to the algebra maps $A \mathbin{\hat\otimes} B \to C$.

*Proof.* Section 3 of this chapter proves that $h$ is an algebra map. The inclusions $a \mapsto a \otimes 1$ and $b \mapsto 1 \otimes b$ are algebra maps, since the sign is $1$ when a factor is $1$. For an algebra map $k$ out of $A \mathbin{\hat\otimes} B$, let $f = k(\cdot \otimes 1)$ and $g = k(1 \otimes \cdot)$. Since $(1 \otimes b)(a \otimes 1) = (-1)^{|b| |a|} \, a \otimes b$ and $(a \otimes 1)(1 \otimes b) = a \otimes b$, the pair $(f, g)$ has the sign condition. The two constructions are inverse: $h$ restricts to $f$ and $g$, and $k(a \otimes b) = k(a \otimes 1) k(1 \otimes b)$. $\square$

### Examples

**Example (Products of tensors in $\mathbb{Q}^2$).** Let $M = \mathbb{Q}^2$. In $\bigoplus_n M^{\otimes n}$, the product of $e_1 \otimes e_2 \in M^{\otimes 2}$ and $e_1 \in M^{\otimes 1}$ is $e_1 \otimes e_2 \otimes e_1 \in M^{\otimes 3}$. The other order gives $e_1 \otimes e_1 \otimes e_2$. These are two different basis vectors of $M^{\otimes 3}$ by Section 1, so the algebra is not commutative.

**Example (A product of linear forms).** Let $M_1 = M_2 = \mathbb{Q}^2$ with the dual basis $e_1^*, e_2^*$. The form $e_1^* \otimes e_2^*$ sends $x \otimes y$ to $x_1 y_2$. On the tensor $t = e_1 \otimes e_2 - e_2 \otimes e_1$, it takes the value $1 \cdot 1 - 0 \cdot 0 = 1$. The form $e_1^* \otimes e_2^* - e_2^* \otimes e_1^*$ takes the value $2$ on $t$.

**Example (Trivial grading).** If $B$ is in degree $0$, then each sign $(-1)^{|b| |a'|}$ is $1$. The graded tensor product is then the tensor product of algebras of Chapter 2, Section 4. So the signs change the product only when both factors have elements of odd degree.

**Example (The quaternions as a graded tensor product).** Grade $\mathbb{C}$ over $\mathbb{R}$ by $\mathbb{Z}/2$, with $\mathbb{R}$ in degree $0$ and $\mathbb{R} i$ in degree $1$. In $\mathbb{C} \mathbin{\hat\otimes} \mathbb{C}$, let $u = i \otimes 1$ and $v = 1 \otimes i$. Then $u v = i \otimes i$, and $v u = (-1)^{1 \cdot 1} \, i \otimes i = -u v$. Also $u^2 = i^2 \otimes 1 = -1$ and $v^2 = -1$. In the quaternions $\mathbb{H}$, the elements $i$ and $j$ anticommute, so the maps $f(z) = z$ and $g(a + b i) = a + b j$ have the sign condition of the universal property. They give an algebra map $h : \mathbb{C} \mathbin{\hat\otimes} \mathbb{C} \to \mathbb{H}$ with $h(u) = i$, $h(v) = j$ and $h(u v) = k$. Its image contains the basis $1, i, j, k$, so $h$ is surjective. Both algebras have real dimension $4$, so $h$ is an isomorphism. In the ungraded product, $(i \otimes i)^2 = 1$, and $\mathbb{C} \otimes \mathbb{C} \cong \mathbb{C} \times \mathbb{C}$ by Chapter 2, Section 4. The sign changes the algebra.

### The library around it

- `PiTensorProduct.liftAddHom`: from `φ : R × (Π i, s i) → F` and the five rules, an additive map `(⨂[R] i, s i) →+ F`. The basic pairs are `PiTensorProduct.tprodCoeff`.
- `PiTensorProduct.tmulEquiv`: the equivalence `(⨂[R] (_ : ι), M) ⊗[R] (⨂[R] (_ : ι₂), M) ≃ₗ[R] ⨂[R] (_ : ι ⊕ ι₂), M`, with `PiTensorProduct.tmulEquiv_apply`. The form `PiTensorProduct.tmulEquivDep` allows a different module at each index.
- `TensorPower.galgebra`: the instance `DirectSum.GAlgebra R fun i ↦ ⨂[R]^i M`, with the scalars given by `TensorPower.algebraMap₀ : R ≃ₗ[R] ⨂[R]^0 M`. The rules `TensorPower.algebraMap₀_mul` and `TensorPower.mul_algebraMap₀` make them central.
- `PiTensorProduct.dualDistrib`: the linear map `(⨂[R] i, Module.Dual R (M i)) →ₗ[R] Module.Dual R (⨂[R] i, M i)` for finite `ι`, with `PiTensorProduct.dualDistrib_apply` for the product formula.
- `TensorProduct.gradedComm`: the equivalence $\tau$ from `(⨁ i, 𝒜 i) ⊗[R] (⨁ i, ℬ i)` to `(⨁ i, ℬ i) ⊗[R] (⨁ i, 𝒜 i)`, with `TensorProduct.gradedComm_of_tmul_of` for the sign and `TensorProduct.gradedComm_symm` for the inverse. The lemma `TensorProduct.gradedComm_gradedMul` says that it is multiplicative.
- `GradedTensorProduct.liftEquiv`: the bijection of the last theorem, from the subtype of pairs with the sign condition to `GradedTensorProduct R 𝒜 ℬ →ₐ[R] C`. Its parts are `GradedTensorProduct.lift`, `GradedTensorProduct.includeLeft` and `GradedTensorProduct.includeRight`.

### Exercises

1. (A) Let $M = \mathbb{Q}^2$. Compute the product of $e_1 + e_2 \in M^{\otimes 1}$ with itself in $M^{\otimes 2}$, and write it in the basis $e_i \otimes e_j$.
2. (A) Show that the product of linear forms sends $\bigotimes_i f_i$ to $0$ when some $f_i$ is $0$, directly from the formula.
3. (B) Show that the joining isomorphism for $\iota = \emptyset$ is the unit isomorphism $R \otimes N \cong N$ of Chapter 2, where $N = \bigotimes_{j \in \iota_2} M$.
4. (B) In $\mathbb{C} \mathbin{\hat\otimes} \mathbb{C}$ of the last example, compute $(1 \otimes 1 + i \otimes i)^2$ and compare with the ungraded tensor product.
5. (B) Let $A = B = \mathbb{Q}[e]/(e^2)$ with $e$ in degree $1$, graded by $\mathbb{N}$. Show that $(e \otimes 1 + 1 \otimes e)^2 = 0$ in $A \mathbin{\hat\otimes} B$, but not in $A \otimes B$.
6. (C) Show that $\mathbb{C} \mathbin{\hat\otimes} \mathbb{C} \mathbin{\hat\otimes} \mathbb{C}$, with $\mathbb{C}$ graded as in the last example, contains three anticommuting elements $u_1, u_2, u_3$ with $u_k^2 = -1$. Compute $(u_1 u_2 u_3)^2$.
7. (B) Prove that the braiding $\tau$ is multiplicative on the example of $\mathbb{C} \mathbin{\hat\otimes} \mathbb{C}$: compute $\tau(u v)$ and $\tau(u) \tau(v)$ in $\mathbb{C} \mathbin{\hat\otimes} \mathbb{C}$.

### Notes and history

The sign rule of the graded tensor product is the Koszul sign rule: when two homogeneous elements pass each other, the product gains the factor $(-1)^{|x| |y|}$. Bourbaki treats this product in Algebra, Chapter III. The quaternion example is the first case of the isomorphism $\mathrm{Cl}(Q_1 \oplus Q_2) \cong \mathrm{Cl}(Q_1) \mathbin{\hat\otimes} \mathrm{Cl}(Q_2)$ of Chapter 7.

### Reference

<?reference?>
