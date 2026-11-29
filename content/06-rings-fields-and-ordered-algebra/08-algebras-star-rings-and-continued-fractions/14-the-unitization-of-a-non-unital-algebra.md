---
title: The unitization of a non-unital algebra
kind: theory
modules:
  - Mathlib.Algebra.Algebra.Unitization
  - Mathlib.Algebra.Algebra.NonUnitalHom
  - Mathlib.Algebra.Algebra.Subalgebra.Unitization
explains:
  E3: [Unitization]
  E2: [NonUnitalAlgHom, AlgHom.toNonUnitalAlgHom, Unitization.inr, NonUnitalAlgHom.toAlgHom, NonUnitalSubalgebra.unitization]
  E1: auto
lower:
  NonUnitalAlgHom: "the non-unital form of the definition AlgHom of Section 1, used here only as the input of Unitization.lift"
  AlgHom.toNonUnitalAlgHom: "the forgetful map from AlgHom to NonUnitalAlgHom, used to restrict a map on Unitization R A to A"
  Unitization.inr: "the inclusion of A into Unitization R A, one of the first properties of the definition Unitization"
  NonUnitalAlgHom.toAlgHom: "the forward direction of the equivalence Unitization.lift, as a function"
  NonUnitalSubalgebra.unitization: "the special case of Unitization.lift for the inclusion of a subalgebra, with range Algebra.adjoin by NonUnitalSubalgebra.unitization_range"
families: []
requires: [V06.C01, V06.C02, V06.C03, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The unitization of a non-unital algebra

### Overview

Section 11 lists the library of non-unital algebras and of the unitization. This section gives the theory behind that library with full proofs. A non-unital algebra $A$ over a commutative ring $R$ has an addition, a scalar action and an associative product, but possibly no unit. Examples are the ideals of a ring, the sequences that tend to $0$, and the continuous functions on $\mathbb{R}$ that vanish at infinity. Many theorems of algebra need a unit. The unitization $R \oplus A$ adds a unit to $A$ in the most economical way, and it keeps a copy of $A$ inside it as an ideal.

The main facts are three. First, $R \oplus A$ is a unital $R$-algebra. Second, it has a universal property: a non-unital algebra map from $A$ to a unital algebra $C$ extends in exactly one way to a unital algebra map from $R \oplus A$ to $C$. Third, for a non-unital subalgebra $s$ of a unital algebra, the extension of the inclusion has the range $\operatorname{Algebra.adjoin}(s)$. Over a field and with $1 \notin s$, it is an isomorphism onto this range. The spectrum of Section 15 uses the unitization to define the quasispectrum of an element of a non-unital algebra.

In this section $R$ is a commutative semiring. A non-unital $R$-algebra is a non-unital semiring $A$ with an $R$-module structure such that $(ra)b = r(ab)$ and $a(rb) = r(ab)$ for $r \in R$ and $a, b \in A$. In Mathlib these two laws are the classes `IsScalarTower R A A` and `SMulCommClass R A A`.

### Definitions

**Definition (Non-unital algebra homomorphism).** Let $A$ and $B$ be non-unital $R$-algebras. A non-unital algebra homomorphism $f : A \to B$ is a map with $f(a + b) = f(a) + f(b)$, $f(ab) = f(a) f(b)$ and $f(ra) = r f(a)$ for all $r \in R$ and $a, b \in A$.

This is the definition of an algebra homomorphism in Section 1 without the condition $f(1) = 1$. It is the correct notion of a map between algebras that have no unit, and it is the input of the universal property below. Each unital algebra map between unital algebras is also a non-unital one.

::: mathlib
`NonUnitalAlgHom` · `Mathlib.Algebra.Algebra.NonUnitalHom`

Mathlib writes `A →ₙₐ[R] B`. The structure is more general: it is defined over a monoid map $\phi : R \to S$, as a semilinear map `A →ₛₙₐ[φ] B`, and the notation `A →ₙₐ[R] B` is the case $\phi = \mathrm{id}$.

<?decl NonUnitalAlgHom?>
:::

The forgetful map from unital to non-unital maps forgets only the condition on the unit.

::: mathlib
`AlgHom.toNonUnitalAlgHom` · `Mathlib.Algebra.Algebra.NonUnitalHom`

The map sends `f : A →ₐ[R] B` to the same function as an element of `A →ₙₐ[R] B`. The lemma `AlgHom.coe_toNonUnitalAlgHom` says that the underlying function does not change.

<?decl AlgHom.toNonUnitalAlgHom?>
:::

**Definition (Unitization).** Let $A$ be a non-unital $R$-algebra. The unitization $R \oplus A$ is the set $R \times A$ with the addition and the scalar action of the product module, $(r, a) + (s, b) = (r + s, a + b)$ and $t(r, a) = (tr, ta)$, and with the product
$$(r, a)(s, b) = (rs, \ rb + sa + ab).$$

The idea is to add a formal unit $1$ to $A$ and to compute with the sums $r \cdot 1 + a$. The product of two such sums is $(r + a)(s + b) = rs + rb + sa + ab$, and this is the formula. The pair $(1, 0)$ plays the role of the unit. The first properties are the following. Proofs are in the next part.

1. $R \oplus A$ is a unital $R$-algebra, with the unit $(1, 0)$ and the structure map $r \mapsto (r, 0)$. It is commutative when $A$ is commutative.
2. The map $\iota : A \to R \oplus A$, $a \mapsto (0, a)$, is an injective non-unital algebra map.
3. Each element is a sum $(r, a) = (r, 0) + \iota(a)$ of a scalar and an element of $A$.
4. The image $\iota(A)$ is a two-sided ideal. It is the kernel of the algebra map $R \oplus A \to R$, $(r, a) \mapsto r$, so $(R \oplus A)/\iota(A) \cong R$.

::: mathlib
`Unitization` · `Mathlib.Algebra.Algebra.Unitization`

Mathlib defines `Unitization R A` as a type synonym for `R × A`, with the underlying pair `Unitization.toProd`. The ring and algebra structures are the instances `Unitization.instRing` and `Unitization.instAlgebra`, and the lemmas `Unitization.fst_mul` and `Unitization.snd_mul` give the two components of a product.

<?decl Unitization?>
:::

**Definition (The inclusion of $A$).** The map $\iota : A \to R \oplus A$ is $\iota(a) = (0, a)$.

It identifies $A$ with an ideal of a unital algebra, so that a question about $A$ can be asked in a ring with a unit.

::: mathlib
`Unitization.inr` · `Mathlib.Algebra.Algebra.Unitization`

Mathlib makes `Unitization.inr` a coercion, so `(a : Unitization R A)` is $(0, a)$. The scalar part $r \mapsto (r, 0)$ is `Unitization.inl`, and `Unitization.inrNonUnitalAlgHom` is $\iota$ as a non-unital algebra map.

<?decl Unitization.inr?>
:::

### Theorems and proofs

**Proposition (The unitization is an algebra).** With the operations above, $R \oplus A$ is a unital $R$-algebra with unit $(1, 0)$. The map $r \mapsto (r, 0)$ is its structure map, and $R \oplus A$ is commutative when $A$ is commutative.

*Proof.* The additive group and the module axioms hold because they hold in each component. The product is biadditive, since each term of $rb + sa + ab$ is additive in $(r, a)$ and in $(s, b)$. For the unit, $(1, 0)(s, b) = (s, 1 b + s \cdot 0 + 0 b) = (s, b)$, and in the same way $(r, a)(1, 0) = (r, a)$. For associativity, expand both sides. The second component of $((r, a)(s, b))(t, c)$ is
$$rs\,c + t\,rb + t\,sa + t(ab) + (rb)c + (sa)c + (ab)c,$$
and the second component of $(r, a)((s, b)(t, c))$ is
$$r\,sc + r\,tb + st\,a + r(bc) + a(sc) + a(tb) + a(bc).$$
The first components are both $rst$. Match the terms: $rs\,c = r\,sc$ and $t\,rb = r\,tb$ and $t\,sa = st\,a$ by the module axioms and the commutativity of $R$. Next, $(rb)c = r(bc)$ by the first compatibility law. The law $a(tb) = t(ab)$ is the second compatibility law. The two laws give $(sa)c = s(ac) = a(sc)$. Last, $(ab)c = a(bc)$ is associativity in $A$. For the structure map, $(r, 0)(s, b) = (rs, rb) = r(s, b)$, so the product with $(r, 0)$ is the scalar action, and $(r, 0)$ commutes with each element by the symmetric formula. If $A$ is commutative, the formula for the product is symmetric in the two factors. $\square$

The proof shows why both compatibility laws are needed. Without them, the terms $(rb)c$ and $a(tb)$ do not match, and the product is not associative.

**Proposition (The ideal $A$).** The map $\iota : A \to R \oplus A$ is an injective non-unital algebra map. Its image is the kernel of the unital algebra map $\pi : R \oplus A \to R$, $\pi(r, a) = r$. In particular $\iota(A)$ is a two-sided ideal and $(R \oplus A)/\iota(A) \cong R$.

*Proof.* The map $\iota$ is additive and $R$-linear by the definition of the module structure, and $\iota(a)\iota(b) = (0, 0 b + 0 a + ab) = \iota(ab)$. It is injective because $(0, a) = (0, b)$ gives $a = b$. The map $\pi$ is additive and $R$-linear, $\pi(1, 0) = 1$, and $\pi((r, a)(s, b)) = rs = \pi(r, a)\pi(s, b)$. Its kernel is $\{(0, a)\} = \iota(A)$. A kernel of a ring map is a two-sided ideal, and $\pi$ is onto, so the first isomorphism theorem gives $(R \oplus A)/\iota(A) \cong R$. $\square$

**Theorem (Universal property of the unitization).** Let $C$ be a unital $R$-algebra and let $f : A \to C$ be a non-unital algebra map. Then there is exactly one unital algebra map $\tilde f : R \oplus A \to C$ with $\tilde f \circ \iota = f$. It is
$$\tilde f(r, a) = r \cdot 1_C + f(a).$$
So $f \mapsto \tilde f$ is a bijection from the non-unital algebra maps $A \to C$ to the unital algebra maps $R \oplus A \to C$, and its inverse is $g \mapsto g \circ \iota$.

*Proof.* Uniqueness: let $g$ be a unital algebra map with $g \circ \iota = f$. Since $(r, a) = r(1, 0) + \iota(a)$, the map $g$ sends $(r, a)$ to $r g(1, 0) + g(\iota(a)) = r \cdot 1_C + f(a)$. So $g = \tilde f$. Existence: the formula defines an additive and $R$-linear map, and $\tilde f(1, 0) = 1_C$. For the product, write $\bar r = r \cdot 1_C$. The element $\bar r$ commutes with each element of $C$, and $\bar r x = r x$. Then
$$\tilde f((r, a)(s, b)) = \overline{rs} + r f(b) + s f(a) + f(a) f(b) = (\bar r + f(a))(\bar s + f(b)) = \tilde f(r, a)\,\tilde f(s, b),$$
where the second equality expands the product and uses $f(ab) = f(a) f(b)$ and $f(rb) = r f(b)$. Last, $\tilde f(\iota(a)) = 0 \cdot 1_C + f(a) = f(a)$. The two maps $f \mapsto \tilde f$ and $g \mapsto g \circ \iota$ are inverse: $\tilde f \circ \iota = f$ by the last computation, and $\widetilde{g \circ \iota} = g$ by the uniqueness. $\square$

::: mathlib
`NonUnitalAlgHom.toAlgHom` · `Mathlib.Algebra.Algebra.Unitization`

`NonUnitalAlgHom.toAlgHom f` is the map $\tilde f$, and `NonUnitalAlgHom.toAlgHom_apply` gives the formula. Section 11 describes the full equivalence `Unitization.lift`, whose inverse direction uses `AlgHom.toNonUnitalAlgHom`. The uniqueness is the extensionality lemma `Unitization.algHom_ext`.

<?decl NonUnitalAlgHom.toAlgHom?>
:::

The universal property says that $R \oplus A$ is the unital algebra that is "freely generated" by $A$. For example, a non-unital algebra map $h : A \to B$ gives a unital map $R \oplus A \to R \oplus B$, the extension of $\iota_B \circ h$. It sends $(r, a)$ to $(r, h(a))$.

**Corollary (The unitization of a subalgebra).** Let $A$ be a unital $R$-algebra and let $s$ be a non-unital subalgebra of $A$. The extension $\tilde j : R \oplus s \to A$ of the inclusion $j : s \to A$ has the range $\operatorname{Algebra.adjoin}(s)$, the subalgebra generated by $s$. If $R$ is a field and $1 \notin s$, then $\tilde j$ is injective, so $R \oplus s \cong \operatorname{Algebra.adjoin}(s)$.

*Proof.* The range of an algebra map is a subalgebra. It contains $\tilde j(0, x) = x$ for each $x \in s$, so it contains $\operatorname{Algebra.adjoin}(s)$. Each value $\tilde j(r, x) = r \cdot 1 + x$ is in this subalgebra, since a subalgebra contains the scalars. So the two sets are equal. Now let $R$ be a field and let $\tilde j(r, x) = r \cdot 1 + x = 0$. If $r \neq 0$, then $1 = -r^{-1}x \in s$, which is false. So $r = 0$, and then $x = 0$. $\square$

::: mathlib
`NonUnitalSubalgebra.unitization` · `Mathlib.Algebra.Algebra.Subalgebra.Unitization`

The map $\tilde j$ is `NonUnitalSubalgebra.unitization s`. Its range is given by `NonUnitalSubalgebra.unitization_range`, and Section 11 describes the isomorphism `NonUnitalSubalgebra.unitizationAlgEquiv` of the field case.

<?decl NonUnitalSubalgebra.unitization?>
:::

The hypotheses of the second part are needed. The counterexample below shows a kernel over $\mathbb{Z}$, and for $1 \in s$ the element $(1, -1)$ is in the kernel.

### Examples

**Example (The zero product).** Let $A = R$ as a module, with the zero product $ab = 0$. This is a non-unital $R$-algebra, and both compatibility laws hold since both sides are $0$. The product of the unitization is
$$(r, a)(s, b) = (rs, \ rb + sa).$$
With $\varepsilon = (0, 1)$, each element is $r + a\varepsilon$, and $\varepsilon^2 = (0, 0)$. So $R \oplus A$ is the ring $R[\varepsilon]$ with $\varepsilon^2 = 0$, the ring of dual numbers over $R$. An element $(r, a)$ is a unit exactly when $r$ is a unit of $R$. Indeed, if $(r, a)(s, b) = (1, 0)$, then $rs = 1$. Conversely, if $r$ is a unit, then
$$(r, a)(r^{-1}, -r^{-2}a) = (1, \ -r^{-1}a + r^{-1}a) = (1, 0).$$
This agrees with the ideal property: the map $\pi$ to $R$ sends units to units, and $\iota(A)$ consists of nilpotent elements.

**Example (Sequences that tend to $0$).** Let $A = \mathbb{R}^{\mathbb{N}}$ be the algebra of real sequences with the pointwise operations, and let $s = c_0$ be the set of sequences with limit $0$. The sum and the product of two sequences with limit $0$ have limit $0$, and so does a scalar multiple. So $c_0$ is a non-unital subalgebra. The constant sequence $1$ is not in $c_0$. By the corollary, $\mathbb{R} \oplus c_0$ is isomorphic to $\operatorname{Algebra.adjoin}(c_0)$ by $(r, x) \mapsto r + x$. The range is the set $c$ of convergent sequences. Indeed, $r + x$ converges to $r$. Conversely, if $y$ converges to $L$, then $y = L + (y - L)$ with $y - L \in c_0$. So the unitization of $c_0$ is the algebra $c$ of convergent sequences, and the first component of $(r, x)$ is the limit of $r + x$. The map $\pi$ becomes the map that sends a convergent sequence to its limit.

**Counterexample (A kernel over $\mathbb{Z}$).** Let $R = \mathbb{Z}$, $A = \mathbb{Z}$ and $s = 2\mathbb{Z}$. Then $s$ is a non-unital subalgebra and $1 \notin s$, but $\mathbb{Z}$ is not a field. The extension of the inclusion is $\tilde j(n, 2m) = n + 2m$. It is onto $\mathbb{Z}$, which is $\operatorname{Algebra.adjoin}(2\mathbb{Z})$. Its kernel is $\{(-2m, 2m) : m \in \mathbb{Z}\}$, which is not zero. The step that fails in the proof is the division by $r$: from $2 + (-2) = 0$ the proof cannot conclude $1 \in s$, because $2$ has no inverse in $\mathbb{Z}$.

### The library around it

The module `Mathlib.Algebra.Algebra.Unitization` contains the definition and the universal property. Section 11 gives a table of the product rules.

- `Unitization.inl`: the scalar part $r \mapsto (r, 0)$. `Unitization.algebraMap_eq_inl` says that it is the structure map.
- `Unitization.ind`: each element is `inl r + ↑a`, as an induction principle.
- `Unitization.inr_injective`: the map $\iota$ is injective.
- `Unitization.fstHom`: the unital algebra map $\pi$ to $R$.
- `Unitization.instCommRing`: the unitization of a commutative non-unital ring is commutative.
- `Unitization.lift`: the bijection of the universal property, as an equivalence of types.
- `Unitization.lift_range`: the range of $\tilde f$ is the subalgebra generated by the range of $f$.
- `AlgHomClass.unitization_injective`: over a field and with $1 \notin s$, each algebra map on $R \oplus s$ that fixes $s$ is injective.
- `NonUnitalAlgHomClass`: the class for bundled types of non-unital algebra maps, with `NonUnitalAlgHom.comp` for composition.

### Exercises

1. (A) In the ring of the zero product example, compute $(2, 3)(5, -1)$ and the inverse of $(2, 3)$ over $\mathbb{Q}$.
2. (A) Show that $\iota(A)$ is closed under the product with each element of $R \oplus A$, directly from the formula for the product.
3. (A) Show that the unitization of a commutative non-unital algebra is commutative.
4. (B) Let $h : A \to B$ be a non-unital algebra map. Use the universal property to show that $(r, a) \mapsto (r, h(a))$ is a unital algebra map $R \oplus A \to R \oplus B$.
5. (B) Prove that two unital algebra maps $R \oplus A \to C$ that agree on $\iota(A)$ are equal.
6. (B) Find the kernel of the extension of the inclusion $3\mathbb{Z} \to \mathbb{Z}$, and show that it is isomorphic to $3\mathbb{Z}$ as an additive group.
7. (C) Let $A$ be a unital $R$-algebra with unit $e$. Prove that $(r, a) \mapsto (r, re + a)$ is an isomorphism of $R$-algebras from $R \oplus A$ to $R \times A$.
8. (B) Let $R$ be a field, let $A$ be a unital $R$-algebra and let $s$ be a non-unital subalgebra with $1 \in s$. Show that the kernel of $\tilde j$ is the set of the multiples of $(1, -1)$.

### Notes and history

The unitization is also called the Dorroh extension, after J. L. Dorroh, or the algebra with a unit adjoined. The same construction over $\mathbb{Z}$ embeds each ring without a unit into a ring with a unit. In functional analysis the unitization of a Banach algebra or of a C*-algebra also carries a norm, and the choice of the norm depends on the class of algebras. Volume 16 treats these cases.

### Reference

<?reference?>
