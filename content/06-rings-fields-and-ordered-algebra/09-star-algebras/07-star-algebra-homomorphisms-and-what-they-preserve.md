---
title: Star algebra homomorphisms and what they preserve
kind: theory
modules:
  - Mathlib.Algebra.Star.MonoidHom
  - Mathlib.Algebra.Star.StarRingHom
  - Mathlib.Algebra.Star.StarAlgHom
explains:
  E3: [StarAlgHom]
  E2: [StarMonoidHom, StarMulEquiv, NonUnitalStarRingHom, NonUnitalStarAlgHom, StarAlgEquiv]
  E1: auto
lower:
  StarMonoidHom: "the form of StarAlgHom for monoids, with only the product and the star; StarMonoidHom.toMonoidHom forgets the star"
  StarMulEquiv: "the equivalence form of StarMonoidHom; StarMulEquiv.toMulEquiv forgets the star, and the inverse respects the star by the proof given for StarAlgEquiv"
  NonUnitalStarRingHom: "the form of StarAlgHom without scalars and without the unit; NonUnitalStarRingHom.toNonUnitalRingHom forgets the star"
  NonUnitalStarAlgHom: "the form of StarAlgHom without the unit; StarAlgHom.toNonUnitalStarAlgHom forgets the unit"
  StarAlgEquiv: "the equivalence form of StarAlgHom; StarAlgEquiv.toAlgEquiv forgets the star"
families: []
requires: [V06.C01, V06.C02, V06.C07, V06.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Star algebra homomorphisms and what they preserve

### Overview

Section 1 lists the bundled maps between star structures and their API. This section gives the mathematics behind them. A star homomorphism is a homomorphism $f$ with $f(x^*) = f(x)^*$. The condition is one equation, but it has many consequences. A star homomorphism maps self-adjoint elements to self-adjoint elements, normal elements to normal elements, unitary elements to unitary elements and projections to projections. Between star-ordered rings it is monotone. Its kernel is an ideal that is closed under the star.

The section first defines the six structures, from the monoid level to the algebra level. The star algebra homomorphism is the main one, and it gets the most attention. Then it proves that the inverse of a bijective star homomorphism respects the star, that the special elements are preserved, that star ring homomorphisms are monotone, and that conjugation by a unitary element is a star algebra automorphism. The examples are complex conjugation, the matrix model of $\mathbb{C}$, the inclusion of $\mathbb{C}$ in the quaternions, and an inner automorphism that does not respect the star.

### Definitions

Let $A$ and $B$ be types with a star operation $x \mapsto x^*$. In the examples the star is an involution that reverses products, $(x y)^* = y^* x^*$, but the definitions do not need these axioms.

**Definition (Star monoid homomorphism).** Let $A$ and $B$ be monoids with a star. A star monoid homomorphism $f : A \to B$ is a monoid homomorphism with $f(x^*) = f(x)^*$ for each $x \in A$.

::: mathlib
`StarMonoidHom` · `Mathlib.Algebra.Star.MonoidHom`

The notation is `A →⋆* B`. The structure extends `MonoidHom` with the one field for the star, and `StarMonoidHom.toMonoidHom` forgets the star. The unitary elements of Section 6 use this level: `Unitary.map` turns a star monoid homomorphism into one between the unitary groups.

<?decl StarMonoidHom?>
:::

**Definition (Non-unital star ring homomorphism).** Let $A$ and $B$ be non-unital semirings with a star. A non-unital star ring homomorphism $f : A \to B$ is a map that respects addition, multiplication and the star.

::: mathlib
`NonUnitalStarRingHom` · `Mathlib.Algebra.Star.StarRingHom`

The notation is `A →⋆ₙ+* B`. The structure extends the non-unital ring homomorphisms of Chapter 1, and `NonUnitalStarRingHom.toNonUnitalRingHom` forgets the star. The equivalence form is `StarRingEquiv`, with the notation `A ≃⋆+* B`.

<?decl NonUnitalStarRingHom?>
:::

**Definition (Non-unital star algebra homomorphism).** Let $R$ be a monoid that acts on non-unital semirings $A$ and $B$ with a star. A non-unital star algebra homomorphism is a non-unital star ring homomorphism $f$ with $f(r \cdot x) = r \cdot f(x)$ for $r \in R$ and $x \in A$.

::: mathlib
`NonUnitalStarAlgHom` · `Mathlib.Algebra.Star.StarAlgHom`

The notation is `A →⋆ₙₐ[R] B`. The structure extends `NonUnitalAlgHom`, and `NonUnitalStarAlgHom.toNonUnitalAlgHom` forgets the star. The inclusion $a \mapsto (a, 0)$ of $A$ into a product $A \times B$ lives at this level, since it does not keep the unit.

<?decl NonUnitalStarAlgHom?>
:::

**Definition (Star algebra homomorphism).** Let $R$ be a commutative semiring, and let $A$ and $B$ be $R$-algebras with a star. A star algebra homomorphism $f : A \to B$ is an algebra homomorphism with $f(x^*) = f(x)^*$ for each $x \in A$. So $f$ respects $+$, $\cdot$, $1$, the scalars and the star.

::: mathlib
`StarAlgHom` · `Mathlib.Algebra.Star.StarAlgHom`

The notation is `A →⋆ₐ[R] B`. The structure extends `AlgHom R A B` with the field `StarAlgHom.map_star'`, and `StarAlgHom.toAlgHom` forgets the star. The star condition is also available as `StarHomClass.map_star` for each type of maps with the class `StarHomClass`. The structure needs no axioms on the star, so it applies to a plain algebra with a star operation.

<?decl StarAlgHom?>
:::

The motivation comes from the examples. The objects of functional analysis are algebras with a star: matrices with the conjugate transpose, bounded operators with the adjoint, and continuous functions with the pointwise conjugate. The maps between them that a mathematician uses keep the star: the evaluation of a function at a point, the restriction to a subset, and a representation of an algebra by operators. A plain algebra homomorphism forgets the adjoint, and the adjoint carries the information about positivity, norms and orthogonality. So the right maps are the star algebra homomorphisms.

The first properties are the closure properties of a category. The identity `StarAlgHom.id` is a star algebra homomorphism. The composite $g \circ f$ of two star algebra homomorphisms is one, `StarAlgHom.comp`, since $g(f(x^*)) = g(f(x)^*) = g(f(x))^*$. Two star algebra homomorphisms are equal when they agree at each point (`StarAlgHom.ext`), since the star condition is a proposition. Each star algebra homomorphism forgets to a non-unital one, `StarAlgHom.toNonUnitalStarAlgHom`.

**Example.** Complex conjugation $c(z) = \bar z$ is a star algebra homomorphism $\mathbb{C} \to \mathbb{C}$ over $\mathbb{R}$. It respects sums, products and real scalars, and $c(z^*) = \bar{\bar z} = c(z)^*$, since the star of $\mathbb{C}$ is the conjugation. The map is `starRingEnd ℂ` as a ring homomorphism, and `Complex.conjAe` as an algebra equivalence over $\mathbb{R}$. It is not an algebra homomorphism over $\mathbb{C}$, since $c(i \cdot 1) = -i \neq i \cdot c(1)$.

**Example.** Let $M_2(\mathbb{R})$ have the transpose as its star. The map
$$\varphi(a + b i) = \begin{pmatrix} a & -b \\ b & a \end{pmatrix}$$
is a star algebra homomorphism $\mathbb{C} \to M_2(\mathbb{R})$ over $\mathbb{R}$. It is $\mathbb{R}$-linear and $\varphi(1)$ is the identity matrix. For products, $\varphi(i)^2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}^2 = -I = \varphi(i^2)$, and this with linearity gives $\varphi(z w) = \varphi(z) \varphi(w)$. For the star, $\varphi(\overline{a + b i}) = \varphi(a - b i) = \begin{pmatrix} a & b \\ -b & a \end{pmatrix}$, which is the transpose of $\varphi(a + b i)$. The map is injective, so $\mathbb{C}$ is a star subalgebra of $M_2(\mathbb{R})$.

**Definition (Star equivalences).** A star multiplicative equivalence is a multiplicative equivalence $f : A \simeq B$ with $f(x^*) = f(x)^*$. A star algebra equivalence is an algebra equivalence with the same condition.

::: mathlib
`StarMulEquiv` · `Mathlib.Algebra.Star.MonoidHom`

The notation is `A ≃⋆* B`. The structure extends `MulEquiv`, and `StarMulEquiv.toMulEquiv` forgets the star.

<?decl StarMulEquiv?>
:::

::: mathlib
`StarAlgEquiv` · `Mathlib.Algebra.Star.StarAlgHom`

The notation is `A ≃⋆ₐ[R] B`. The structure extends both `StarRingEquiv` and `AlgEquiv`, with the forgetful maps `StarAlgEquiv.toStarRingEquiv` and `StarAlgEquiv.toAlgEquiv`. It needs only an addition, a multiplication, a scalar action and a star on each side. `StarAlgEquiv.refl`, `StarAlgEquiv.symm` and `StarAlgEquiv.trans` are the identity, the inverse and the composite.

<?decl StarAlgEquiv?>
:::

### Theorems and proofs

**Proposition (The inverse respects the star).** Let $f : A \to B$ be a bijective map with $f(x^*) = f(x)^*$ for each $x \in A$. Then $f^{-1}(y^*) = f^{-1}(y)^*$ for each $y \in B$. So a bijective star algebra homomorphism is a star algebra equivalence.

*Proof.* Let $y \in B$, and let $x = f^{-1}(y)$. Then $f(x^*) = f(x)^* = y^*$. Apply $f^{-1}$ to both sides: $x^* = f^{-1}(y^*)$, which is $f^{-1}(y)^* = f^{-1}(y^*)$. The inverse of a bijective algebra homomorphism is an algebra homomorphism, so $f^{-1}$ is a star algebra homomorphism. $\square$

This is why `StarAlgEquiv.ofBijective` needs no hypothesis on the inverse, and why the structure `StarAlgEquiv` has only one star field.

**Proposition (Special elements are preserved).** Let $f : A \to B$ be a map that respects products and the star.

1. If $x$ is self-adjoint, $x^* = x$, then $f(x)$ is self-adjoint.
2. If $x$ is normal, $x^* x = x x^*$, then $f(x)$ is normal.
3. If $p$ is a star projection, $p^2 = p = p^*$, then $f(p)$ is a star projection.
4. If $f$ also respects the unit and $u$ is unitary, $u^* u = 1 = u u^*$, then $f(u)$ is unitary.
5. If $f$ is injective, then $x$ is self-adjoint if and only if $f(x)$ is self-adjoint.

*Proof.* Each condition is an equation built from products, the star and the unit. Apply $f$ to the equation and move $f$ inside with $f(x y) = f(x) f(y)$, $f(x^*) = f(x)^*$ and $f(1) = 1$. For 1, $f(x)^* = f(x^*) = f(x)$. For 2, $f(x)^* f(x) = f(x^* x) = f(x x^*) = f(x) f(x)^*$. For 3, $f(p)^2 = f(p^2) = f(p)$, and $f(p)$ is self-adjoint by 1. For 4, $f(u)^* f(u) = f(u^* u) = f(1) = 1$, and in the same way $f(u) f(u)^* = 1$. For 5, if $f(x)$ is self-adjoint, then $f(x^*) = f(x)^* = f(x)$, and injectivity gives $x^* = x$. $\square$

::: mathlib
The four results are `IsSelfAdjoint.map`, the instance `IsStarNormal.map`, `IsStarProjection.map` and `Unitary.map_mem`. Each takes a map $f$ in a type with `StarHomClass` and the matching class for products, so each applies at once to all six structures of this section. Part 5 is `IsSelfAdjoint.of_map`. The induced map between the unitary groups is `Unitary.map`, and `Unitary.map_injective` says that it is injective when $f$ is.
:::

**Proposition (The kernel and the image).** Let $f : A \to B$ be a star ring homomorphism. Then the kernel $\ker f$ is an ideal that is closed under the star, and the image $f(A)$ is a subring of $B$ that is closed under the star.

*Proof.* The kernel is an ideal, and the image is a subring, by Chapter 2 and Chapter 1 of this volume. If $f(x) = 0$, then $f(x^*) = f(x)^* = 0^* = 0$, so $x^* \in \ker f$. If $y = f(x)$, then $y^* = f(x^*)$ is in the image. $\square$

The image of a star algebra homomorphism is a star subalgebra, `StarAlgHom.range`, with the star subalgebras of Section 2. The quotient by an ideal that is closed under the star has a star, and the quotient map is then a star homomorphism. This is the first isomorphism theorem in the star category.

**Theorem (Star ring homomorphisms are monotone).** Let $R$ and $S$ be star-ordered rings, and let $f : R \to S$ be a non-unital star ring homomorphism. Then $x \le y$ implies $f(x) \le f(y)$. If $f$ is a star ring equivalence, then $x \le y$ if and only if $f(x) \le f(y)$.

*Proof.* In a star-ordered ring, $x \le y$ holds if and only if $y = x + p$ for some $p$ in the additive submonoid $P$ that the elements $s^* s$ generate (`StarOrderedRing.le_iff`). Let $x \le y$ with $y = x + p$ and $p \in P$. The set of $q \in R$ with $f(q) \in P_S$, where $P_S$ is the submonoid of $S$, contains $0$, is closed under addition, and contains each $s^* s$, since $f(s^* s) = f(s)^* f(s)$. So it contains $P$, and $f(p) \in P_S$. Then $f(y) = f(x) + f(p)$ gives $f(x) \le f(y)$. For an equivalence, apply the first part to $f$ and to its inverse, which is a star ring homomorphism by the first proposition. $\square$

::: mathlib
The proof is `NonUnitalStarRingHom.map_le_map_of_map_star`, by induction on the additive closure. The instance `StarRingHomClass.instOrderHomClass` makes each map with `NonUnitalRingHomClass` and `StarHomClass` an `OrderHomClass` map, and `StarRingEquivClass.instOrderIsoClass` gives the `OrderIsoClass` form for equivalences. So a star algebra homomorphism between star-ordered algebras is monotone with no extra proof.
:::

The theorem is false for plain ring homomorphisms. On $\mathbb{C}$ with the star order of Chapter 8, the nonnegative elements are the nonnegative real numbers. A ring automorphism $\sigma$ of $\mathbb{C}$ that is not the identity or the conjugation does not respect the star, and such automorphisms exist by the axiom of choice. If $\sigma(\mathbb{R}) = \mathbb{R}$, then $\sigma$ restricts to a ring endomorphism of $\mathbb{R}$. That restriction is monotone by the next paragraph and fixes $\mathbb{Q}$, so it is the identity, and $\sigma$ is the identity or the conjugation. So $\sigma$ maps some positive real number to a number that is not real, and $\sigma$ is not monotone.

On $\mathbb{R}$ with the trivial star, each ring homomorphism is a star ring homomorphism, and the theorem gives the known fact that each ring endomorphism of $\mathbb{R}$ is monotone.

**Proposition (Conjugation by a unitary element).** Let $A$ be a star algebra over $R$, and let $u \in A$ be unitary. Then the map $c_u(x) = u x u^*$ is a star algebra automorphism of $A$, and $u \mapsto c_u$ is a group homomorphism from the unitary group to the group of star algebra automorphisms.

*Proof.* Since $u^* = u^{-1}$, the map $c_u$ is the inner automorphism $x \mapsto u x u^{-1}$, so it is an algebra automorphism with inverse $c_{u^*}$. For the star, $(u x u^*)^* = u^{**} x^* u^* = u x^* u^*$, since the star reverses products and $u^{**} = u$. So $c_u(x^*) = c_u(x)^*$. For the group law, $c_u(c_v(x)) = u v x v^* u^* = (u v) x (u v)^* = c_{u v}(x)$, and $c_1$ is the identity. $\square$

::: mathlib
`Unitary.conjStarAlgAut S R` is the homomorphism $u \mapsto c_u$, with `Unitary.conjStarAlgAut_apply` for the formula $u x u^*$. When $R$ is central over $S$, `Unitary.conjStarAlgAut_ext_iff` says that $c_u = c_v$ if and only if $u = \alpha v$ for a scalar $\alpha \in S$, and `Unitary.conjStarAlgAut_ext_iff'` takes $\alpha$ unitary.
:::

### Examples

**Example (The complex numbers in the quaternions).** The map $a + b i \mapsto a + b i$ from $\mathbb{C}$ to the real quaternions $\mathbb{H}$ is a star algebra homomorphism over $\mathbb{R}$. It is an algebra homomorphism, since $i^2 = -1$ in both rings. The quaternion conjugate of $a + b i + 0 j + 0 k$ is $a - b i$, which is the image of $\overline{a + b i}$. The coercion is `Quaternion.coeComplex`. So the quaternion $i$ is unitary, by the proposition on special elements, since $i$ is unitary in $\mathbb{C}$.

**Example (An inner automorphism that does not respect the star).** Let $M_2(\mathbb{C})$ have the conjugate transpose as its star (`Matrix.conjTranspose`), let $g = \operatorname{diag}(1, 2)$, and let $E_{12}$ be the matrix unit with a $1$ in row $1$ and column $2$. The map $x \mapsto g x g^{-1}$ is an algebra automorphism. It sends $E_{12}$ to $\tfrac12 E_{12}$, so it sends $E_{12}^* = E_{21}$ to $2 E_{21}$, but $(\tfrac12 E_{12})^* = \tfrac12 E_{21}$. So it is not a star automorphism. The element $g$ is not unitary, and the proposition on conjugation does not apply. The self-adjoint element $E_{12} + E_{21}$ goes to $\tfrac12 E_{12} + 2 E_{21}$, which is not self-adjoint. So the conclusion of the proposition on special elements fails for this map.

**Example (Evaluation).** Let $X$ be a set, and let $A^X$ be the algebra of functions $X \to A$ with the pointwise operations and the pointwise star. For each $j \in X$, the evaluation $f \mapsto f(j)$ is a star algebra homomorphism, `Pi.evalStarAlgHom`. So a function $f$ is self-adjoint if and only if each value $f(j)$ is self-adjoint: one direction is the proposition on special elements for each $j$, and the other is the definition of the pointwise star.

**Example (A star algebra homomorphism over $\mathbb{R}$ is monotone).** The map $\varphi : \mathbb{C} \to M_2(\mathbb{R})$ of the definitions respects the star. A complex number $z$ is nonnegative in the star order if and only if $z = \bar w w = |w|^2$ for some $w$. Then $\varphi(z) = \varphi(w)^T \varphi(w)$, which is a positive semidefinite matrix. So $\varphi$ maps the nonnegative elements to positive semidefinite matrices. This is the argument of the theorem on monotone maps, for the order on symmetric matrices in which the nonnegative elements are the matrices $B^T B$.

### The library around it

- `StarHomClass` and `StarHomClass.map_star`: the class of maps that respect the star, and its equation.
- `StarMonoidHom.toMonoidHom`, `NonUnitalStarRingHom.toNonUnitalRingHom`, `NonUnitalStarAlgHom.toNonUnitalAlgHom`, `StarAlgHom.toAlgHom` and `StarAlgHom.toNonUnitalStarAlgHom`: the forgetful maps.
- `StarAlgHom.id`, `StarAlgHom.comp` and `StarAlgHom.ext`: identity, composite and extensionality.
- `StarAlgEquiv.ofBijective` and `StarAlgEquiv.ofAlgEquiv`: two ways to make an equivalence.
- `StarAlgHom.ofId`: the algebra map $R \to A$ as a star algebra homomorphism.
- `IsSelfAdjoint.map`, `IsSelfAdjoint.of_map`, `IsStarNormal.map`, `IsStarProjection.map` and `Unitary.map_mem`: the special elements.
- `Unitary.map` and `Unitary.map_injective`: the map between unitary groups.
- `StarRingHomClass.instOrderHomClass` and `StarRingEquivClass.instOrderIsoClass`: monotonicity.
- `Unitary.conjStarAlgAut`: conjugation by a unitary element.
- `StarAlgHom.range`: the image as a star subalgebra.

### Exercises

1. (B) Let $f : A \to B$ be a star algebra homomorphism over $R$, and let $x \in A$ be skew-adjoint, $x^* = -x$. Show that $f(x)$ is skew-adjoint. Which field of `StarAlgHom` does the proof use?
2. (B) Show that the map $a + b i \mapsto \begin{pmatrix} a & b \\ -b & a \end{pmatrix}$ is also a star algebra homomorphism $\mathbb{C} \to M_2(\mathbb{R})$, and that it is the composite of the map $\varphi$ of this section with complex conjugation.
3. (B) Let $f : A \to B$ be a star ring homomorphism, and let $x \in A$. Show that $f(x^* x)$ is self-adjoint, without the proposition on special elements, by a direct computation.
4. (B) Let $u$ and $v$ be unitary in $M_2(\mathbb{C})$. Show that $c_u = c_v$ if $v = \lambda u$ with $|\lambda| = 1$. Show that the converse is true for $M_2(\mathbb{C})$, with the fact that the centre of $M_2(\mathbb{C})$ is the scalar matrices.
5. (B) Let $f : A \to B$ be an injective star ring homomorphism between star-ordered rings. Is $f(x) \le f(y)$ enough for $x \le y$? Look at the inclusion of the star subring $\mathbb{R}[X]$ of $C([0, 1], \mathbb{R})$ with the trivial star. Hint: the star order on $\mathbb{R}[X]$ with the trivial star has as its nonnegative elements the sums of squares.
6. (C) Let $A$ be a star algebra over $R$, and let $I$ be an ideal of $A$ that is closed under the star. Show that $A / I$ has a unique star such that the quotient map is a star algebra homomorphism, and state the first isomorphism theorem for star algebra homomorphisms.

### Notes and history

The star algebras of operators, and the maps that respect the adjoint, come from the work of Gelfand and Naimark on algebras of operators on a Hilbert space. Their theorem says that each C*-algebra has an injective star homomorphism into the bounded operators on a Hilbert space. In that theory a star homomorphism between C*-algebras is automatically continuous with norm at most $1$, and its image is closed. These results need the norm, and Volume 16 proves them. The algebraic part, in this section, needs only the equation $f(x^*) = f(x)^*$.

### Reference

<?reference?>
