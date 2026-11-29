---
title: Square-zero extensions and the quaternion norm
kind: theory
modules:
  - Mathlib.Algebra.TrivSqZeroExt.Basic
  - Mathlib.Algebra.Quaternion
  - Mathlib.Algebra.QuaternionBasis
explains:
  E3: [TrivSqZeroExt, Quaternion.normSq]
  E2: [TrivSqZeroExt.fst, TrivSqZeroExt.snd, TrivSqZeroExt.inl, TrivSqZeroExt.inr, TrivSqZeroExt.lift, QuaternionAlgebra.Basis]
  E1: auto
lower:
  TrivSqZeroExt.fst: "the first projection of TrivSqZeroExt; TrivSqZeroExt.fstHom is the same map as an algebra map"
  TrivSqZeroExt.snd: "the second projection of TrivSqZeroExt; the product rule TrivSqZeroExt.snd_mul gives its value on a product"
  TrivSqZeroExt.inl: "the inclusion of the base ring in TrivSqZeroExt; TrivSqZeroExt.inlHom is the same map as a ring homomorphism"
  TrivSqZeroExt.inr: "the inclusion of the module in TrivSqZeroExt; its values multiply to zero by TrivSqZeroExt.inr_mul_inr"
  TrivSqZeroExt.lift: "the universal property of TrivSqZeroExt for algebra maps; TrivSqZeroExt.liftEquiv states it as an equivalence"
  QuaternionAlgebra.Basis: "the data of an algebra map out of a quaternion algebra; QuaternionAlgebra.lift turns a basis into the map"
families: []
requires: [V06.C01, V06.C03, V06.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Square-zero extensions and the quaternion norm

### Overview

This section proves the basic facts about two constructions of rings from Sections 5 and 6 of this chapter. The first is the trivial square-zero extension $R \oplus M$ of a ring $R$ by a bimodule $M$. The second is the ring $\mathbb{H}[R]$ of the Hamilton quaternions over a commutative ring $R$, with its norm $N$. Sections 5 and 6 describe the library of the two constructions. Here the definitions and the first theorems get full proofs.

The two constructions have one feature in common. Each has a multiplicative map back to the base ring that detects the units. For $R \oplus M$ it is the projection $(r, m) \mapsto r$, a ring homomorphism. An element is a unit if and only if its first part is a unit. For $\mathbb{H}[R]$ it is the norm $N(a) = a_1^2 + a_2^2 + a_3^2 + a_4^2$, which is multiplicative but not additive. A quaternion is a unit if and only if its norm is a unit of $R$. The multiplicativity of the norm also gives the identity of Euler for the product of two sums of four squares.

The section also states two universal properties: the algebra maps out of $R \oplus M$, and the algebra maps out of a quaternion algebra.

### Definitions

**Definition (Trivial square-zero extension).** Let $R$ be a ring and let $M$ be an $R$-bimodule: an abelian group with a left action $(r, m) \mapsto r m$ and a right action $(m, r) \mapsto m r$ of $R$, each of them additive in both arguments, with $1 m = m = m 1$ and $(r m) s = r (m s)$. The trivial square-zero extension $R \oplus M$ is the set $R \times M$ with the addition by components and the multiplication

$$(r, m)(s, n) = (r s, \; r n + m s).$$

::: mathlib
`TrivSqZeroExt` · `Mathlib.Algebra.TrivSqZeroExt.Basic`

Mathlib defines `TrivSqZeroExt R M` as the product type `R × M`, with the local notation `tsze R M`. The right action is a left action of the opposite ring, so $m s$ is `MulOpposite.op s • m`, and the condition $(r m) s = r (m s)$ is the class `SMulCommClass R Rᵐᵒᵖ M`. The ring instance needs `[Module R M] [Module Rᵐᵒᵖ M]` and this class.

<?decl TrivSqZeroExt?>
:::

The construction makes a ring in which $M$ is an ideal with $M^2 = 0$, and in which $R$ is a subring. With $(r, m)$ written $r + m$, the rule is the expansion of the product in which the term $m n$ is dropped. This is why the construction is the right home for first-order computations: derivatives, tangent vectors and infinitesimal deformations. For $M = R$ the extension is the ring of dual numbers $R[\varepsilon]$, with $\varepsilon = (0, 1)$ and $\varepsilon^2 = 0$. The library calls it `DualNumber R`, and `DualNumber.eps` is the element $\varepsilon$.

**Definition (The projections and the inclusions).** The maps $\mathrm{fst}(r, m) = r$ and $\mathrm{snd}(r, m) = m$ are the two projections of $R \oplus M$. The maps $\mathrm{inl}(r) = (r, 0)$ and $\mathrm{inr}(m) = (0, m)$ are the two inclusions. Each element is $(r, m) = \mathrm{inl}(r) + \mathrm{inr}(m)$.

::: mathlib
`TrivSqZeroExt.fst` · `Mathlib.Algebra.TrivSqZeroExt.Basic`

The four maps are `TrivSqZeroExt.fst`, `TrivSqZeroExt.snd`, `TrivSqZeroExt.inl` and `TrivSqZeroExt.inr`. They are plain functions. The bundled forms are `TrivSqZeroExt.fstHom` (an algebra map), `TrivSqZeroExt.inlHom` (a ring homomorphism) and `TrivSqZeroExt.inrHom` (a linear map). The rules `TrivSqZeroExt.fst_mul` and `TrivSqZeroExt.snd_mul` compute the two parts of a product.

<?decl TrivSqZeroExt.fst?>
:::

**Definition (Norm of a quaternion).** Let $R$ be a commutative ring and let $\mathbb{H}[R]$ be the Hamilton quaternions over $R$: the elements $a = a_1 + a_2 i + a_3 j + a_4 k$ with $a_1, \dots, a_4 \in R$ and the rules $i^2 = j^2 = k^2 = -1$, $i j = k = -j i$, $j k = i = -k j$ and $k i = j = -i k$. The conjugate of $a$ is $\bar a = a_1 - a_2 i - a_3 j - a_4 k$. The norm of $a$ is

$$N(a) = a_1^2 + a_2^2 + a_3^2 + a_4^2 \in R.$$

::: mathlib
`Quaternion.normSq` · `Mathlib.Algebra.Quaternion`

Mathlib defines the norm as the real part of $a \bar a$ (`Quaternion.normSq_def`) and bundles it as a monoid homomorphism with zero, `Quaternion R →*₀ R`. So $N(a b) = N(a) N(b)$ is the generic lemma `map_mul`. The formula with four squares is `Quaternion.normSq_def'`, and the conjugate is `star a`.

<?decl Quaternion.normSq?>
:::

The norm is the quaternion form of $|z|^2 = z \bar z$ for a complex number. Its first properties are $N(\bar a) = N(a)$ (`Quaternion.normSq_star`), $N(r) = r^2$ for $r \in R$ (`Quaternion.normSq_coe`), and the two identities $a \bar a = N(a) = \bar a a$ below.

**Definition (Quaternion basis).** Let $R$ be a commutative ring, let $A$ be an $R$-algebra and let $c_1, c_2, c_3 \in R$. A quaternion basis of $A$ for the constants $c_1, c_2, c_3$ is a triple $(i, j, k)$ of elements of $A$ with

$$i^2 = c_1 + c_2 i, \qquad j^2 = c_3, \qquad i j = k, \qquad j i = c_2 j - k.$$

The basis is the data that defines an algebra map from the quaternion algebra $\mathbb{H}[R, c_1, c_2, c_3]$ of Section 5 to $A$.

::: mathlib
`QuaternionAlgebra.Basis` · `Mathlib.Algebra.QuaternionBasis`

The structure `QuaternionAlgebra.Basis A c₁ c₂ c₃` has the fields `QuaternionAlgebra.Basis.i`, `QuaternionAlgebra.Basis.j` and `QuaternionAlgebra.Basis.k`, and the four relations, for example `QuaternionAlgebra.Basis.i_mul_j`. The other products follow, for example $k^2 = -c_1 c_3$ (`QuaternionAlgebra.Basis.k_mul_k`). The map `QuaternionAlgebra.Basis.liftHom` is the algebra map that the basis defines.

<?decl QuaternionAlgebra.Basis?>
:::

### Theorems and proofs

**Theorem (The ring $R \oplus M$).** Let $R$ be a ring and $M$ an $R$-bimodule. Then $R \oplus M$ is a ring with the unit $(1, 0)$. The map $\mathrm{fst} : R \oplus M \to R$ and the map $\mathrm{inl} : R \to R \oplus M$ are ring homomorphisms with $\mathrm{fst} \circ \mathrm{inl} = \mathrm{id}_R$. The set $0 \oplus M$ is a two-sided ideal, it is the kernel of $\mathrm{fst}$, and the product of any two of its elements is $0$.

*Proof.* The addition is the addition of the product group $R \times M$, so it makes an abelian group. The unit: $(1, 0)(s, n) = (s, 1 n + 0 s) = (s, n)$ and $(r, m)(1, 0) = (r, r 0 + m 1) = (r, m)$. Associativity: for $x = (r, m)$, $y = (s, n)$ and $z = (t, p)$,

$$(x y) z = (r s, r n + m s)(t, p) = \big(r s t, \; (r s) p + (r n) t + (m s) t\big),$$

$$x (y z) = (r, m)(s t, s p + n t) = \big(r s t, \; r (s p) + r (n t) + m (s t)\big).$$

The three terms of the second parts agree by the bimodule axioms $(r s) p = r (s p)$, $(r n) t = r (n t)$ and $(m s) t = m (s t)$. The left distributive law: $(r, m)\big((s, n) + (t, p)\big) = \big(r (s + t), r (n + p) + m (s + t)\big)$, and this is $(r s, r n + m s) + (r t, r p + m t)$ because the actions are additive in each argument. The right distributive law has the same proof. So $R \oplus M$ is a ring.

The map $\mathrm{fst}$ keeps the sum, the unit and the product, since the first part of $(r, m)(s, n)$ is $r s$. The map $\mathrm{inl}$ keeps the sum and the unit, and $(r, 0)(s, 0) = (r s, r 0 + 0 s) = (r s, 0)$. The composite $\mathrm{fst} \circ \mathrm{inl}$ is the identity. The kernel of the ring homomorphism $\mathrm{fst}$ is $0 \oplus M$, so it is a two-sided ideal by Chapter 2. Last, $(0, m)(0, n) = (0, 0 n + m 0) = (0, 0)$. $\square$

The library has the product rule as `TrivSqZeroExt.snd_mul` and the last claim as `TrivSqZeroExt.inr_mul_inr`. When $R$ is commutative and the left and the right actions agree, the ring $R \oplus M$ is commutative (`TrivSqZeroExt.commRing`), since then $r n + m s = n r + s m$.

**Theorem (Units of $R \oplus M$).** An element $(r, m)$ of $R \oplus M$ is a unit if and only if $r$ is a unit of $R$. Then

$$(r, m)^{-1} = (r^{-1}, \; -r^{-1} m r^{-1}).$$

*Proof.* If $(r, m)$ is a unit, then $r = \mathrm{fst}(r, m)$ is a unit, because a ring homomorphism takes units to units. Conversely, let $r$ be a unit and put $y = (r^{-1}, -r^{-1} m r^{-1})$. Then

$$(r, m)\, y = \big(1, \; r(-r^{-1} m r^{-1}) + m r^{-1}\big) = (1, \; -m r^{-1} + m r^{-1}) = (1, 0),$$

$$y\, (r, m) = \big(1, \; r^{-1} m + (-r^{-1} m r^{-1}) r\big) = (1, \; r^{-1} m - r^{-1} m) = (1, 0).$$

So $y$ is a two-sided inverse of $(r, m)$. $\square$

This is `TrivSqZeroExt.isUnit_iff_isUnit_fst`, which Section 6 lists.

**Proposition (Universal property).** Let $S$ be a commutative ring, let $R$ and $A$ be $S$-algebras, and let $M$ be an $R$-bimodule with a compatible $S$-module structure. Let $f : R \to A$ be an algebra map and let $g : M \to A$ be an $S$-linear map with $g(m) g(n) = 0$, $g(r m) = f(r) g(m)$ and $g(m r) = g(m) f(r)$ for all $r$, $m$ and $n$. Then $F(r, m) = f(r) + g(m)$ is an algebra map $R \oplus M \to A$. It is the only algebra map with $F \circ \mathrm{inl} = f$ and $F \circ \mathrm{inr} = g$.

*Proof.* The map $F$ is $S$-linear and $F(1, 0) = f(1) = 1$. For the product, $F(r, m) F(s, n) = f(r) f(s) + f(r) g(n) + g(m) f(s) + g(m) g(n)$. By the three conditions this is $f(r s) + g(r n) + g(m s) + 0 = F\big((r, m)(s, n)\big)$. Uniqueness: an algebra map $F'$ with these two composites has $F'(r, m) = F'(\mathrm{inl}(r)) + F'(\mathrm{inr}(m)) = f(r) + g(m)$. $\square$

This is `TrivSqZeroExt.lift`, with the value $f(x_1) + g(x_2)$ by `TrivSqZeroExt.lift_def`. The bijection between the pairs $(f, g)$ and the algebra maps is `TrivSqZeroExt.liftEquiv`. For a commutative $R$ with $S = R$, the map $f$ is forced, and `TrivSqZeroExt.liftEquivOfComm` of Section 6 needs only $g$.

**Lemma (Conjugation and the norm).** Let $R$ be a commutative ring and $a \in \mathbb{H}[R]$. Then $a \bar a = N(a) = \bar a a$, where $N(a)$ is seen in $\mathbb{H}[R]$ as $N(a) + 0 i + 0 j + 0 k$.

*Proof.* Write $a = x + v$ with $x = a_1$ and the pure part $v = y i + z j + w k$. Then $\bar a = x - v$. The element $x$ commutes with $v$, so $a \bar a = (x + v)(x - v) = x^2 - v^2$, and $\bar a a = (x - v)(x + v) = x^2 - v^2$ too. Expand the square of $v$:

$$v^2 = y^2 i^2 + z^2 j^2 + w^2 k^2 + y z (i j + j i) + y w (i k + k i) + z w (j k + k j).$$

Each sum in parentheses is $0$ by the rules of $\mathbb{H}$, and $i^2 = j^2 = k^2 = -1$. So $v^2 = -(y^2 + z^2 + w^2)$, and $x^2 - v^2 = x^2 + y^2 + z^2 + w^2 = N(a)$. $\square$

The two identities are `Quaternion.self_mul_star` and `Quaternion.star_mul_self`.

**Lemma (Conjugation reverses products).** For $a, b \in \mathbb{H}[R]$, $\overline{a b} = \bar b \, \bar a$.

*Proof.* Section 2 of this chapter gives this proof over $\mathbb{R}$, and it works over each commutative ring. Both sides are $R$-bilinear in $(a, b)$, so it suffices to check the identity for $a, b \in \{1, i, j, k\}$. If $a = 1$ or $b = 1$, it is clear. If $a = b = e$ with $e \in \{i, j, k\}$, then $\overline{e e} = \overline{-1} = -1$ and $\bar e \, \bar e = (-e)(-e) = e^2 = -1$. If $a = e$ and $b = e'$ are two different elements of $\{i, j, k\}$, then $e e' = \pm e''$ for the third element $e''$, and $e' e = -e e'$. So $\overline{e e'} = \mp e'' = -e e' = e' e = (-e')(-e) = \bar e' \, \bar e$. $\square$

**Theorem (The norm is multiplicative).** Let $R$ be a commutative ring. For $a, b \in \mathbb{H}[R]$,

$$N(a b) = N(a) N(b).$$

*Proof.* The elements of $R$ are central in $\mathbb{H}[R]$. By the two lemmas,

$$N(a b) = (a b)\overline{(a b)} = a b \bar b \bar a = a \, N(b) \, \bar a = N(b) \, a \bar a = N(b) N(a).$$

The map $r \mapsto r + 0 i + 0 j + 0 k$ from $R$ to $\mathbb{H}[R]$ is injective, so the equation holds in $R$. $\square$

**Corollary (The four-square identity of Euler).** In a commutative ring, a product of two sums of four squares is a sum of four squares:

$$(x_1^2 + x_2^2 + x_3^2 + x_4^2)(y_1^2 + y_2^2 + y_3^2 + y_4^2) = z_1^2 + z_2^2 + z_3^2 + z_4^2,$$

where $z_1 + z_2 i + z_3 j + z_4 k$ is the product of $x_1 + x_2 i + x_3 j + x_4 k$ and $y_1 + y_2 i + y_3 j + y_4 k$.

*Proof.* Apply the theorem to the two quaternions, and use the formula for $N$ with four squares. $\square$

Chapter 1, Section 4 lists the identity with the explicit $z_1, \dots, z_4$ as `sum_four_sq_mul_sum_four_sq`.

**Theorem (Units of the quaternions).** Let $R$ be a commutative ring. A quaternion $a \in \mathbb{H}[R]$ is a unit if and only if $N(a)$ is a unit of $R$. Then $a^{-1} = N(a)^{-1} \bar a$.

*Proof.* If $a b = 1$, then $N(a) N(b) = N(1) = 1$ by the theorem, so $N(a)$ is a unit. Conversely, let $N(a)$ be a unit and put $b = N(a)^{-1} \bar a$. The scalar $N(a)^{-1}$ is central, so $a b = N(a)^{-1} a \bar a = N(a)^{-1} N(a) = 1$, and $b a = N(a)^{-1} \bar a a = 1$ by the first lemma. $\square$

Over a field $K$ with a linear order that makes it an ordered field, $N(a)$ is a sum of four squares, so $N(a) = 0$ only for $a = 0$ (`Quaternion.normSq_eq_zero`). Then each nonzero quaternion is a unit, and $\mathbb{H}[K]$ is a division ring (`Quaternion.instDivisionRing`). The order is needed. Over $\mathbb{C}$, with $\iota$ the complex unit, the quaternion $a = 1 + \iota i$ has $N(a) = 1 + \iota^2 = 0$, so $a \bar a = 0$ with $a \neq 0$, and $\mathbb{H}[\mathbb{C}]$ has zero divisors.

### Examples

**Example (Dual numbers and derivatives).** Let $R$ be a commutative ring and $R[\varepsilon] = R \oplus R$. For a polynomial $p \in R[X]$ and $a, b \in R$,

$$p(a + b \varepsilon) = p(a) + p'(a) \, b \, \varepsilon.$$

It suffices to check it for $p = X^n$, since both sides are additive in $p$. By the binomial theorem, $(a + b\varepsilon)^n = a^n + n a^{n-1} b \varepsilon + (\text{terms with } \varepsilon^2)$, and $\varepsilon^2 = 0$. For example, $(2 + \varepsilon)^3 = 8 + 3 \cdot 4 \cdot \varepsilon = 8 + 12 \varepsilon$ in $\mathbb{Z}[\varepsilon]$, and $12$ is the derivative of $X^3$ at $2$. The units of $\mathbb{Z}[\varepsilon]$ are the elements $\pm 1 + b \varepsilon$, by the theorem on units, and $(1 + b\varepsilon)^{-1} = 1 - b \varepsilon$.

**Example (A ring with four units).** Let $R = \mathbb{Z}$ and $M = \mathbb{Z}/2\mathbb{Z}$, with the two actions by multiplication. The ring $\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$ has the units $(r, m)$ with $r = \pm 1$, so it has the four units $(1, 0)$, $(-1, 0)$, $(1, 1)$ and $(-1, 1)$. The formula of the theorem gives $(1, 1)^{-1} = (1, -1) = (1, 1)$, and indeed $(1, 1)^2 = (1, 1 + 1) = (1, 0)$.

**Example (Euler's identity in numbers).** Take $a = 1 + i$ and $b = 1 + i + j$ in $\mathbb{H}[\mathbb{Z}]$, so $N(a) = 2$ and $N(b) = 3$. The product is

$$a b = 1 + i + j + i + i^2 + i j = 2 i + j + k.$$

Its norm is $4 + 1 + 1 = 6 = 2 \cdot 3$.

**Example (Units and inverses of quaternions).** Over $\mathbb{Z}$ the units are the quaternions with $N(a) = \pm 1$, by the theorem on units. A sum of four integer squares is $1$ only when one entry is $\pm 1$ and the others are $0$. So $\mathbb{H}[\mathbb{Z}]$ has exactly the eight units $\pm 1, \pm i, \pm j, \pm k$, the quaternion group. Over $\mathbb{Q}$, the quaternion $a = 1 + 2 i + 2 j + 4 k$ has $N(a) = 1 + 4 + 4 + 16 = 25$, so $a^{-1} = \frac{1}{25}(1 - 2 i - 2 j - 4 k)$.

### The library around it

Section 6 of this chapter describes the rest of the library of $R \oplus M$: the powers, the inverse over a division ring, and the ideal $0 \oplus M$ (`TrivSqZeroExt.kerIdeal_sq`). The main entries for this section are these:

- `TrivSqZeroExt.inl_fst_add_inr_snd_eq`: each element is $\mathrm{inl}(x_1) + \mathrm{inr}(x_2)$.
- `TrivSqZeroExt.inl_mul_inr` and `TrivSqZeroExt.inr_mul_inl`: the actions of $R$ on $M$ as products in $R \oplus M$.
- `TrivSqZeroExt.lift`: the algebra map $f(x_1) + g(x_2)$ of the universal property.
- `TrivSqZeroExt.algHom_ext'`: two algebra maps that agree on $R$ and on $M$ are equal.

The module `Mathlib.Algebra.Quaternion` has the norm. `Quaternion.normSq_nonneg` and `Quaternion.normSq_eq_zero` hold over a linearly ordered commutative ring. `Quaternion.normSq_add` gives $N(a + b) = N(a) + N(b) + 2 \operatorname{re}(a \bar b)$. The group with zero structure is `Quaternion.instGroupWithZero`. The module `Mathlib.Algebra.QuaternionBasis` has the bases: `QuaternionAlgebra.Basis.self` is the standard basis of $\mathbb{H}[R, c_1, c_2, c_3]$, `QuaternionAlgebra.Basis.ext` says that a basis is fixed by $i$ and $j$, and `QuaternionAlgebra.lift` is the bijection between the bases of $A$ and the algebra maps to $A$.

### Exercises

1. (A) In $R \oplus M$ with $R$ commutative and equal actions, show that $(1, m)^n = (1, n m)$ for each $n \ge 0$.
2. (A) Compute $(3 + 2 \varepsilon)^{-1}$ in $\mathbb{Q}[\varepsilon]$, and check the result with the formula of the theorem on units.
3. (B) Show that $\mathrm{fst}$ induces a ring isomorphism from $(R \oplus M)/(0 \oplus M)$ to $R$. Show that $(0 \oplus M)^2 = 0$.
4. (B) Let $K$ be a field. Show that the ideals of $K[\varepsilon]$ are $0$, $K \varepsilon$ and $K[\varepsilon]$. Hint: an element outside $K \varepsilon$ is a unit by the theorem on units.
5. (B) Use the universal property to build an algebra map $R[\varepsilon] \to M_2(R)$ with $a + b \varepsilon \mapsto \begin{pmatrix} a & b \\ 0 & a \end{pmatrix}$, and show that it is injective.
6. (B) Prove that $N(\bar a) = N(a)$ and that $\bar{\bar a} = a$ for $a \in \mathbb{H}[R]$.
7. (B) Let $(i, j, k)$ be a quaternion basis for the constants $c_1, c_2, c_3$. Prove that $k^2 = -c_1 c_3$ from the four relations.
8. (C) Show that the units of $\mathbb{H}[\mathbb{Z}[\tfrac{1}{2}]]$ include $\tfrac{1}{2}(1 + i + j + k)$, and find its order in the group of units.

### Notes and history

The quaternions are the quaternions of Hamilton in the textbooks. The multiplicativity of their norm gives the four-square identity of Euler. The identity is the first step of the proof of the four-square theorem of Lagrange: each natural number is a sum of four squares. The trivial square-zero extension of a commutative ring by a module is the principle of idealization of Nagata in textbooks of commutative algebra: it turns a module into an ideal of a larger ring.

### Reference

<?reference?>
