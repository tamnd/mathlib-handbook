---
title: Orthogonal projections and conjugation in star-ordered rings
kind: theory
modules:
  - Mathlib.Algebra.Star.Orthogonal
  - Mathlib.Algebra.Order.Star.Orthogonal
  - Mathlib.Algebra.Order.Star.Conjugate
  - Mathlib.Algebra.Order.Star.Projection
explains:
  E3: [isStarProjection_sum_iff]
  E2: [IsSelfAdjoint.isStarOrtho_iff_mul_eq_zero, IsStarProjection.sum, StarOrderedRing.conjOrderHomMulHom, StarOrderedRing.conjOrderHomMonoidHom, StarOrderedRing.conjPositiveLinearMap, IsStarOrtho.anti_left, IsStarOrtho.sum_left_iff, IsStarProjection.isStarOrtho_of_add, isStarProjection_add_iff_of_nonneg, IsStarProjection.sub_tfae]
  E1: auto
lower:
  IsSelfAdjoint.isStarOrtho_iff_mul_eq_zero: "the form of the definition of IsStarOrtho for self-adjoint elements; it reduces the two equations of isStarOrtho_iff to one product"
  IsStarProjection.sum: "the easy direction of isStarProjection_sum_iff, which holds in each star ring"
  StarOrderedRing.conjOrderHomMulHom: "bundles StarOrderedRing.conjOrderHom as a multiplicative map; its content is StarOrderedRing.conjOrderHom_mul"
  StarOrderedRing.conjOrderHomMonoidHom: "the unital form of StarOrderedRing.conjOrderHomMulHom; it adds StarOrderedRing.conjOrderHom_one"
  StarOrderedRing.conjPositiveLinearMap: "the form of StarOrderedRing.conjOrderHom as a positive linear map; the linear part is LinearMap.mulLeftRight"
  IsStarOrtho.anti_left: "a step toward isStarProjection_sum_iff; it follows from isStarOrtho_iff_of_nonneg and star_right_conjugate_le_conjugate"
  IsStarOrtho.sum_left_iff: "the form of IsStarOrtho.add_left_iff for finite sums, proved with IsStarOrtho.anti_left"
  IsStarProjection.isStarOrtho_of_add: "the main step of isStarProjection_sum_iff for two summands"
  isStarProjection_add_iff_of_nonneg: "a variant of isStarProjection_add_iff in which one summand is only nonnegative"
  IsStarProjection.sub_tfae: "a list of equivalent conditions; each condition is also its own lemma, such as IsStarProjection.sub_iff_mul_eq_left, and IsStarProjection.le_tfae extends the list"
families: []
requires: [V06.C01, V06.C07, V06.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Orthogonal projections and conjugation in star-ordered rings

### Overview

In the algebra of operators on a Hilbert space, a projection is an operator $p$ with $p^2 = p = p^*$. It is the orthogonal projection onto a closed subspace. Two projections are orthogonal when their subspaces are orthogonal, and then their sum is the projection onto the sum of the subspaces. The converse is a classical fact: if a finite sum of projections is a projection, then the projections are pairwise orthogonal. Its proof uses the order on operators, not the Hilbert space.

This section proves that fact in each star-ordered ring with a proper star. Section 3 defines the star projections and the relation $p \perp q$, and Section 5 lists the library around them. Here the proofs are given in order. The first tools are the conjugation maps $x \mapsto r x r^*$, which are monotone. With them, orthogonality to a nonnegative element is antitone: if $0 \le a \le b$ and $b \perp c$, then $a \perp c$. Then the sum of two projections, the difference of two projections and the finite sums follow.

### Definitions

Let $R$ be a non-unital ring with an involution $x \mapsto x^*$ that reverses products. The definitions of Section 3 are the following.

**Definition (Star orthogonal).** Elements $p, q \in R$ are star orthogonal, $p \perp q$, if $p q^* = 0$ and $q^* p = 0$.

**Definition (Star projection).** An element $p \in R$ is a star projection if $p^2 = p$ and $p^* = p$.

In Mathlib these are `IsStarOrtho p q`, with the notation `p ⋆⟂ q` in the scope `StarRing`, and `IsStarProjection p`. The relation is symmetric (`isStarOrtho_comm`), since $(p q^*)^* = q p^*$ and $(q^* p)^* = p^* q$.

For a star-ordered ring, Chapter 8 gives the order: $x \le y$ if and only if $y - x$ is a finite sum of elements $s^* s$. A star projection is nonnegative, since $p = p^* p$ (`IsStarProjection.nonneg`). The star is proper if $x^* x = 0$ implies $x = 0$. This is the class `IsProperStar`. In a star-ordered ring with a proper star, a finite sum of nonnegative elements is $0$ only when each summand is $0$.

**Definition (Conjugation map).** Let $R$ be a star-ordered ring, and let $r \in R$. The conjugation by $r$ is the map $c_r : R \to R$, $c_r(x) = r x r^*$.

The map is not a ring homomorphism, but it is monotone and additive. The library bundles it in three ways.

::: mathlib
`StarOrderedRing.conjOrderHomMulHom` · `Mathlib.Algebra.Order.Star.Conjugate`

The map $r \mapsto c_r$ as a multiplicative map from $R$ to the monotone maps `R →o R`, for a non-unital star-ordered ring. The monotone map $c_r$ alone is `StarOrderedRing.conjOrderHom r`, and the multiplicative property is `StarOrderedRing.conjOrderHom_mul`.

<?decl StarOrderedRing.conjOrderHomMulHom?>
:::

::: mathlib
`StarOrderedRing.conjOrderHomMonoidHom` · `Mathlib.Algebra.Order.Star.Conjugate`

The same map as a monoid homomorphism, for a unital star-ordered ring, with `StarOrderedRing.conjOrderHom_one` for $c_1 = \mathrm{id}$. The lemma `StarOrderedRing.toMulHom_conjOrderHomMonoidHom` says that it forgets to the multiplicative form.

<?decl StarOrderedRing.conjOrderHomMonoidHom?>
:::

::: mathlib
`StarOrderedRing.conjPositiveLinearMap` · `Mathlib.Algebra.Order.Star.Conjugate`

The map $c_r$ as a positive linear map over a semiring $S$ that acts on $R$, `R →ₚ[S] R`. Its linear part is `LinearMap.mulLeftRight S (r, star r)`, and `StarOrderedRing.toOrderHom_conjPositiveLinearMap` says that its order part is `StarOrderedRing.conjOrderHom r`.

<?decl StarOrderedRing.conjPositiveLinearMap?>
:::

### Theorems and proofs

**Proposition (Conjugation is monotone and multiplicative).** Let $R$ be a star-ordered ring, and let $r, s \in R$. Then $c_r$ is additive and monotone, $c_r \circ c_s = c_{r s}$, and $c_1$ is the identity if $R$ has a unit. In particular $c_r(x) \ge 0$ when $x \ge 0$.

*Proof.* Additivity is the distributive law. If $x \le y$, then $y - x = \sum_i s_i^* s_i$, and $c_r(y) - c_r(x) = \sum_i r s_i^* s_i r^* = \sum_i (s_i r^*)^* (s_i r^*)$, since $(s_i r^*)^* = r s_i^*$. So $c_r(x) \le c_r(y)$. For the composite, $c_r(c_s(x)) = r s x s^* r^* = (r s) x (r s)^*$, since $(r s)^* = s^* r^*$. $\square$

The proof of monotonicity is `monotone_conjugate_star_right`. The same proof with $r^* x r$ gives `star_left_conjugate_nonneg` and the other side.

**Proposition (Orthogonality of self-adjoint elements).** Let $p$ and $q$ be self-adjoint. Then $p \perp q$ if and only if $p q = 0$.

*Proof.* Since $q^* = q$, the relation $p \perp q$ says $p q = 0$ and $q p = 0$. If $p q = 0$, then $q p = q^* p^* = (p q)^* = 0^* = 0$. $\square$

::: mathlib
`IsSelfAdjoint.isStarOrtho_iff_mul_eq_zero` is this statement. The form with the two products is `IsSelfAdjoint.isStarOrtho_iff'`.

<?decl IsSelfAdjoint.isStarOrtho_iff_mul_eq_zero?>
:::

**Proposition (A sum of orthogonal projections).** Let $p_1, \dots, p_n$ be star projections with $p_i \perp p_j$ for $i \ne j$. Then $p_1 + \dots + p_n$ is a star projection.

*Proof.* The sum $P$ is self-adjoint, since each $p_i$ is. Expand the square: $P^2 = \sum_{i, j} p_i p_j$. For $i \ne j$, $p_i p_j = 0$ by the previous proposition, and $p_i p_i = p_i$. So $P^2 = \sum_i p_i = P$. $\square$

::: mathlib
`IsStarProjection.sum` is the statement for a sum over a `Finset`, with the hypothesis that the family is pairwise star orthogonal on it. The step $P^* P = \sum_i p_i^* p_i$ is `Set.Pairwise.star_sum_mul_sum_of_isStarOrtho`. The form for two summands is `IsStarOrtho.isStarProjection_add`. The proof needs no order.

<?decl IsStarProjection.sum?>
:::

From here to the end of the section, $R$ is a star-ordered ring with a proper star. Section 5 proves the criterion `isStarOrtho_iff_of_nonneg`: for $a \ge 0$, $a \perp b$ holds if and only if $b^* a b = 0$ and $b a b^* = 0$.

**Lemma (Orthogonality is antitone).** Let $0 \le a \le b$, and let $b \perp c$. Then $a \perp c$.

*Proof.* By the criterion for $b \ge 0$, $c^* b c = 0$ and $c b c^* = 0$. Conjugation is monotone, so $0 \le c^* a c \le c^* b c = 0$, and $c^* a c = 0$ by antisymmetry. In the same way $c a c^* = 0$. The criterion for $a \ge 0$ gives $a \perp c$. $\square$

::: mathlib
`IsStarOrtho.anti_left` is the lemma, with the hypotheses `0 ≤ a`, `a ≤ b` and `b ⋆⟂ c`. The forms `IsStarOrtho.anti_right` and `IsStarOrtho.anti` act on the other side and on both sides. The step "two nonpositive conjugates are $0$" is `IsStarOrtho.of_nonneg`.

<?decl IsStarOrtho.anti_left?>
:::

**Corollary (Orthogonality to a sum).** Let $f_1, \dots, f_n \ge 0$. Then $(f_1 + \dots + f_n) \perp c$ if and only if $f_j \perp c$ for each $j$.

*Proof.* If each $f_j \perp c$, then the sum is orthogonal to $c$, since both equations of the definition are additive in the first argument. Conversely, $0 \le f_j \le \sum_i f_i$, since the other summands are nonnegative, and the lemma gives $f_j \perp c$. $\square$

::: mathlib
`IsStarOrtho.sum_left_iff` is the corollary for a sum over a `Finset`. The case of two summands is `IsStarOrtho.add_left_iff`, and `IsStarOrtho.sum_right_iff` is the form on the right.

<?decl IsStarOrtho.sum_left_iff?>
:::

**Lemma (A projection below a projection).** Let $p$ be a star projection, let $q \ge 0$, and let $p + q$ be a star projection. Then $p \perp q$.

*Proof idea.* Let $e = p + q$. Then $0 \le p \le e$. The main step is that $p e = p$. With a unit, conjugate by $1 - e$: $0 \le (1 - e) p (1 - e) \le (1 - e) e (1 - e) = 0$. So $(1 - e) p (1 - e) = 0$, and since $p = p^* p$, this says $x^* x = 0$ for $x = p (1 - e)$. The star is proper, so $p (1 - e) = 0$, which is $p e = p$. The library proof avoids the unit, but the idea is the same. Now $p = p e = p^2 + p q = p + p q$, so $p q = 0$. The element $q$ is self-adjoint, since it is nonnegative, and the proposition on self-adjoint elements gives $p \perp q$. $\square$

::: mathlib
`IsStarProjection.isStarOrtho_of_add` is the lemma. With $q$ a star projection it gives `isStarProjection_add_iff`: the sum of two star projections is a star projection if and only if they are orthogonal.

<?decl IsStarProjection.isStarOrtho_of_add?>
:::

**Theorem (Finite sums of projections).** Let $R$ be a star-ordered ring with a proper star, and let $p_1, \dots, p_n$ be star projections in $R$. Then $p_1 + \dots + p_n$ is a star projection if and only if $p_i \perp p_j$ for all $i \ne j$.

::: mathlib
`isStarProjection_sum_iff` · `Mathlib.Algebra.Order.Star.Orthogonal`

Stated for a family `f : ι → A` and a `Finset` $s$, with the hypothesis that each `f i` with `i ∈ s` is a star projection. The right side is `(s : Set ι).Pairwise ((· ⋆⟂ ·) on f)`. The class assumptions are `[NonUnitalRing A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [IsProperStar A]`, which hold in each C*-algebra.

<?decl isStarProjection_sum_iff?>
:::

*Proof.* If the projections are pairwise orthogonal, the sum is a projection by the proposition on sums. Conversely, let $P = \sum_k p_k$ be a star projection, and let $i \ne j$. Write $P = p_i + Q$ with $Q = \sum_{k \ne i} p_k$. Each $p_k$ is nonnegative, so $Q \ge 0$. The element $p_i + Q = P$ is a star projection, so the lemma on a projection below a projection gives $p_i \perp Q$. Then $Q \perp p_i$ by symmetry. The corollary on sums, applied to the nonnegative summands of $Q$, gives $p_k \perp p_i$ for each $k \ne i$, and in particular $p_j \perp p_i$. By symmetry, $p_i \perp p_j$. $\square$

The converse cannot come from the case of two summands by induction, since the partial sums need not be projections a priori. The proof avoids this with the corollary on sums, which uses only that the summands are nonnegative.

**Example.** In $\mathbb{C}^3$ with the coordinatewise operations, the coordinatewise conjugation and the coordinatewise order, the star projections are the vectors with entries $0$ and $1$. Two of them are orthogonal exactly when no coordinate is $1$ in both. The sum $(1, 0, 0) + (0, 1, 0) = (1, 1, 0)$ is a projection, and the two summands are orthogonal. The sum $(1, 0, 0) + (1, 1, 0) = (2, 1, 0)$ is not a projection, since $2^2 \ne 2$, and the summands are not orthogonal.

**Example.** In the $2 \times 2$ complex matrices with the conjugate transpose, let $e = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $f = \tfrac12 \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, the projections onto the first axis and onto the diagonal line. Then $e f = \tfrac12 \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix} \ne 0$, so $e$ and $f$ are not orthogonal. The theorem says that $e + f$ is not a projection. Directly, $(e + f)^2 = e + f + e f + f e$, and $e f + f e = \tfrac12 \begin{pmatrix} 2 & 1 \\ 1 & 0 \end{pmatrix} \ne 0$.

**Proposition (A projection plus a nonnegative element).** Let $p$ be a star projection and let $q \ge 0$. Then $p + q$ is a star projection if and only if $q$ is a star projection and $p \perp q$.

*Proof.* If $q$ is a star projection and $p \perp q$, then $p + q$ is a star projection by the proposition on sums. Conversely, the lemma on a projection below a projection gives $p \perp q$. Then $p q = 0$ and $q p = 0$, and $q = (p + q) - p$. Expand: $q^2 = (p + q)^2 - (p + q) p - p (p + q) + p^2 = (p + q) - p - p + p = q$, since $(p + q) p = p = p (p + q)$. So $q$ is a star projection. $\square$

::: mathlib
`isStarProjection_add_iff_of_nonneg` is this statement. The proof in the library uses `IsStarProjection.sub_of_mul_eq_left` for the last step.

<?decl isStarProjection_add_iff_of_nonneg?>
:::

**Proposition (The difference of two projections).** Let $R$ be a star ring in which $n x = n y$ with $n \ge 1$ implies $x = y$, and let $p$ and $q$ be star projections. The following are equivalent: (1) $q - p$ is a star projection; (2) $q - p$ is idempotent; (3) $p \perp (q - p)$; (4) $q p = p$; (5) $p q = p$; (6) $q p q = p$.

*Proof.* The element $q - p$ is self-adjoint, so (1) and (2) are equivalent. Since $q - p$ and $p$ are self-adjoint, (3) says $p (q - p) = 0$, which is (5). Statements (4) and (5) are equivalent by the star, since $(p q)^* = q p$ and $p^* = p$. If (4) and (5) hold, then $q p q = p q = p$, which is (6). If (6) holds, then $q p = q (q p q) = q p q = p$, which is (4). It remains to connect (2) with (5). Expand: $(q - p)^2 = q - q p - p q + p$. So (2) holds if and only if $q p + p q = 2 p$. If (5) holds, then (4) holds, and $q p + p q = 2 p$. Conversely, multiply $q p + p q = 2 p$ by $p$ on the left and on the right: $p q p + p q = 2 p$ and $q p + p q p = 2 p$. So $p q = q p$, and then $2 p q = 2 p$. The hypothesis on $R$ gives $p q = p$. $\square$

::: mathlib
`IsStarProjection.sub_tfae` is the list of the six conditions, as `List.TFAE`. The hypothesis on $R$ is the class `HasUniqueDiv`. In a star-ordered ring with a proper star the class holds (`StarOrderedRing.hasUniqueDiv`), and `IsStarProjection.le_tfae` adds the conditions $p \le q$ and $p q p = p$.

<?decl IsStarProjection.sub_tfae?>
:::

The condition on $R$ is necessary for the step from $2 p q = 2 p$ to $p q = p$. In a ring of characteristic $2$, the element $2 p$ is $0$, so $(q - p)^2 = q - p$ says only that $p q + q p = 0$. For example, in $\mathbb{Z}/2$ with the trivial star, $p = 1$ and $q = 0$ are star projections, and $q - p = 1$ is a star projection, but $p q = 0 \ne p$.

### Examples

**Example (Conjugation by a unitary).** Let $u$ be unitary in a star-ordered ring with a unit. Then $c_u$ is a monotone bijection with the monotone inverse $c_{u^*}$, since $c_{u^*} \circ c_u = c_{u^* u} = c_1$. So $c_u$ is an order isomorphism. It maps star projections to star projections and keeps orthogonality, since it is a star algebra automorphism by Section 7. In the matrices, this is the change of an orthonormal basis.

**Example (Conjugation by a projection).** Let $e$ be a star projection. Then $c_e(x) = e x e$ is monotone, so $0 \le x \le y$ gives $0 \le e x e \le e y e$. For $y = 1$ and a projection $x$, this gives $0 \le e x e \le e$. In the matrices, $e x e$ is the compression of $x$ to the range of $e$.

**Example (A nonnegative element that is not a projection).** In $\mathbb{R}$ with the trivial star, the star projections are $0$ and $1$. Let $p = 1$ and $q = 1$. Then $q \ge 0$, but $p + q = 2$ is not a projection, and $p$ and $q$ are not orthogonal, since $p q = 1$. Let $p = 0$ and $q = \tfrac12$. Then $p \perp q$, but $p + q = \tfrac12$ is not a projection, since $q$ is not one. Both parts of the condition in the proposition on a projection plus a nonnegative element are necessary.

### The library around it

- `isStarOrtho_iff` and `isStarOrtho_comm`: the definition and the symmetry of star orthogonality.
- `IsSelfAdjoint.isStarOrtho_iff'` and `IsStarOrtho.mul_eq_zero'`: the products of orthogonal self-adjoint elements.
- `IsStarOrtho.add_left` and `IsStarOrtho.sum_left`: orthogonality is additive.
- `StarOrderedRing.conjOrderHom`, `StarOrderedRing.conjOrderHom_mul` and `StarOrderedRing.conjOrderHom_one`: the conjugation map.
- `star_right_conjugate_le_conjugate` and `star_left_conjugate_eq_zero_iff`: the order facts for conjugates.
- `IsStarOrtho.of_nonneg`, `IsStarOrtho.anti_right`, `IsStarOrtho.anti` and `IsStarOrtho.left_of_add_left`: the antitone forms.
- `IsStarProjection.add`, `IsStarOrtho.isStarProjection_add` and `isStarProjection_add_iff`: the sum of two projections.
- `IsStarProjection.sub_iff_mul_eq_left` and `IsStarProjection.sub_iff_mul_eq_right`: the difference of two projections.
- `IsStarProjection.le_tfae`: the order on projections, in Section 5.

### Exercises

1. (B) Let $p_1, p_2, p_3$ be star projections in a star-ordered ring with a proper star, and let $p_1 + p_2 + p_3$ be a star projection. Show that $p_1 + p_2$ is a star projection. Which Mathlib theorem gives the orthogonality, and which gives the sum?
2. (B) Let $p$ and $q$ be self-adjoint with $p q = 0$. Show that $q p = 0$ and $p \perp q$ without the library.
3. (B) Let $p$ be a star projection in a ring with a unit. Show that $p \perp (1 - p)$, and that $1 - p$ is a star projection.
4. (B) Let $p$ and $q$ be star projections with $p q = p$. Show that $q - p$ is a star projection and that $p \perp (q - p)$. Interpret the result for two subspaces $V \subseteq W$ of $\mathbb{C}^n$.
5. (B) Show that the corollary on orthogonality to a sum is false without the hypothesis $f_i \ge 0$. Hint: in $\mathbb{R}^2$ with the trivial star, take $f_1 = (1, 0)$, $f_2 = (-1, 0)$ and $c = (1, 0)$.
6. (B) Let $r$ be an element of a star-ordered ring with a unit, and let $r^* r = 1$. Show that $c_r$ maps star projections to star projections, and that it keeps orthogonality.
7. (C) Let $R$ be a star-ordered ring with a proper star, and let $p_1, \dots, p_n$ be star projections with $\sum_i p_i \le 1$. Is $\sum_i p_i$ a star projection? Give a proof or a counterexample in the $2 \times 2$ matrices.

### Notes and history

The order on projections and the relation between sums and orthogonality come from the theory of operator algebras of von Neumann and Murray, where the projections of a von Neumann algebra form a lattice. In that theory the results of this section have short proofs with the Hilbert space: $p \le q$ says that the range of $p$ is in the range of $q$. The proofs in this section use only the star, the order and the proper star, so they hold in each star-ordered ring with a proper star, for example in each C*-algebra. Volume 16 uses them for the continuous functional calculus.

### Reference

<?reference?>
