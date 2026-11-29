---
title: Complete ordered fields and the uniqueness of the reals
kind: theory
modules:
  - Mathlib.Algebra.Order.CompleteField
explains:
  E3: [ConditionallyCompleteLinearOrderedField.uniqueOrderRingIso]
  E2: [ConditionallyCompleteLinearOrderedField.inducedMap, ConditionallyCompleteLinearOrderedField.uniqueOrderRingHom]
  E1: auto
lower:
  ConditionallyCompleteLinearOrderedField.inducedMap: "the construction in the proof of the main theorem; the definition is a supremum of rationals"
  ConditionallyCompleteLinearOrderedField.uniqueOrderRingHom: "the uniqueness step in the proof of the main theorem"
families: []
requires: [V06.C01, V06.C03, V04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Complete ordered fields and the uniqueness of the reals

### Overview

Section 3 states that every archimedean ordered field embeds in $\mathbb{R}$, and that $\mathbb{R}$ is the unique complete ordered field up to a unique isomorphism. It does not prove the statement. This section gives the full proof. The map sends an element $a$ to the supremum of the rationals below $a$. The proof shows that this map respects sums, products and the order, and that no other map does.

The main theorem says that two conditionally complete linearly ordered fields have exactly one isomorphism of ordered rings between them. So the axioms of a complete ordered field determine $\mathbb{R}$, and each construction of $\mathbb{R}$ (by Cauchy sequences, by Dedekind cuts, by decimal expansions) gives the same ordered field. The proof uses the embedding of $\mathbb{Q}$ in each ordered field from Section 2, the density of $\mathbb{Q}$ from Section 3, and suprema from Volume 4.

In this section an ordered field is a field with a linear order that makes it a strict ordered ring, as in Section 2. For an ordered field $L$ and $q \in \mathbb{Q}$, the letter $q$ also denotes the image of $q$ in $L$. This image respects the order, so the order of two rationals is the same in each ordered field.

### Definitions

**Definition (Complete ordered field).** An ordered field $L$ is *conditionally complete* if each nonempty subset of $L$ that is bounded above has a least upper bound $\sup S$ in $L$.

The field $\mathbb{R}$ is conditionally complete, and this is its defining property in analysis. The field $\mathbb{Q}$ is not: the set of $q \in \mathbb{Q}$ with $q^2 < 2$ has no least upper bound in $\mathbb{Q}$.

**Definition (Induced map).** Let $K$ be an archimedean ordered field, and let $L$ be a conditionally complete ordered field. The *induced map* $\iota : K \to L$ is
$$\iota(a) = \sup \{ q \in \mathbb{Q} : q < a \text{ in } K \},$$
where the supremum is taken in $L$.

The set is nonempty and bounded above, since $K$ is archimedean: there is $n \in \mathbb{N}$ with $-n < a < n$, so $-n$ is in the set and $n$ is an upper bound. So $\iota(a)$ is defined. The idea is that an element of an archimedean field is determined by the rationals below it.

::: mathlib
`ConditionallyCompleteLinearOrderedField.inducedMap` · `Mathlib.Algebra.Order.CompleteField`

`inducedMap α β x = sSup (cutMap β x)`, where `LinearOrderedField.cutMap β x` is the set of the images in `β` of the rationals below `x`. The definition needs no hypothesis on `α`, since `sSup` has a value for each set, and the lemmas add `[Archimedean α]`.

<?decl ConditionallyCompleteLinearOrderedField.inducedMap?>
:::

### Theorems and proofs

**Lemma (Complete fields are archimedean).** A conditionally complete ordered field $L$ is archimedean.

*Proof.* Suppose not. By Section 3 there is then $x \in L$ with $n \le x$ for each $n \in \mathbb{N}$. So the set $\mathbb{N} \subseteq L$ is nonempty and bounded above, and it has a supremum $s$. The element $s - 1$ is smaller than $s$, so it is not an upper bound, and $s - 1 < m$ for some $m \in \mathbb{N}$. Then $s < m + 1$, and $m + 1 \in \mathbb{N}$. This contradicts the choice of $s$. $\square$

So $\mathbb{Q}$ is dense in $L$ by Section 3. In particular, two elements $u, v \in L$ are equal if they have the same rationals below them: if $u < v$, a rational $q$ with $u < q < v$ is below $v$ and not below $u$.

For the rest of the section, $K$ is an archimedean ordered field, $L$ is a conditionally complete ordered field, and $\iota : K \to L$ is the induced map.

**Lemma (Rationals below the image).** For each $a \in K$ and $q \in \mathbb{Q}$, $q < \iota(a)$ in $L$ if and only if $q < a$ in $K$.

*Proof.* Suppose that $q < a$. By density in $K$ there is $r \in \mathbb{Q}$ with $q < r < a$. Then $r$ is in the set that defines $\iota(a)$, so $q < r \le \iota(a)$. Conversely, suppose that $q < \iota(a)$. Then $q$ is not an upper bound of the set, so there is $r$ in the set with $q < r$. So $q < r < a$. $\square$

**Proposition (First properties of the induced map).**

1. $\iota(q) = q$ for each $q \in \mathbb{Q}$.
2. If $a < b$ in $K$, then $\iota(a) < \iota(b)$.
3. $\iota(a + b) = \iota(a) + \iota(b)$ for all $a, b \in K$.

*Proof.* (1) By the lemma, the rationals below $\iota(q)$ are the rationals below $q$. So $\iota(q) = q$ by the remark after the first lemma.

(2) Choose $q \in \mathbb{Q}$ with $a < q < b$. By the lemma, $q < \iota(b)$, and $q < \iota(a)$ is false. So $\iota(a) \le q < \iota(b)$.

(3) It is enough to show that a rational $q$ is below $\iota(a + b)$ if and only if it is below $\iota(a) + \iota(b)$. Suppose that $q < \iota(a + b)$, so $q < a + b$ by the lemma. Then $q - b < a$, and there is a rational $r$ with $q - b < r < a$. The rational $s = q - r$ satisfies $s < b$. By the lemma, $r < \iota(a)$ and $s < \iota(b)$, so $q = r + s < \iota(a) + \iota(b)$. Conversely, suppose that $q < \iota(a) + \iota(b)$. By density in $L$, there is a rational $r$ with $q - \iota(b) < r < \iota(a)$, and then a rational $s$ with $q - r < s < \iota(b)$. By the lemma, $r < a$ and $s < b$. So $q < r + s < a + b$, and $q < \iota(a + b)$. $\square$

By (3), $\iota(0) = 0$ and $\iota(-a) = -\iota(a)$.

**Proposition (The induced map is multiplicative).** For all $a, b \in K$, $\iota(a b) = \iota(a) \iota(b)$.

*Proof.* First let $a, b > 0$. Then $\iota(a), \iota(b) > 0$ by part (2), and $a b > 0$. Let $q$ be rational. If $q \le 0$, then $q$ is below both $\iota(a b)$ and $\iota(a) \iota(b)$. Let $q > 0$. Suppose that $q < a b$. Then $q/b < a$, and there is a rational $r$ with $\max(q/b, 0) < r < a$. Then $q/r < b$, and there is a rational $s$ with $q/r < s < b$. By the lemma, $0 < r < \iota(a)$ and $0 < s < \iota(b)$, so $q < r s < \iota(a) \iota(b)$. Conversely, suppose that $q < \iota(a) \iota(b)$. The same argument in $L$ gives rationals $r, s > 0$ with $r < \iota(a)$, $s < \iota(b)$ and $q < r s$. By the lemma, $r < a$ and $s < b$, so $q < r s < a b$. So $q < \iota(a b)$ if and only if $q < \iota(a) \iota(b)$, and the two are equal.

If $a = 0$ or $b = 0$, both sides are $0$. The other signs reduce to the positive case with $\iota(-a) = -\iota(a)$: for instance, for $a < 0 < b$, $\iota(a b) = -\iota((-a) b) = -\iota(-a) \iota(b) = \iota(a) \iota(b)$. $\square$

So $\iota$ is a ring homomorphism that preserves the order, and it is injective by part (2).

**Theorem (Uniqueness of the embedding).** Each ring homomorphism $\varphi : K \to L$ that preserves the order is equal to $\iota$.

*Proof.* A ring homomorphism fixes the integers, and so it fixes each rational $m/n$, since $n \varphi(m/n) = \varphi(m) = m$. Let $a \in K$ and $q \in \mathbb{Q}$. If $q < a$, choose a rational $r$ with $q < r < a$. Then $q < r = \varphi(r) \le \varphi(a)$. If $a \le q$, then $\varphi(a) \le \varphi(q) = q$. So the rationals below $\varphi(a)$ are the rationals below $a$, which are the rationals below $\iota(a)$ by the lemma. So $\varphi(a) = \iota(a)$. $\square$

::: mathlib
`ConditionallyCompleteLinearOrderedField.uniqueOrderRingHom` · `Mathlib.Algebra.Order.CompleteField`

The instance `Unique (α →+*o β)` for an archimedean `α` and a conditionally complete `β`. The element is `inducedOrderRingHom α β`, the induced map as an ordered ring homomorphism. The uniqueness comes from `OrderRingHom.subsingleton` of Section 8.

<?decl ConditionallyCompleteLinearOrderedField.uniqueOrderRingHom?>
:::

**Theorem (Uniqueness of the complete ordered field).** Let $L$ and $L'$ be conditionally complete ordered fields. There is exactly one isomorphism of ordered rings $L \to L'$.

*Proof.* By the first lemma, $L$ and $L'$ are archimedean. So there are induced maps $\iota : L \to L'$ and $\iota' : L' \to L$. They are ring homomorphisms that preserve the order. The composite $\iota' \circ \iota : L \to L$ is a ring homomorphism that preserves the order, and so is the identity of $L$. By the uniqueness of the embedding, with $K = L$, the two are equal. In the same way $\iota \circ \iota'$ is the identity of $L'$. So $\iota$ is a bijection, and its inverse $\iota'$ preserves the order. So $\iota$ is an isomorphism of ordered rings. Each isomorphism of ordered rings $L \to L'$ is a ring homomorphism that preserves the order, so it is $\iota$ by the uniqueness of the embedding. $\square$

::: mathlib
`ConditionallyCompleteLinearOrderedField.uniqueOrderRingIso` · `Mathlib.Algebra.Order.CompleteField`

The instance `Unique (β ≃+*o γ)` for two types with `[Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β]`, and the same for `γ`. The element is `inducedOrderRingIso β γ`, and its inverse is `inducedMap γ β` by `inducedMap_inv_self`. Like the other instances of the file, it is scoped: it applies after `open ConditionallyCompleteLinearOrderedField`.

<?decl ConditionallyCompleteLinearOrderedField.uniqueOrderRingIso?>
:::

### Examples

**Example (The rationals in the reals).** Let $K = \mathbb{Q}$ and $L = \mathbb{R}$. By part (1) of the first proposition, $\iota(q) = q$, so $\iota$ is the inclusion of $\mathbb{Q}$ in $\mathbb{R}$. By the uniqueness of the embedding, it is the only ring homomorphism $\mathbb{Q} \to \mathbb{R}$ that preserves the order.

**Example (Two orders on $\mathbb{Q}(\sqrt 2)$).** Let $K = \mathbb{Q}(\sqrt 2)$, the subfield of $\mathbb{R}$ of Chapter 3, Section 2. With the order of $\mathbb{R}$, $K$ is archimedean, and $\iota$ is the inclusion $K \to \mathbb{R}$. The conjugation $\sigma(a + b \sqrt 2) = a - b \sqrt 2$ is a ring automorphism of $K$. Define a second order on $K$ by $x \prec y$ if $\sigma(x) < \sigma(y)$ in $\mathbb{R}$. It is again an archimedean field order, and $0 \prec -\sqrt 2$. For this order, the rationals below $\sqrt 2$ are the rationals below $-\sqrt 2$ in $\mathbb{R}$, so $\iota(\sqrt 2) = -\sqrt 2$, and $\iota = \sigma$. So the induced map depends on the order of $K$, not only on the field.

**Counterexample (A field that is not archimedean).** Let $K = \mathbb{R}(x)$ with the order of Section 2, in which $x > n$ for each $n$. Each rational is below $x$, so the set that defines $\iota(x)$ is not bounded above, and $\iota$ is not defined. There is no ring homomorphism $K \to \mathbb{R}$ that preserves the order: the image of $x$ would be larger than each natural number.

**Counterexample (A field that is not complete).** The field $\mathbb{Q}$ is archimedean but not conditionally complete. The main theorem does not apply to $\mathbb{Q}$ and $\mathbb{R}$, and indeed there is no isomorphism: $\mathbb{R}$ is uncountable and $\mathbb{Q}$ is countable.

**Example (Automorphisms of $\mathbb{R}$).** Take $L = L' = \mathbb{R}$ in the main theorem. The only isomorphism of ordered rings $\mathbb{R} \to \mathbb{R}$ is the identity. Section 8 shows more: each ring homomorphism $\mathbb{R} \to \mathbb{R}$ preserves the order, so the identity is the only ring homomorphism.

### The library around it

The file `Mathlib.Algebra.Order.CompleteField` follows the proof of this section. The first lemma is `ConditionallyCompleteLinearOrderedField.to_archimedean`. The lemma on rationals is `ConditionallyCompleteLinearOrderedField.coe_lt_inducedMap_iff`, part (1) is `ConditionallyCompleteLinearOrderedField.inducedMap_rat`, and part (3) is `ConditionallyCompleteLinearOrderedField.inducedMap_add`. The monotone map is `ConditionallyCompleteLinearOrderedField.inducedMap_mono`. For the products, Mathlib proves only $\iota(a a) = \iota(a) \iota(a)$ for $a > 0$, and then builds the ring homomorphism with `AddMonoidHom.mkRingHomOfMulSelfOfTwoNeZero`, since $a b = ((a + b)^2 - a^2 - b^2)/2$ in a field where $2 \ne 0$.

The bundled maps are `ConditionallyCompleteLinearOrderedField.inducedOrderRingHom` and `ConditionallyCompleteLinearOrderedField.inducedOrderRingIso`, and Section 3 lists them. The composite of two induced maps is an induced map, by `ConditionallyCompleteLinearOrderedField.inducedMap_inducedMap`, and `ConditionallyCompleteLinearOrderedField.inducedMap_inv_self` is the case that gives the inverse. The real numbers are conditionally complete by the instance `Real.instConditionallyCompleteLinearOrder`. Section 8 gives the existence of an embedding into $\mathbb{R}$ for every archimedean field, and the fact that `Real.RingHom.unique` needs no order.

**Common errors of a learner.**

- The instances `uniqueOrderRingHom` and `uniqueOrderRingIso` are scoped, so they do not act before `open ConditionallyCompleteLinearOrderedField`.
- `inducedMap α β` is defined for each `α`, but its lemmas need `[Archimedean α]`. For a field that is not archimedean the value is the junk value of `sSup` on a set that is not bounded above.

### Exercises

1. (A) Let $K = \mathbb{Q}(\sqrt 2)$ with the second order of the examples. Compute $\iota(3 - 2 \sqrt 2)$, and check that $3 - 2 \sqrt 2$ is positive for this order.
2. (A) Show that the set of $q \in \mathbb{Q}$ with $q^2 < 2$ has no least upper bound in $\mathbb{Q}$.
3. (B) Show that each ring homomorphism $\mathbb{Q} \to L$ to an ordered field $L$ is the embedding of Section 2, without the hypothesis on the order.
4. (B) Show that the image $\iota(K)$ is a subfield of $L$ that contains $\mathbb{Q}$, and that it is dense in $L$.
5. (B) Show that each nonnegative element $a$ of a conditionally complete ordered field has a square root. Hint: take the supremum of the $x \ge 0$ with $x^2 \le a$.
6. (C) Use exercise 5 to show that each ring homomorphism between two conditionally complete ordered fields preserves the order. Conclude that two such fields have exactly one ring isomorphism between them.
7. (C) Let $K$ be an archimedean ordered field. Show that $K$ is conditionally complete if and only if the induced map $K \to \mathbb{R}$ is surjective.

### Notes and history

The characterization of $\mathbb{R}$ as the complete ordered field is the base of the axiomatic approach to analysis. It shows that the different constructions of the real numbers give isomorphic fields, so analysis can use the axioms and forget the construction. The archimedean property is necessary for the embedding, and the non-archimedean fields of Section 8 have no embedding into $\mathbb{R}$.

### Reference

<?reference?>
