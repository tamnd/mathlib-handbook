---
title: Products and cancellation in the unit intervals
kind: theory
modules:
  - Mathlib.Algebra.Order.Interval.Set.Instances
explains:
  E2: [Set.Icc.instIsCancelMulZero, Set.Ico.instCommSemigroup, Set.Ico.instSemigroupWithZero, Set.Ico.instIsCancelMulZero, Set.Ioo.instCommSemigroup, Set.Ioo.instIsCancelMul]
  E1: auto
lower:
  Set.Icc.instIsCancelMulZero: "the transfer of IsCancelMulZero from the semiring to the interval from 0 to 1 along the injective coercion, an addition to Set.Icc.instCommMonoidWithZero"
  Set.Ico.instCommSemigroup: "the commutative form of the semigroup structure of the interval from 0 up to 1 without 1, pulled back by Function.Injective.commSemigroup"
  Set.Ico.instSemigroupWithZero: "the semigroup with zero on the interval from 0 up to 1 without 1, the form of Set.Icc.instCommMonoidWithZero for an interval that does not contain 1"
  Set.Ico.instIsCancelMulZero: "the transfer of IsCancelMulZero to the interval from 0 up to 1 without 1, the same proof as Set.Icc.instIsCancelMulZero"
  Set.Ioo.instCommSemigroup: "the commutative semigroup on the open interval between 0 and 1, the form of Set.Ioc.instCancelCommMonoid for an interval that does not contain 1"
  Set.Ioo.instIsCancelMul: "the cancellation law of the open interval between 0 and 1, from IsCancelMulZero of the semiring because each element is positive"
families: []
requires: [V04.C07, V04.C08, V01.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products and cancellation in the unit intervals

### Overview

Section 3 of this chapter makes the interval $[0, 1]$ of an ordered semiring $R$ into a commutative monoid with zero, and the interval $(0, 1]$ into a cancellative commutative monoid. This section treats the two intervals that do not contain $1$, the intervals $[0, 1)$ and $(0, 1)$, and the cancellation laws of all four intervals.

All the results come from two facts. The first fact is about the order: each of the four intervals is closed under the multiplication of $R$, because a product of two elements of $[0, 1]$ is at most each factor. The second fact is about the algebra: the coercion of an interval to $R$ is injective and keeps the products. So each equation that is true for all elements of $R$, such as associativity or commutativity, is true in the interval, and each implication between equations, such as a cancellation law, is true also. Which structure an interval gets depends only on which of the elements $0$ and $1$ it contains:

- $[0, 1]$ contains both, and is a monoid with zero;
- $[0, 1)$ contains $0$ but not $1$, and is a semigroup with zero;
- $(0, 1]$ contains $1$ but not $0$, and is a monoid;
- $(0, 1)$ contains neither, and is a semigroup.

The section also proves that the last two intervals need the strict form of an ordered semiring, that $(0, 1)$ has no identity element, and that the hypothesis of cancellation in $R$ is necessary.

### Definitions

Let $R$ be an ordered semiring: a semiring with a partial order in which the sum is monotone, $0 \le 1$, and the product of two nonnegative elements is monotone in each factor. It is a *strict ordered semiring* if, in addition, $0 < 1$ and the product with a positive element is strictly monotone: $0 < a$ and $b < c$ give $a b < a c$ and $b a < c a$.

**Definition (The unit intervals).** The *unit intervals* of $R$ are the four subtypes $[0, 1]$, $[0, 1)$, $(0, 1]$ and $(0, 1)$ of $R$. The product of two elements of an interval $I$ is their product in $R$, and the elements $0$ and $1$ of $I$, when they exist, are the elements $0$ and $1$ of $R$. The coercion $I \to R$ sends an element to its value in $R$.

**Definition (Semigroup with zero).** A *semigroup with zero* is a semigroup $S$ with an element $0$ such that $0 \cdot a = 0$ and $a \cdot 0 = 0$ for each $a \in S$. A monoid with zero is a semigroup with zero that has an identity element.

**Definition (Cancellation laws).** Let $M$ be a type with a multiplication. It *is cancellative* if $a b = a c$ gives $b = c$ and $b a = c a$ gives $b = c$, for all $a, b, c$. If $M$ has a zero, it is *cancellative away from zero* if the same two implications hold for each $a \ne 0$.

A semiring with no zero divisors, such as $\mathbb{Z}$ or a field, is cancellative away from zero: if $a b = a c$ and $a \ne 0$, then $a (b - c) = 0$ in a ring, so $b = c$. The library calls the first law `IsCancelMul` and the second law `IsCancelMulZero`. Neither law asks for an identity element, so both make sense for a semigroup.

### Theorems and proofs

**Proposition (Closure under products).** Let $R$ be an ordered semiring and let $x, y \in [0, 1]$. Then $0 \le x y \le y$ and $x y \le x$. So $[0, 1]$ and $[0, 1)$ are closed under multiplication. If $R$ is a strict ordered semiring, then $(0, 1]$ and $(0, 1)$ are also closed under multiplication.

*Proof.* The product of two nonnegative elements is nonnegative, so $0 \le x y$. Since $x \le 1$ and $0 \le y$, the monotonicity of the product gives $x y \le 1 \cdot y = y$, and in the same way $x y \le x \cdot 1 = x$. So $x y \le y \le 1$, and if $y < 1$, then $x y < 1$. This proves the closure of $[0, 1]$ and $[0, 1)$. In a strict ordered semiring, $0 < x$ and $0 < y$ give $0 < x y$, and the same bounds prove the closure of $(0, 1]$ and $(0, 1)$. $\square$

In an ordered semiring that is not strict, a product of two positive elements can be $0$, and then $(0, 1]$ is not closed. The examples show such a semiring.

**Lemma (Transfer along an injective map).** Let $M$ and $N$ be types with a multiplication, and let $f : M \to N$ be injective with $f(x y) = f(x) f(y)$ for all $x, y$. If $N$ is a semigroup, then $M$ is a semigroup, and if $N$ is commutative, then $M$ is commutative. If, in addition, $M$ and $N$ have zeros with $f(0) = 0$, and $N$ is a semigroup with zero, then $M$ is a semigroup with zero.

*Proof.* For $x, y, z \in M$, $f((x y) z) = f(x) f(y) f(z) = f(x (y z))$ by associativity in $N$, so $(x y) z = x (y z)$ because $f$ is injective. The same argument with $f(x y) = f(x) f(y) = f(y) f(x) = f(y x)$ gives commutativity. Finally $f(0 \cdot x) = 0 \cdot f(x) = 0 = f(0)$, so $0 \cdot x = 0$, and in the same way $x \cdot 0 = 0$. $\square$

The library has this lemma in the form of constructions such as `Function.Injective.semigroupWithZero` and `Function.Injective.commSemigroup`, and applies them to the coercion, which is injective by `Subtype.coe_injective`.

**Corollary (The intervals without 1).** Let $R$ be an ordered semiring with $0 \ne 1$. Then $[0, 1)$ is a semigroup with zero, and it is commutative if $R$ is commutative. If $R$ is a commutative strict ordered semiring, then $(0, 1)$ is a commutative semigroup.

*Proof.* Since $0 \le 1$ and $0 \ne 1$, $0 < 1$, so $0 \in [0, 1)$. By the proposition, $[0, 1)$ and $(0, 1)$ are closed under the product, and the coercion keeps the product and the zero by definition. The lemma applies with $N = R$, which is a semigroup with zero. $\square$

The hypothesis $0 \ne 1$ is necessary: if $0 = 1$, then $[0, 1)$ is empty and has no zero.

::: mathlib
`Set.Ico.instSemigroupWithZero` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The instance needs `[Semiring R] [PartialOrder R] [IsOrderedRing R]` and `[NeZero (1 : R)]`, which is the hypothesis $0 \ne 1$. The underlying semigroup is `Set.Ico.instSemigroup`, and `Set.Ico.coe_mul` states that the product is computed in $R$.

<?decl Set.Ico.instSemigroupWithZero?>
:::

::: mathlib
`Set.Ico.instCommSemigroup` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The commutative form needs `[CommSemiring R]` and an ordered ring structure, but not $0 \ne 1$, because a commutative semigroup has no zero.

<?decl Set.Ico.instCommSemigroup?>
:::

::: mathlib
`Set.Ioo.instCommSemigroup` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The open interval needs the strict form `[IsStrictOrderedRing R]`, because the proof that $0 < x y$ uses that a product of positive elements is positive.

<?decl Set.Ioo.instCommSemigroup?>
:::

**Proposition (Cancellation in the intervals with 0).** Let $R$ be an ordered semiring that is cancellative away from zero. Then $[0, 1]$ is cancellative away from zero, and if $0 \ne 1$, so is $[0, 1)$.

*Proof.* Let $a, b, c$ be in the interval, with $a \ne 0$ and $a b = a c$. The coercion is injective and sends $0$ to $0$, so the value of $a$ in $R$ is not $0$. The coercion keeps products, so $a b = a c$ holds in $R$. Cancellation in $R$ gives $b = c$ in $R$, so $b = c$ in the interval, because the coercion is injective. The right cancellation is the same argument. $\square$

::: mathlib
`Set.Icc.instIsCancelMulZero` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The instance needs `[IsCancelMulZero R]`. It is built from the one-sided instances `Set.Icc.instIsLeftCancelMulZero` and `Set.Icc.instIsRightCancelMulZero`, which use `Function.Injective.isLeftCancelMulZero` and its right form.

<?decl Set.Icc.instIsCancelMulZero?>
:::

::: mathlib
`Set.Ico.instIsCancelMulZero` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The same instance for $[0, 1)$, with the additional hypothesis `[NeZero (1 : R)]` that puts $0$ in the interval.

<?decl Set.Ico.instIsCancelMulZero?>
:::

**Proposition (Cancellation in the intervals without 0).** Let $R$ be a strict ordered semiring that is cancellative away from zero. Then $(0, 1]$ and $(0, 1)$ are cancellative, with no condition on the element that is cancelled.

*Proof.* Let $a, b, c$ be in the interval with $a b = a c$. Then $0 < a$ in $R$, so $a \ne 0$ in $R$. The equation $a b = a c$ holds in $R$, and cancellation in $R$ gives $b = c$. The right cancellation is the same. $\square$

::: mathlib
`Set.Ioo.instIsCancelMul` · `Mathlib.Algebra.Order.Interval.Set.Instances`

The instance needs `[IsStrictOrderedRing R]` and `[IsCancelMulZero R]`. Its proof applies `mul_left_cancel₀` in $R$ to the fact that the element is positive. For $(0, 1]$ the same law, together with the identity $1$, gives the cancellative monoid of Section 3.

<?decl Set.Ioo.instIsCancelMul?>
:::

**Proposition (No identity in the open interval).** Let $R$ be a strict ordered semiring. For $x, y \in (0, 1)$, $x y < x$ and $x y < y$. In particular, no element $e$ of $(0, 1)$ satisfies $e e = e$, so $(0, 1)$ has no identity element and is not a monoid.

*Proof.* Since $0 < x$ and $y < 1$, the strict monotonicity gives $x y < x \cdot 1 = x$. In the same way $x y < 1 \cdot y = y$. If $e$ were an identity of $(0, 1)$, then $e e = e$, but the first part gives $e e < e$. $\square$

The same argument shows that the only element $e$ of $(0, 1]$ with $e e = e$ is $1$. So the interval $(0, 1]$ has exactly one idempotent element.

### Examples

**Example (The integers).** In $\mathbb{Z}$, the four intervals are $[0, 1] = \{0, 1\}$, $[0, 1) = \{0\}$, $(0, 1] = \{1\}$ and $(0, 1) = \emptyset$. The monoid with zero $\{0, 1\}$ has the multiplication of the truth values: $x y = 1$ exactly when $x = 1$ and $y = 1$. The semigroup with zero $\{0\}$ has the identity $0$, so a particular interval $[0, 1)$ can be a monoid, but the library gives no identity in general, because $1 \notin [0, 1)$. The proposition about the open interval is true for $\mathbb{Z}$ with no element to test.

**Example (The real numbers).** In $\mathbb{R}$, the interval $[0, 1]$ contains the probabilities, and the product of two probabilities is the probability that two independent events both occur. The cancellation in $[0, 1]$ needs $a \ne 0$: $0 \cdot \tfrac{1}{2} = 0 \cdot \tfrac{1}{3}$. In $(0, 1)$ no condition is needed: $\tfrac{1}{2} b = \tfrac{1}{2} c$ gives $b = c$. The powers $x, x^2, x^3, \dots$ of an element $x \in (0, 1)$ decrease strictly, by the last proposition, so $(0, 1)$ has no least element.

**Example (A semiring with zero divisors).** Let $R = \mathbb{Z} \times \mathbb{Z}$, with the componentwise operations and the componentwise order. Then $R$ is an ordered semiring, but it is not strict: $(1, 0) > (0, 0)$ and $(0, 1) > (0, 0)$, while $(1, 0) (0, 1) = (0, 0)$. The interval $[0, 1]$ of $R$ is $\{0, 1\} \times \{0, 1\}$, a monoid with zero with four elements. It is not cancellative away from zero: $(1, 0) (1, 0) = (1, 0) (1, 1)$, but $(1, 0) \ne (1, 1)$. The interval $(0, 1]$ of $R$ contains $(1, 0)$ and $(0, 1)$ but not their product, so it is not closed under multiplication. This example shows that the hypotheses of the propositions are necessary.

### The library around it

The coercions are bundled as maps of the structures: `Set.Icc.coeMonoidWithZeroHom` for $[0, 1]$, `Set.Ico.coeMulHom` for $[0, 1)$, `Set.Ioc.coeMonoidHom` for $(0, 1]$ and `Set.Ioo.coeMulHom` for $(0, 1)$. The lemmas `Set.Ico.coe_lt_one`, `Set.Ioo.pos` and `Set.Ioo.lt_one` give the bounds of an element as inequalities in $R$. The order of each interval is compatible with the product, by instances such as `Set.Ico.instMulLeftMono` and the strict form `Set.Ioo.instMulLeftStrictMono`.

The one-sided cancellation laws have their own instances, for example `Set.Ico.instIsLeftCancelMulZero` and `Set.Ioc.instIsCancelMul`. In an ordered ring, `Set.Ioo.mem_iff_one_sub_mem` and `Set.Ioo.one_sub_mem` state that $t \mapsto 1 - t$ maps $(0, 1)$ onto itself, and `Set.Icc.one_sub_mem` is the closed form. The volume on topology uses the interval $[0, 1]$ of $\mathbb{R}$ as the unit interval of paths and homotopies, with these instances for its product.

- `Set.Ico.instSemigroupWithZero`: the interval $[0, 1)$ is a semigroup with zero.
- `Set.Ico.instCommSemigroup`: the interval $[0, 1)$ of a commutative ordered semiring is a commutative semigroup.
- `Set.Ioo.instCommSemigroup`: the interval $(0, 1)$ of a commutative strict ordered semiring is a commutative semigroup.
- `Set.Icc.instIsCancelMulZero`: cancellation away from zero passes from $R$ to $[0, 1]$.
- `Set.Ico.instIsCancelMulZero`: cancellation away from zero passes from $R$ to $[0, 1)$.
- `Set.Ioo.instIsCancelMul`: the interval $(0, 1)$ is cancellative.

### Exercises

1. (A) In $\mathbb{Q}$, compute the product of $\tfrac{1}{2}$ and $\tfrac{2}{3}$ and check that it is less than each factor, as the proposition about the open interval states.
2. (B) Let $R$ be a semiring with $0 = 1$. Show that $R$ has one element, and that $[0, 1)$ and $(0, 1)$ are empty.
3. (B) Let $R$ be a strict ordered semiring. Show that the only elements $e$ of $[0, 1]$ with $e e = e$ are $0$ and $1$. Find four such elements in the interval $[0, 1]$ of $\mathbb{Z} \times \mathbb{Z}$.
4. (B) Let $R$ be a strict ordered semiring and let $x \in (0, 1)$. Show that $x^{n + 1} < x^n$ for each $n \ge 1$, and deduce that $(0, 1)$ is empty or infinite.
5. (B) Let $R$ be an ordered ring. Show that $t \mapsto 1 - t$ maps $[0, 1)$ onto $(0, 1]$. Show by an example in $\mathbb{R}$ that this map does not keep products.
6. (B) Prove the lemma about the transfer along an injective map for the identity element: if $N$ is a monoid, $1 \in M$ and $f(1) = 1$, then $M$ is a monoid. Use it to give a proof that $(0, 1]$ is a monoid in a strict ordered semiring.
7. (C) Let $R$ be an ordered semiring that is cancellative away from zero. Show that the set of nonzero elements of $[0, 1]$ is closed under multiplication, and that it is the interval $(0, 1]$. Explain why the example of $\mathbb{Z} \times \mathbb{Z}$ does not contradict this.

### Notes and history

The interval $[0, 1]$ of $\mathbb{R}$ with its product is a basic object of probability and of many-valued logic. In many-valued logic, a commutative and monotone multiplication on $[0, 1]$ with the identity $1$ is a t-norm, and the product of real numbers is one of the standard t-norms, together with the minimum. The cancellation law of the product t-norm on $(0, 1]$ is the property that separates it from the minimum, for which $\min(a, b) = \min(a, c)$ does not give $b = c$.

The library keeps the four intervals as subtypes of $R$ and puts each structure on them by transfer along the coercion. So a new structure on $R$ gives the corresponding structure on the intervals with a short proof, and the lemmas about products in the intervals reduce to lemmas in $R$ by the coercion lemmas.

### Reference

<?reference?>
