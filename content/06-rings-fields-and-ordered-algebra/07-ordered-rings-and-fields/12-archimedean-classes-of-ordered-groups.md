---
title: Archimedean classes of ordered groups
kind: theory
modules:
  - Mathlib.Algebra.Order.Archimedean.Class
  - Mathlib.Algebra.Order.AbsoluteValue.Basic
explains:
  E3: [ArchimedeanClass]
  E2: [MulArchimedeanClass, ArchimedeanClass.closedBallAddSubgroup, ArchimedeanClass.ballAddSubgroup, MulArchimedeanClass.closedBallSubgroup, MulArchimedeanClass.ballSubgroup, ArchimedeanClass.mk_eq_mk_of_archimedean, ArchimedeanClass.archimedean_of_mk_eq_mk, MulArchimedeanClass.mk_eq_mk_of_mulArchimedean, MulArchimedeanClass.mulArchimedean_of_mk_eq_mk, ArchimedeanClass.orderHom, MulArchimedeanClass.orderHom, AbsoluteValue.toMonoidWithZeroHom]
  E1: auto
lower:
  MulArchimedeanClass: "the multiplicative form of the main definition, with the same theory"
  ArchimedeanClass.closedBallAddSubgroup: "a direct consequence of the ultrametric inequality for classes"
  ArchimedeanClass.ballAddSubgroup: "a direct consequence of the ultrametric inequality for classes"
  MulArchimedeanClass.closedBallSubgroup: "the multiplicative form of a direct consequence of the ultrametric inequality"
  MulArchimedeanClass.ballSubgroup: "the multiplicative form of a direct consequence of the ultrametric inequality"
  ArchimedeanClass.mk_eq_mk_of_archimedean: "one direction of a short characterization of archimedean groups"
  ArchimedeanClass.archimedean_of_mk_eq_mk: "one direction of a short characterization of archimedean groups"
  MulArchimedeanClass.mk_eq_mk_of_mulArchimedean: "the multiplicative form of one direction of a short characterization"
  MulArchimedeanClass.mulArchimedean_of_mk_eq_mk: "the multiplicative form of one direction of a short characterization"
  ArchimedeanClass.orderHom: "the functoriality of the classes, a routine construction"
  MulArchimedeanClass.orderHom: "the multiplicative form of the functoriality of the classes"
  AbsoluteValue.toMonoidWithZeroHom: "a repackaging of the axioms of an absolute value"
families: []
requires: [V06.C01, V06.C03, V04, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Archimedean classes of ordered groups

### Overview

Section 3 calls an ordered group archimedean when no element is infinitely large compared with a positive element. Many ordered groups are not archimedean. In the field $\mathbb{R}(x)$ of Section 2, the element $x$ is larger than every multiple of $1$. The archimedean classes measure this. Two elements are in the same class when each is bounded by a multiple of the other. The classes form a linear order, and the class of a sum is at least the smaller of the two classes. This is the ultrametric inequality, and it makes the sets of elements of large class into subgroups.

This section defines the classes and proves their first properties: the order, the ultrametric inequality, the subgroups, the characterization of the archimedean groups as the groups with one class of nonzero elements, and the map of classes that a monotone homomorphism gives. The same theory holds for groups that are written with a multiplication. Section 8 uses the classes of an ordered field for valuations and standard parts, and it gives the library without proofs. The section ends with a short result on absolute values, the other measure of size in this chapter.

In this section $M$ is a linearly ordered additive commutative group. For $a \in M$ put $|a| = \max(a, -a)$, and for $n \in \mathbb{N}$ write $n a$ for the sum of $n$ copies of $a$. The facts $|a| \ge 0$, $|-a| = |a|$, $|a + b| \le |a| + |b|$, and $n x \le n y$ for $x \le y$ are proved in Volume 5.

### Definitions

**Definition (Archimedean class).** Two elements $a, b \in M$ are *archimedean equivalent* if there are $m, n \in \mathbb{N}$ with $|a| \le m |b|$ and $|b| \le n |a|$. The *archimedean class* $\operatorname{mk} a$ of $a$ is its equivalence class. On the set of classes, put $\operatorname{mk} a \le \operatorname{mk} b$ if there is $n \in \mathbb{N}$ with $|b| \le n |a|$.

The motivation is to forget the finite factors and to keep only the order of magnitude. The order is the reverse of the order of the sizes: a large element has a small class, and $\operatorname{mk} 0$ is the largest class. The first theorem below shows that the relation is an equivalence relation and that the order is a linear order with a top element $\top = \operatorname{mk} 0$.

::: mathlib
`ArchimedeanClass` · `Mathlib.Algebra.Order.Archimedean.Class`

`ArchimedeanClass M` is the type of classes, for `[AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]`. The class of `a` is `ArchimedeanClass.mk a`, and `ArchimedeanClass.mk_le_mk` gives the order: `mk a ≤ mk b ↔ ∃ n, |b| ≤ n • |a|`.

<?decl ArchimedeanClass?>
:::

**Definition (Multiplicative archimedean class).** Let $G$ be a linearly ordered commutative group, written with a multiplication. Two elements $a, b \in G$ are equivalent if $\max(a, a^{-1}) \le \max(b, b^{-1})^m$ and $\max(b, b^{-1}) \le \max(a, a^{-1})^n$ for some $m, n \in \mathbb{N}$. The classes are ordered by $\operatorname{mk} a \le \operatorname{mk} b$ if $\max(b, b^{-1}) \le \max(a, a^{-1})^n$ for some $n$.

This is the same definition in another notation: $1$ replaces $0$, $a^{-1}$ replaces $-a$ and $a^n$ replaces $n a$. Each result of this section has a multiplicative form with the same proof.

::: mathlib
`MulArchimedeanClass` · `Mathlib.Algebra.Order.Archimedean.Class`

The type of classes of a `CommGroup` with a linear order and `IsOrderedMonoid`. Mathlib develops the multiplicative form first, and `to_additive` generates `ArchimedeanClass` and the additive lemmas from it.

<?decl MulArchimedeanClass?>
:::

**Definition (Balls of classes).** For a class $c$, the *closed ball* of $c$ is the set of $a \in M$ with $c \le \operatorname{mk} a$, and the *ball* of $c$ is the set of $a \in M$ with $c < \operatorname{mk} a$.

The closed ball of $\operatorname{mk} b$ is the set of the elements that are at most of the size of $b$, up to a finite factor. The ball of $\operatorname{mk} b$ is the set of the elements that are infinitely small compared with $b$.

::: mathlib
`ArchimedeanClass.closedBallAddSubgroup` · `Mathlib.Algebra.Order.Archimedean.Class`

The closed ball of `c` as an `AddSubgroup M`. Membership is `ArchimedeanClass.mem_closedBallAddSubgroup_iff : a ∈ c.closedBallAddSubgroup ↔ c ≤ mk a`.

<?decl ArchimedeanClass.closedBallAddSubgroup?>
:::

::: mathlib
`ArchimedeanClass.ballAddSubgroup` · `Mathlib.Algebra.Order.Archimedean.Class`

The ball of `c` as an `AddSubgroup M`. The lemma `ArchimedeanClass.mem_ballAddSubgroup_iff` needs `c ≠ ⊤`. For `c = ⊤` the set is empty, and Mathlib takes the zero subgroup.

<?decl ArchimedeanClass.ballAddSubgroup?>
:::

::: mathlib
`MulArchimedeanClass.closedBallSubgroup` · `Mathlib.Algebra.Order.Archimedean.Class`

The multiplicative form: the closed ball of a class as a `Subgroup`.

<?decl MulArchimedeanClass.closedBallSubgroup?>
:::

::: mathlib
`MulArchimedeanClass.ballSubgroup` · `Mathlib.Algebra.Order.Archimedean.Class`

The multiplicative form: the ball of a class as a `Subgroup`, with the same convention at `⊤`.

<?decl MulArchimedeanClass.ballSubgroup?>
:::

### Theorems and proofs

**Theorem (The order of the classes).** Let $M$ be a linearly ordered additive commutative group.

1. Archimedean equivalence is an equivalence relation on $M$.
2. The relation $\operatorname{mk} a \le \operatorname{mk} b$ does not depend on the choice of $a$ and $b$ in their classes, and it is a linear order on the classes.
3. $\operatorname{mk} a \le \operatorname{mk} 0$ for each $a$, and $\operatorname{mk} a = \operatorname{mk} 0$ only for $a = 0$.
4. $\operatorname{mk}(-a) = \operatorname{mk} a$.

*Proof.* (1) The relation is reflexive with $m = n = 1$, and it is symmetric by its form. If $|a| \le m |b|$ and $|b| \le m' |c|$, then $|a| \le m (m' |c|) = (m m') |c|$, since $x \mapsto m x$ is monotone. The same argument in the other direction gives transitivity.

(2) Suppose that $a$ is equivalent to $a'$, that $b$ is equivalent to $b'$, and that $|b| \le n |a|$. Choose $k$ and $j$ with $|a| \le k |a'|$ and $|b'| \le j |b|$. Then $|b'| \le j n k |a'|$. So the relation depends only on the classes. It is reflexive and transitive by the argument of (1). If $\operatorname{mk} a \le \operatorname{mk} b$ and $\operatorname{mk} b \le \operatorname{mk} a$, then the two inequalities of the definition hold, so $\operatorname{mk} a = \operatorname{mk} b$. The order is total: $M$ is linearly ordered, so $|a| \le 1 \cdot |b|$ or $|b| \le 1 \cdot |a|$, and this gives $\operatorname{mk} b \le \operatorname{mk} a$ or $\operatorname{mk} a \le \operatorname{mk} b$.

(3) The inequality $|0| = 0 \le 1 \cdot |a|$ gives $\operatorname{mk} a \le \operatorname{mk} 0$. If $\operatorname{mk} 0 \le \operatorname{mk} a$, then $|a| \le n \cdot 0 = 0$ for some $n$, so $a = 0$.

(4) This follows from $|-a| = |a|$. $\square$

**Theorem (Ultrametric inequality).** For all $a, b \in M$, $\min(\operatorname{mk} a, \operatorname{mk} b) \le \operatorname{mk}(a + b)$.

*Proof.* The statement is symmetric in $a$ and $b$, so suppose that $\operatorname{mk} a \le \operatorname{mk} b$. Then $|b| \le n |a|$ for some $n$. The triangle inequality gives $|a + b| \le |a| + |b| \le (n + 1)|a|$. So $\operatorname{mk} a \le \operatorname{mk}(a + b)$, and $\operatorname{mk} a$ is the minimum. $\square$

**Proposition (Balls are subgroups).** For each class $c$, the closed ball of $c$ is a subgroup of $M$. For each class $c \ne \top$, the ball of $c$ is a subgroup of $M$. Both are convex: if $|x| \le |y|$ and $y$ is in the set, then $x$ is in the set.

*Proof.* By part (3) of the first theorem, $\operatorname{mk} 0 = \top$, and $c \le \top$, with $c < \top$ when $c \ne \top$. So $0$ is in both sets. Part (4) gives closure under $a \mapsto -a$. If $c \le \operatorname{mk} a$ and $c \le \operatorname{mk} b$, then the ultrametric inequality gives $c \le \min(\operatorname{mk} a, \operatorname{mk} b) \le \operatorname{mk}(a + b)$, and the same argument works with $<$. For convexity, $|x| \le 1 \cdot |y|$ gives $\operatorname{mk} y \le \operatorname{mk} x$. $\square$

For $c = \top$ the ball is empty, since no class is larger than $\top$. So the hypothesis $c \neq \top$ is necessary.

**Proposition (Archimedean groups have one class).** The group $M$ is archimedean if and only if all nonzero elements of $M$ have the same class.

*Proof.* Suppose that $M$ is archimedean, and let $a, b \ne 0$. Then $|a| > 0$ and $|b| > 0$. The archimedean property gives $n$ with $|b| \le n |a|$ and $m$ with $|a| \le m |b|$, so $\operatorname{mk} a = \operatorname{mk} b$. Conversely, suppose that all nonzero elements have the same class, and let $x \in M$ and $y > 0$. If $x \le 0$, then $x \le 0 \cdot y$. Otherwise $x \ne 0$ and $\operatorname{mk} y \le \operatorname{mk} x$, so $x \le |x| \le n |y| = n y$ for some $n$. $\square$

::: mathlib
`ArchimedeanClass.mk_eq_mk_of_archimedean` · `Mathlib.Algebra.Order.Archimedean.Class`

The first direction: with `[Archimedean M]`, `a ≠ 0 → b ≠ 0 → mk a = mk b`.

<?decl ArchimedeanClass.mk_eq_mk_of_archimedean?>
:::

::: mathlib
`ArchimedeanClass.archimedean_of_mk_eq_mk` · `Mathlib.Algebra.Order.Archimedean.Class`

The converse: if all nonzero elements have the same class, then `Archimedean M`.

<?decl ArchimedeanClass.archimedean_of_mk_eq_mk?>
:::

::: mathlib
`MulArchimedeanClass.mk_eq_mk_of_mulArchimedean` · `Mathlib.Algebra.Order.Archimedean.Class`

The multiplicative form of the first direction, with `[MulArchimedean M]` and the hypotheses `a ≠ 1` and `b ≠ 1`.

<?decl MulArchimedeanClass.mk_eq_mk_of_mulArchimedean?>
:::

::: mathlib
`MulArchimedeanClass.mulArchimedean_of_mk_eq_mk` · `Mathlib.Algebra.Order.Archimedean.Class`

The multiplicative form of the converse: it concludes `MulArchimedean M`.

<?decl MulArchimedeanClass.mulArchimedean_of_mk_eq_mk?>
:::

**Proposition (Classes and monotone homomorphisms).** Let $f : M \to N$ be a monotone homomorphism of linearly ordered additive commutative groups. Then $\operatorname{mk} a \mapsto \operatorname{mk} f(a)$ is a well defined monotone map from the classes of $M$ to the classes of $N$.

*Proof.* A monotone map of linear orders keeps the maximum, so $f(|a|) = \max(f(a), f(-a)) = |f(a)|$. If $|b| \le n |a|$, then $|f(b)| = f(|b|) \le f(n |a|) = n |f(a)|$. So $\operatorname{mk} a \le \operatorname{mk} b$ gives $\operatorname{mk} f(a) \le \operatorname{mk} f(b)$. Apply this in both directions: equivalent elements have equivalent images, so the map is well defined, and it is monotone. $\square$

::: mathlib
`ArchimedeanClass.orderHom` · `Mathlib.Algebra.Order.Archimedean.Class`

The map of classes of `f : M →+o N`, as a monotone map `ArchimedeanClass M →o ArchimedeanClass N`. Its value is `ArchimedeanClass.orderHom_mk`, and `ArchimedeanClass.orderHom_injective` says that it is injective when `f` is injective.

<?decl ArchimedeanClass.orderHom?>
:::

::: mathlib
`MulArchimedeanClass.orderHom` · `Mathlib.Algebra.Order.Archimedean.Class`

The multiplicative form, for `f : M →*o N`.

<?decl MulArchimedeanClass.orderHom?>
:::

The classes measure size by an order. An absolute value of Section 9 measures size by values in a ring, and its axioms make it a homomorphism.

**Proposition (An absolute value is multiplicative).** Let $v : R \to S$ be an absolute value, where $R$ is a nontrivial semiring and $S$ is an ordered semiring that is a domain. Then $v(0) = 0$, $v(1) = 1$ and $v(a b) = v(a) v(b)$, so $v$ is a homomorphism of monoids with zero.

*Proof.* The axioms of Section 9 give $v(0) = 0$ and $v(a b) = v(a) v(b)$. Then $v(1) \cdot 1 = v(1 \cdot 1) = v(1) \cdot v(1)$. Since $1 \ne 0$ in $R$, $v(1) \ne 0$. A domain has the cancellation law, so $v(1) = 1$. $\square$

::: mathlib
`AbsoluteValue.toMonoidWithZeroHom` · `Mathlib.Algebra.Order.AbsoluteValue.Basic`

The absolute value as a map `R →*₀ S`, with `[IsDomain S]` and `[Nontrivial R]`. The lemma `AbsoluteValue.coe_toMonoidWithZeroHom` says that it is the same function.

<?decl AbsoluteValue.toMonoidWithZeroHom?>
:::

### Examples

**Example (Archimedean groups).** The groups $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$ are archimedean by Section 3. So they have exactly two classes: $\top = \operatorname{mk} 0$ and the class of all nonzero elements. For instance $\operatorname{mk} 2 = \operatorname{mk}(-1/3)$ in $\mathbb{R}$, since $|2| \le 6 \cdot |-1/3|$ and $|-1/3| \le 1 \cdot |2|$.

**Example (The lexicographic plane).** Order $\mathbb{Z} \times \mathbb{Z}$ lexicographically: $(a, b) < (a', b')$ if $a < a'$, or if $a = a'$ and $b < b'$. This is a linearly ordered group. For each $n$, $n (0, 1) = (0, n) < (1, 0)$. So $|(1, 0)| \le n |(0, 1)|$ holds for no $n$, and $\operatorname{mk}(1, 0) < \operatorname{mk}(0, 1)$. Each $(a, b)$ with $a \ne 0$ is equivalent to $(1, 0)$, since $|(a, b)| \le (|a| + 1)(1, 0)$ and $(1, 0) \le 2 |(a, b)|$. Each $(0, b)$ with $b \ne 0$ is equivalent to $(0, 1)$. So there are three classes, $\operatorname{mk}(1, 0) < \operatorname{mk}(0, 1) < \top$. The group is not archimedean, as the proposition on archimedean groups predicts. The closed ball of $\operatorname{mk}(0, 1)$ is the convex subgroup $\{0\} \times \mathbb{Z}$, and it is also the ball of $\operatorname{mk}(1, 0)$.

**Example (The field $\mathbb{R}(x)$).** Order $\mathbb{R}(x)$ as in Section 2, so that $x > n$ for each $n$. For $k \in \mathbb{Z}$ the element $x^k$ is positive, and $x^{k+1} - n x^k = x^k (x - n) > 0$ for each $n$. So $\operatorname{mk} x^{k+1} < \operatorname{mk} x^k$, and the additive group of $\mathbb{R}(x)$ has infinitely many classes. The class of $1$ is the class of the nonzero reals, the elements of smaller class are infinite, and the elements of larger class are infinitesimal.

**Example (A multiplicative group).** Let $G$ be the group of positive reals under multiplication. For $a \ne 1$, the number $\max(a, a^{-1})$ is larger than $1$, so its powers are unbounded by the archimedean property of $\mathbb{R}$ and Bernoulli's inequality. So all elements other than $1$ have one multiplicative class, and $G$ is archimedean in the multiplicative sense. For instance $\operatorname{mk} 2 = \operatorname{mk}(1/3)$, since $3 \le 2^2$ and $2 \le 3^1$.

**Counterexample (The ball of the top class).** The ball of $\top$ is the set of $a$ with $\top < \operatorname{mk} a$. It is empty, so it is not a subgroup. In $\mathbb{Z} \times \mathbb{Z}$ the ball of $\operatorname{mk}(0, 1)$ is $\{0\}$, and the ball of $\top$ is empty.

### The library around it

Mathlib proves each result for `MulArchimedeanClass` and generates the additive form with `to_additive`. The basic lemmas are `ArchimedeanClass.mk_le_mk`, `ArchimedeanClass.mk_lt_mk`, `ArchimedeanClass.mk_zero`, `ArchimedeanClass.mk_eq_top_iff`, `ArchimedeanClass.mk_neg` and `ArchimedeanClass.mk_abs`. The ultrametric inequality is `ArchimedeanClass.min_le_mk_add`, and `ArchimedeanClass.mk_add_eq_mk_right` is the case of different classes. The type `FiniteArchimedeanClass M` removes the class $\top$.

The balls are special cases of `ArchimedeanClass.addSubgroup`, which takes an upper set of classes and returns the elements whose class is in it. The ball is the case of the upper set of the classes above $c$, and `ArchimedeanClass.ballAddSubgroup_antitone` says that a larger class gives a smaller ball. Section 8 continues with the rings: the class of a product is the sum of the classes, the class map is a valuation, and the finite elements of an ordered field have a standard part.

**Common errors of a learner.**

- The order of the classes is the reverse of the order of the sizes. Check the direction of `ArchimedeanClass.mk_le_mk` before using it.
- The lemma on the ball needs `c ≠ ⊤`, and the closed ball needs no hypothesis.

### Exercises

1. (A) Show that $\operatorname{mk} 5 = \operatorname{mk}(-1/100)$ in $\mathbb{R}$. In $\mathbb{Z} \times \mathbb{Z}$ with the lexicographic order, put the classes of $(0, 3)$, $(-2, 7)$ and $(0, 0)$ in order.
2. (A) In $\mathbb{R}(x)$, show that $\operatorname{mk}(x^2 + 1) = \operatorname{mk}(x^2)$ and that $\operatorname{mk}(x^2) < \operatorname{mk} x$.
3. (B) Show that $\operatorname{mk} b < \operatorname{mk} a$ gives $\operatorname{mk}(a + b) = \operatorname{mk} b$. Hint: write $b = (a + b) - a$ and use the ultrametric inequality.
4. (B) In $\mathbb{R}(x)$, show that the closed ball of $\operatorname{mk} 1$ is the set of the elements $f$ with $|f| \le n$ for some $n$, and that the ball of $\operatorname{mk} 1$ is the set of the infinitesimal elements. Show that both are closed under multiplication.
5. (B) Let $f : M \to N$ be an injective monotone homomorphism. Show that the map of classes of $f$ is injective.
6. (B) Let $v : R \to S$ be an absolute value as in the last proposition. Show that $v(a^n) = v(a)^n$ for each $n \in \mathbb{N}$.
7. (C) Suppose that $M$ has finitely many classes. Show that each convex subgroup of $M$ is the closed ball of some class. Hint: show that the classes of the elements of a convex subgroup form an upper set.

### Notes and history

The archimedean classes are the base of Hahn's embedding theorem, which embeds each linearly ordered abelian group in a group of real functions on the set of its classes, with a lexicographic order. For an ordered field the classes give the natural valuation of the field, and Section 8 describes it. The convex subgroups of a linearly ordered group form a chain, and the balls of this section are examples of them.

### Reference

<?reference?>
