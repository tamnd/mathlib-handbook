---
title: Lexicographic sums, adjoined points, order types and circular intervals
kind: theory
modules:
  - Mathlib.Order.Sum.Order
  - Mathlib.Order.TypeTags
  - Mathlib.Order.Types.Defs
  - Mathlib.Order.Preorder.Finsupp
  - Mathlib.Order.Circular
explains:
  E2: [Sum.Lex.LE, Sum.Lex.LT, WithBot, WithTop, OrderType, Finsupp.orderEmbeddingToFun, Set.cIcc, Set.cIoo]
  E1: auto
lower:
  Sum.Lex.LE: "the order relation of the lexicographic sum, the data behind Sum.Lex.preorder and Sum.Lex.linearOrder"
  Sum.Lex.LT: "the strict relation of the lexicographic sum, which agrees with the strict order of Sum.Lex.LE"
  WithBot: "the option type under a name that carries an order, the type behind WithBot.coe_le_coe and WithBot.orderIsoPUnitSumLex"
  WithTop: "the dual of WithBot, the type behind WithTop.coe_lt_top and WithTop.lt_top_iff_ne_top"
  OrderType: "the linear orders up to OrderIso, compared by OrderType.type_le_type_iff; the well-ordered case is Ordinal, which carries the E3 treatment in the volume on set theory"
  Finsupp.orderEmbeddingToFun: "the coercion of finitely supported functions as an OrderEmbedding, a bundled form of Finsupp.coe_le_coe"
  Set.cIcc: "the closed arc of a circular preorder, defined by Btw.btw, with Set.mem_cIcc and Set.compl_cIcc"
  Set.cIoo: "the open arc of a circular preorder, defined by SBtw.sbtw, the complement of Set.cIcc by Set.compl_cIcc"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lexicographic sums, adjoined points, order types and circular intervals

### Overview

Sections 11, 12 and 13 of this chapter list the library for some standard constructions of orders. This section gives the definitions behind that library and proves their first properties. It treats five constructions. The lexicographic sum $\alpha \oplus_\ell \beta$ puts a copy of $\beta$ above a copy of $\alpha$. The types `WithBot α` and `WithTop α` add one new point at the bottom or at the top. The type `OrderType` collects the linear orders up to isomorphism, so that the lexicographic sum becomes an addition. The finitely supported functions carry the pointwise order of functions. Last, a circular order replaces the relation $\le$ by a relation on three points, and its intervals are the arcs of a circle.

### Definitions

**Definition (Lexicographic sum).** Let $\alpha$ and $\beta$ be types with relations $\le$. The lexicographic sum $\alpha \oplus_\ell \beta$ is the disjoint sum of $\alpha$ and $\beta$ with this relation: $\mathrm{inl}(a) \le \mathrm{inl}(a')$ if $a \le a'$, $\mathrm{inr}(b) \le \mathrm{inr}(b')$ if $b \le b'$, $\mathrm{inl}(a) \le \mathrm{inr}(b)$ for all $a$ and $b$, and $\mathrm{inr}(b) \le \mathrm{inl}(a)$ never. The strict relation $<$ on $\alpha \oplus_\ell \beta$ is defined in the same way from the strict relations of $\alpha$ and $\beta$.

::: mathlib
`Sum.Lex.LE` · `Mathlib.Order.Sum.Order`

The type `α ⊕ₗ β` is the synonym `Lex (α ⊕ β)`, and `toLex` and `ofLex` pass between the two types. The instance `Sum.Lex.LE` is the relation `Sum.Lex (· ≤ ·) (· ≤ ·)`, so `Sum.Lex.toLex_le_toLex` holds by definition. The instance `Sum.Lex.LT` is `Sum.Lex (· < ·) (· < ·)`, and it is a separate instance: the proposition below shows that it agrees with the strict order of `≤`.

<?decl Sum.Lex.LE?>
:::

The default order on `α ⊕ β`, without the synonym, is the disjoint sum, in which a left element and a right element are never comparable. The synonym `Lex` is the device that gives the same type a second order.

**Definition (Adjoining a least or a greatest element).** Let $\alpha$ be a type with a relation $\le$. The type $\alpha$ with a bottom adjoined is the set $\{\bot\} \cup \alpha$, for a new point $\bot$, with the relation $\bot \le x$ for each $x$, $a \le \bot$ never for $a \in \alpha$, and the relation of $\alpha$ between two old points. Dually, $\alpha$ with a top adjoined has a new point $\top$ above each element.

::: mathlib
`WithBot` · `Mathlib.Order.TypeTags`

The type `WithBot α` is defined as the option type of `α`. The new point $\bot$ is the empty option, and an old element $a$ enters as `(a : WithBot α)` by the coercion `WithBot.some`. The recursor `WithBot.recBotCoe` is the default for the tactics induction and cases, with one case for $\bot$ and one for a coerced element. The dual type `WithTop α` has the same definition, with $\top$ for the empty option.

<?decl WithBot?>
:::

The two types are equal as types, and only their names differ. The order is attached to the names: `WithBot.coe_le_coe` and `WithBot.bot_lt_coe` describe the order on `WithBot α`, and `WithTop.coe_lt_top` and `WithTop.lt_top_iff_ne_top` describe the order on `WithTop α`. The degree of a polynomial takes values in `WithBot ℕ`, with $\bot$ for the zero polynomial, and the extended natural numbers are `WithTop ℕ`.

**Definition (Order type).** Two linear orders have the same order type if they are isomorphic. The order type of a linear order $\alpha$, written $\mathrm{type}(\alpha)$, is its class for this relation. The order types of a universe form a type.

::: mathlib
`OrderType` · `Mathlib.Order.Types.Defs`

The type `OrderType.{u}` is the quotient of the linear orders in `Type u` by the setoid `OrderType.instSetoid`, which relates two orders when an `OrderIso` exists between them. The order type of a linear order `α` is `OrderType.type α`, and `OrderType.type_eq_type` states that two types are equal exactly when the orders are isomorphic.

<?decl OrderType?>
:::

The order types are a coarse invariant. The order type of $\{0, \dots, n - 1\}$ is the natural number $n$, the order type of $\mathbb{N}$ is $\omega$, and two finite linear orders have the same type exactly when they have the same number of elements. The order types of the well-orders are the ordinals, the type `Ordinal` of the volume on set theory.

**Definition (Finitely supported functions as functions).** Let $\iota$ be a type and let $M$ be a type with a zero and a relation $\le$. The finitely supported functions $\iota \to_0 M$ carry the pointwise relation: $f \le g$ if $f(i) \le g(i)$ for each $i \in \iota$. The coercion of $f$ to the function $i \mapsto f(i)$ is the map from $\iota \to_0 M$ to $\iota \to M$.

In Mathlib this map is `Finsupp.orderEmbeddingToFun : (ι →₀ M) ↪o (ι → M)`, with `Finsupp.orderEmbeddingToFun_apply` to evaluate it. The proposition below shows that it is an order embedding, and for a finite $\iota$ the bundled isomorphism is `Finsupp.orderIsoFunOnFinite`.

**Definition (Circular preorder and its intervals).** A circular preorder on $\alpha$ is a relation $\mathrm{btw}(a, b, c)$ on three points, read "$b$ lies between $a$ and $c$", that is reflexive, $\mathrm{btw}(a, a, a)$, and cyclic, $\mathrm{btw}(a, b, c)$ implies $\mathrm{btw}(b, c, a)$, together with a strict form $\mathrm{sbtw}(a, b, c)$, which means $\mathrm{btw}(a, b, c)$ and not $\mathrm{btw}(c, b, a)$, and one more axiom of transitivity for $\mathrm{sbtw}$. A circular order is also antisymmetric, $\mathrm{btw}(a, b, c)$ and $\mathrm{btw}(c, b, a)$ imply that two of the three points are equal, and total, $\mathrm{btw}(a, b, c)$ or $\mathrm{btw}(c, b, a)$. For $a, b \in \alpha$, the closed arc is $\{x : \mathrm{btw}(a, x, b)\}$ and the open arc is $\{x : \mathrm{sbtw}(a, x, b)\}$.

::: mathlib
`Set.cIcc` · `Mathlib.Order.Circular`

For `[CircularPreorder α]`, the closed arc is `Set.cIcc a b = {x | btw a x b}` and the open arc is `Set.cIoo a b = {x | sbtw a x b}`, with `Set.mem_cIcc` and `Set.mem_cIoo` to unfold them. The relations are `Btw.btw` and `SBtw.sbtw`, and the classes are `CircularPreorder` and `CircularOrder`.

<?decl Set.cIcc?>
:::

Think of the points $0, 1, \dots, 11$ on the face of a clock. The arc from $a$ to $b$ goes from $a$ to $b$ in the direction of the hands. So the arc from $10$ to $2$ is $\{10, 11, 0, 1, 2\}$, and the arc from $2$ to $10$ is $\{2, 3, \dots, 10\}$. A circle has no "$a < b$", since each point is reached from each other point in the direction of the hands, but the arcs make sense.

### Theorems and proofs

**Proposition (The lexicographic sum keeps the order axioms).** If $\alpha$ and $\beta$ are preorders, then $\alpha \oplus_\ell \beta$ is a preorder. The same holds for partial orders and for linear orders.

*Proof.* Reflexivity holds in each part. For transitivity, let $x \le y \le z$. If $x$ is a right element, then $y$ and $z$ are right elements, since no right element is below a left element, and transitivity in $\beta$ applies. If $z$ is a left element, then dually $x$ and $y$ are left elements, and transitivity in $\alpha$ applies. In the other case $x$ is a left element and $z$ is a right element, and $x \le z$ by definition. For antisymmetry, $x \le y$ and $y \le x$ exclude the case of one left and one right element, so $x$ and $y$ lie in the same part, and antisymmetry of that part applies. For totality, two elements in the same part are comparable in that part, and a left and a right element are comparable by definition. $\square$

In Mathlib the three instances are `Sum.Lex.preorder`, `Sum.Lex.partialOrder` and `Sum.Lex.linearOrder`.

**Proposition (The two relations agree).** Let $\alpha$ and $\beta$ be preorders. For $x, y \in \alpha \oplus_\ell \beta$, $x < y$ exactly when $x \le y$ and not $y \le x$.

*Proof.* There are four cases. If $x = \mathrm{inl}(a)$ and $y = \mathrm{inl}(a')$, both sides say $a < a'$, because $\alpha$ is a preorder. The case of two right elements is the same. If $x$ is a left element and $y$ is a right element, then $x < y$ and $x \le y$ hold by definition, and $y \le x$ does not. If $x$ is a right element and $y$ is a left element, then $x < y$ and $x \le y$ are both false. $\square$

This is the check that the preorder instance needs: Mathlib defines `Sum.Lex.LT` apart from `Sum.Lex.LE`, and the field `lt_iff_le_not_ge` of `Sum.Lex.preorder` is this proposition.

**Proposition (Adjoining a point is a lexicographic sum).** Let $\alpha$ have a relation $\le$ and let $1$ be a type with one point. Then $\alpha$ with a bottom adjoined is isomorphic to $1 \oplus_\ell \alpha$, and $\alpha$ with a top adjoined is isomorphic to $\alpha \oplus_\ell 1$.

*Proof.* Send $\bot$ to the left point and each $a \in \alpha$ to $\mathrm{inr}(a)$. This is a bijection. Both orders put the new point below each other point, and both compare two old points by the order of $\alpha$. So the bijection and its inverse keep $\le$. The case of the top is dual. $\square$

In Mathlib these are `WithBot.orderIsoPUnitSumLex` and `WithTop.orderIsoSumLexPUnit`.

**Proposition (Adjoining a bottom keeps well-foundedness).** Let $\alpha$ be a preorder. Then $\alpha$ with a bottom adjoined is well-founded for $<$ exactly when $\alpha$ is.

*Proof.* Recall from Section 3 that a relation is well-founded exactly when each nonempty set has a minimal element. Assume that $\alpha$ is well-founded, and let $S$ be a nonempty set of the new type. If $\bot \in S$, then $\bot$ is minimal in $S$, since nothing is below $\bot$. Otherwise $S$ is the image of a nonempty set $T \subseteq \alpha$, and a minimal element of $T$ is minimal in $S$, because the coercion keeps and reflects $<$. Conversely, if $T \subseteq \alpha$ is nonempty, then its image has a minimal element, which is not $\bot$ and is the image of a minimal element of $T$. $\square$

In Mathlib the direction from $\alpha$ is the instance `WithBot.instWellFoundedLT`, and `WithTop.instWellFoundedLT` gives the same for a top. For a top the proof changes in one place: the new point $\top$ is minimal in $S$ only when $S = \{\top\}$, and otherwise $S$ contains old points and a minimal old point is minimal in $S$.

**Proposition (Order types of sums).** Let $\alpha \simeq_o \alpha'$ and $\beta \simeq_o \beta'$ be isomorphisms of linear orders. Then $\alpha \oplus_\ell \beta \simeq_o \alpha' \oplus_\ell \beta'$. So the sum $\mathrm{type}(\alpha) + \mathrm{type}(\beta) = \mathrm{type}(\alpha \oplus_\ell \beta)$ is well defined on order types.

*Proof.* Let $e : \alpha \to \alpha'$ and $f : \beta \to \beta'$ be the isomorphisms. Send $\mathrm{inl}(a)$ to $\mathrm{inl}(e(a))$ and $\mathrm{inr}(b)$ to $\mathrm{inr}(f(b))$. This is a bijection, with the inverse made from $e^{-1}$ and $f^{-1}$. It keeps the part of each element, so it keeps the relation between a left and a right element. Between two elements of the same part it keeps $\le$, since $e$ and $f$ do. The inverse has the same properties. $\square$

The sum of order types is `OrderType.type_lex_sum` in Section 12. The proposition is the reason why the definition of `OrderType` as a quotient gives an addition: an operation on a quotient needs exactly such a check of compatibility.

**Proposition (Finitely supported functions embed into functions).** The map $\iota \to_0 M \to (\iota \to M)$ is an order embedding: it is injective, and $f \le g$ exactly when $f(i) \le g(i)$ for each $i$. If $\iota$ is finite, it is an order isomorphism.

*Proof.* A finitely supported function is determined by its values, so the map is injective. The order on $\iota \to_0 M$ is pointwise by definition, and so is the order on $\iota \to M$, so the map keeps and reflects $\le$. If $\iota$ is finite, each function $\iota \to M$ has finite support, so the map is surjective. $\square$

The key lemmas are `Finsupp.le_def`, `Finsupp.coe_le_coe` and `Pi.le_def`.

**Proposition (Arcs of a circular order).** Let $\alpha$ be a circular order and $a, b \in \alpha$. Then $a$ and $b$ lie in the closed arc from $a$ to $b$, and the complement of the closed arc from $a$ to $b$ is the open arc from $b$ to $a$.

*Proof.* By totality, $\mathrm{btw}(a, a, b)$ or $\mathrm{btw}(b, a, a)$, and the second gives the first by the cyclic axiom. So $a$ is in the closed arc. In the same way $\mathrm{btw}(a, b, b)$ or $\mathrm{btw}(b, b, a)$, and two cyclic steps turn the second into the first. For the complement, $\mathrm{sbtw}(b, x, a)$ means $\mathrm{btw}(b, x, a)$ and not $\mathrm{btw}(a, x, b)$. By totality, not $\mathrm{btw}(a, x, b)$ implies $\mathrm{btw}(b, x, a)$. So $\mathrm{sbtw}(b, x, a)$ holds exactly when $\mathrm{btw}(a, x, b)$ fails, which is the claim. $\square$

In Mathlib these are `Set.left_mem_cIcc`, `Set.right_mem_cIcc` and `Set.compl_cIcc`, with the step `sbtw_iff_not_btw`, and `Set.compl_cIoo` is the form for the open arc.

**Proposition (Arcs of a linear order).** A linear order is a circular order with $\mathrm{btw}(a, b, c)$ when $a \le b \le c$, $b \le c \le a$ or $c \le a \le b$. For this circular order, the closed arc from $a$ to $b$ is the interval $[a, b]$ if $a < b$, the whole type if $a = b$, and the union of $\{x : x \le b\}$ and $\{x : a \le x\}$ if $b < a$.

*Proof.* The point $x$ is in the closed arc exactly when $a \le x \le b$, or $x \le b \le a$, or $b \le a \le x$. If $a < b$, the second and the third conditions fail, since $b \le a$ is false. If $a = b$, the second condition holds for $x \le a$ and the third for $a \le x$, so each $x$ is in the arc. If $b < a$, the first condition fails, and the other two give the union. $\square$

In Mathlib the circular order of a linear order is `LinearOrder.toCircularOrder`, with the rule `btw_iff`, and `Int.btw_iff` gives the same rule for `ℤ`.

### Examples

**Example (The integers as a lexicographic sum).** Let $\mathbb{N}^{\mathrm{op}}$ be the dual of $\mathbb{N}$. The map that sends $\mathrm{inl}(n)$ to $-n - 1$ and $\mathrm{inr}(n)$ to $n$ is an isomorphism $\mathbb{N}^{\mathrm{op}} \oplus_\ell \mathbb{N} \simeq_o \mathbb{Z}$. The left part goes to the negative integers in reversed order, and the right part goes to the natural numbers. So $\mathrm{type}(\mathbb{Z}) = \mathrm{type}(\mathbb{N}^{\mathrm{op}}) + \omega$.

**Example (A point at the bottom can disappear).** Adjoin a bottom to $\mathbb{N}$, and then a second bottom. The result is isomorphic to $\mathbb{N}$, by the map that sends the lower new point to $0$, the upper new point to $1$, and $n$ to $n + 2$. In contrast, $\mathbb{Z}$ with a bottom adjoined is not isomorphic to $\mathbb{Z}$, because it has a least element and $\mathbb{Z}$ has none. So whether a new point changes the order type depends on the order.

**Example (The disjoint sum and the lexicographic sum).** Let $\alpha = \beta = \{0, 1\}$ with the usual order. In the disjoint sum, the four elements form two chains of two elements, and $\mathrm{inl}(1)$ and $\mathrm{inr}(0)$ are not comparable. In the lexicographic sum, the four elements form one chain $\mathrm{inl}(0) < \mathrm{inl}(1) < \mathrm{inr}(0) < \mathrm{inr}(1)$, of order type $4$.

**Example (Exponents of monomials).** A monomial $x_0^{f(0)} x_1^{f(1)} \cdots$ in the variables $x_0, x_1, \dots$ is given by its exponent function $f : \mathbb{N} \to_0 \mathbb{N}$. The pointwise order says that $f \le g$ exactly when the monomial of $f$ divides the monomial of $g$. The embedding into all functions $\mathbb{N} \to \mathbb{N}$ is not surjective, since the constant function $1$ has infinite support.

**Example (Arcs on a clock).** With the order $0 < 1 < \cdots < 11$, the proposition on arcs of a linear order gives the closed arc from $10$ to $2$ as $\{x : x \le 2\} \cup \{x : 10 \le x\} = \{0, 1, 2, 10, 11\}$. Its complement is the open arc from $2$ to $10$, the set $\{3, \dots, 9\}$. The closed arc from $2$ to $2$ is the whole clock.

### The library around it

- `Sum.Lex.LT`: the strict relation `Sum.Lex (· < ·) (· < ·)` on `α ⊕ₗ β`, with `Sum.Lex.toLex_lt_toLex` and `Sum.Lex.lt_def`.
- `Sum.Lex.inl_le_inl_iff`, `Sum.Lex.inr_le_inr_iff`, `Sum.Lex.inl_le_inr` and `Sum.Lex.not_inr_le_inl`: the four cases of the order, with the strict forms `Sum.Lex.inl_lt_inl_iff`, `Sum.Lex.inr_lt_inr_iff`, `Sum.Lex.inl_lt_inr` and `Sum.Lex.not_inr_lt_inl`.
- `Sum.inlₗ` and `Sum.inrₗ`: the two inclusions into `α ⊕ₗ β`, and `Sum.Lex.inl_strictMono` says that the first is strictly monotone.
- `WithTop`: the dual of `WithBot`, the option type with the new point `⊤` and the coercion `WithTop.some`.
- `WithBot.coe_strictMono` and `WithBot.coe_lt_coe`: the coercion keeps and reflects `<`.
- `WithBot.unbot`: the inverse of the coercion on the elements other than `⊥`.
- `OrderType.type` and `OrderType.inductionOn`: the order type of a linear order, and the induction principle that reduces a statement on all order types to a statement on linear orders.
- `Finsupp.orderIsoFunOnFinite`: the isomorphism `(ι →₀ M) ≃o (ι → M)` for a finite `ι`.
- `Set.cIoo`: the open arc `{x | sbtw a x b}`, with `Set.mem_cIoo`.
- `sbtw_iff_btw_not_btw` and `btw_cyclic`: the definition of the strict relation and the cyclic rule in both directions.
- `Fin.btw_iff`: the circular order of `Fin n`, from its linear order.

### Exercises

1. (A) List the closed arcs from $3$ to $1$ and from $1$ to $3$ on a clock with the points $0, 1, \dots, 5$, and check that each one is the complement of an open arc.
2. (A) Show that the lexicographic sum $\alpha \oplus_\ell \beta$ of two nonempty orders has a greatest element exactly when $\beta$ has one.
3. (B) Show that $\mathbb{N} \oplus_\ell \mathbb{N}^{\mathrm{op}}$ is not isomorphic to $\mathbb{Z}$. *Hint:* in $\mathbb{Z}$, each element has finitely many elements between it and any other element.
4. (B) Show that $\alpha$ with a top adjoined is well-founded for $<$ when $\alpha$ is, and that $\mathbb{Z}$ with a bottom adjoined is not well-founded.
5. (B) Show that in a circular order, $\mathrm{btw}(a, b, c)$ implies $\mathrm{btw}(c, a, b)$, and that the closed arc from $a$ to $b$ and the closed arc from $b$ to $a$ cover $\alpha$ and meet in $\{a, b\}$ when $a \ne b$.
6. (C) Let $\alpha$ be a circular order and $p \in \alpha$. For $x, y \in \alpha$, put $x <_p y$ if $x = p \ne y$ or $\mathrm{sbtw}(p, x, y)$. Show that $<_p$ is a strict linear order with least element $p$, and that the circular order that the proposition on linear orders makes from it is the circular order of $\alpha$. *Hint:* use the transitivity axiom of $\mathrm{sbtw}$ and totality.

### Notes and history

Order types of linear orders and their sum and product are the subject of the theory of ordered sets of Cantor and Hausdorff. The ordinals are the order types of the well-orders, and Mathlib treats them separately, with `Ordinal`, because their order is a well-order. A theorem of Laver says that the countable linear orders, compared by embeddings, form a well-quasi-order in the sense of Section 18 of this chapter. The circular orders model the order of points on a circle and the cyclic order of $\mathbb{Z}/n\mathbb{Z}$.

### Reference

<?reference?>
