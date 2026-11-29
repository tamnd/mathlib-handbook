---
title: The construction of the localization
kind: theory
modules:
  - Mathlib.GroupTheory.MonoidLocalization.Basic
explains:
  E3: [Localization]
  E1: auto
families: []
requires: [V05.C01, V05.C03, V05.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The construction of the localization

### Overview

The rational numbers are fractions $a/s$ of integers with $s \ne 0$, and $a/s = b/t$ when $a t = b s$. The same construction works in each commutative monoid $M$ for the denominators in a submonoid $S$. If $M$ is not cancellative, the equality of fractions needs an extra factor from $S$, or the relation is not transitive. This section constructs the localization $S^{-1}M$ from pairs, proves that the relation is a congruence, proves that the map $x \mapsto x/1$ sends $S$ to units and that each element is a fraction, and proves the universal property. Examples give $\mathbb{Q}$, the integers as a Grothendieck group, and a localization that identifies elements of $M$.

Section 1 of this chapter describes the library of localization maps and of the type `Localization S`. This section gives the proofs of the facts that make `Localization S` a localization. Submonoids come from Chapter 3, and congruences and quotients by a congruence come from Chapter 5.

In this section $M$ is a commutative monoid, written multiplicatively, and $S$ is a submonoid of $M$.

### Definitions

**Definition (The relation of fractions).** On the set $M \times S$ of pairs, define $(a, s) \sim (b, t)$ if there is $u \in S$ with $u t a = u s b$.

**Definition (Localization).** The localization $S^{-1}M$ is the set of classes of $\sim$. The class of $(a, s)$ is written $a/s$. Lemma 2 below gives it the product $(a/s)(b/t) = (a b)/(s t)$, with the identity $1/1$.

::: mathlib
`Localization` · `Mathlib.GroupTheory.MonoidLocalization.Basic`

`Localization S` is the type of classes `Localization.mk a s` for `a : M` and `s : S`, with a `CommMonoid` instance. It is an abbreviation of the Ore localization `OreLocalization S M`, and `Localization.mk_eq_mk_iff` with `Localization.r_iff_exists` gives the relation of this section.

<?decl Localization?>
:::

The first properties follow from the definition. For $s \in S$, $s/s = 1/1$, since $1 \cdot 1 \cdot s = 1 \cdot s \cdot 1$. More generally $(a c)/(s c) = a/s$ for $c \in S$. In a cancellative monoid, $(a, s) \sim (b, t)$ if and only if $t a = s b$, since the factor $u$ can be cancelled. This is the relation of ordinary fractions, and `Localization.mk_eq_mk_iff'` states it for an `IsCancelMul` monoid. If $S$ contains a zero element $z$ of $M$, that is, $z x = z$ for all $x$, then all pairs are equivalent with $u = z$, and $S^{-1}M$ has one element.

The library first defines the relation `Localization.r S` as the smallest congruence on $M \times S$ that relates $(1, 1)$ to $(s, s)$ for each $s \in S$. The explicit relation of this section is `Localization.r' S`, and `Localization.r_eq_r'` says that the two relations are equal. So the library gets the monoid structure from the quotient of Chapter 5, and the explicit form is a theorem.

### Theorems and proofs

**Lemma 1 (Equivalence).** The relation $\sim$ is an equivalence relation on $M \times S$.

*Proof.* The relation is reflexive with $u = 1$, and it is symmetric since the condition $u t a = u s b$ is symmetric in the two pairs. For transitivity, let $(a, s) \sim (b, t)$ with $u t a = u s b$, and $(b, t) \sim (c, r)$ with $v r b = v t c$, where $u, v \in S$. Put $w = u v t \in S$. Then
$$w r a = v r (u t a) = v r (u s b) = u s (v r b) = u s (v t c) = w s c,$$
with commutativity in each step. So $(a, s) \sim (c, r)$. $\square$

The factor $t$ in $w$ is the reason for the factor $u$ in the definition. Without $u$, the two equations give $r t a = r s b = s t c$, and the factor $t$ can only be removed if $t$ is cancellable.

**Lemma 2 (Congruence).** If $(a, s) \sim (a', s')$ and $(b, t) \sim (b', t')$, then $(a b, s t) \sim (a' b', s' t')$. So the product $(a/s)(b/t) = (a b)/(s t)$ is well defined, and $S^{-1}M$ is a commutative monoid with identity $1/1$.

*Proof.* It is sufficient to change one factor at a time, since $\sim$ is transitive. Let $u s' a = u s a'$ with $u \in S$. Then
$$u (s' t)(a b) = t b (u s' a) = t b (u s a') = u (s t)(a' b).$$
So $(a b, s t) \sim (a' b, s' t)$. The product is commutative, so the same argument changes the second factor. The associativity, the commutativity and the identity law hold for pairs, by the same laws in $M$ and $S$, so they hold for the classes. $\square$

The map `Localization.mkHom` is the homomorphism $M \times S \to S^{-1}M$ that sends a pair to its class, and the lemmas `Localization.mk_mul` and `Localization.mk_one` are the two claims of Lemma 2.

**Theorem 1 (The canonical map).** Let $i \colon M \to S^{-1}M$ be the map $i(x) = x/1$. Then:

1. $i$ is a monoid homomorphism;
2. for each $s \in S$, $i(s)$ is a unit with inverse $1/s$;
3. each element of $S^{-1}M$ is $i(a)\,i(s)^{-1}$ for some $a \in M$ and $s \in S$;
4. $i(x) = i(y)$ if and only if $u x = u y$ for some $u \in S$.

*Proof.* For 1, $i(x) i(y) = (x y)/(1 \cdot 1) = i(x y)$ by Lemma 2, and $i(1) = 1/1$. For 2, $i(s)(1/s) = s/s = 1/1$. For 3, $a/s = (a/1)(1/s) = i(a)\,i(s)^{-1}$ by Lemma 2 and part 2. For 4, $(x, 1) \sim (y, 1)$ means $u \cdot 1 \cdot x = u \cdot 1 \cdot y$ for some $u \in S$. $\square$

The three properties 2, 3 and 4 are the three conditions of a localization map in Section 1. So $i$ is a localization map at $S$, and the library calls it `Localization.monoidOf S`. Part 4 shows that $i$ is injective if and only if each element of $S$ is cancellable, which Section 1 proves for all localization maps.

**Theorem 2 (Universal property).** Let $P$ be a commutative monoid and let $g \colon M \to P$ be a monoid homomorphism such that $g(s)$ is a unit for each $s \in S$. Then there is exactly one monoid homomorphism $h \colon S^{-1}M \to P$ with $h \circ i = g$. It is $h(a/s) = g(a)\,g(s)^{-1}$.

::: mathlib
`Submonoid.LocalizationMap.lift` · `Mathlib.GroupTheory.MonoidLocalization.Maps`

For a localization map `f` and a proof `hg` that `g` sends `S` to units, `f.lift hg` is the homomorphism of the theorem. For `Localization S`, take `f = Localization.monoidOf S`. The equations are `Submonoid.LocalizationMap.lift_eq` and `Submonoid.LocalizationMap.lift_unique`.

<?decl Submonoid.LocalizationMap.lift?>
:::

*Proof.* First, $h$ is well defined. Let $(a, s) \sim (b, t)$ with $u t a = u s b$. Then $g(u) g(t) g(a) = g(u) g(s) g(b)$. The element $g(u)$ is a unit, so $g(t) g(a) = g(s) g(b)$. Multiply by the unit $g(s)^{-1} g(t)^{-1}$ to get $g(a) g(s)^{-1} = g(b) g(t)^{-1}$. Next, $h$ is a homomorphism:
$$h\big((a b)/(s t)\big) = g(a b)\,g(s t)^{-1} = g(a) g(s)^{-1} \cdot g(b) g(t)^{-1},$$
since $P$ is commutative, and $h(1/1) = 1$. Also $h(i(x)) = g(x) g(1)^{-1} = g(x)$. For the uniqueness, let $h'$ be a homomorphism with $h' \circ i = g$. By part 2 of Theorem 1, $h'(1/s) = h'(i(s)^{-1}) = g(s)^{-1}$, since a homomorphism sends the inverse of a unit to the inverse of its image. By part 3, $h'(a/s) = h'(i(a))\,h'(1/s) = g(a) g(s)^{-1} = h(a/s)$. $\square$

In the library, a function out of `Localization S` is built with `Localization.liftOn`, which takes a function on pairs and a proof that it respects the relation, as in the first step of the proof. The universal property makes the localization unique up to a unique isomorphism, and `Localization.mulEquivOfQuotient` is the isomorphism from `Localization S` to the target of any other localization map.

### Examples

**Example (The rational numbers).** Let $M = (\mathbb{Z}, \cdot)$ and let $S$ be the nonzero integers, a submonoid since a product of nonzero integers is nonzero. The monoid $M$ is not cancellative, since $0 \cdot 1 = 0 \cdot 2$, but each element of $S$ is cancellable. So $(a, s) \sim (b, t)$ if and only if $t a = s b$, and $S^{-1}M$ is the multiplicative monoid of $\mathbb{Q}$. The map $i$ is injective by part 4 of Theorem 1. For instance $6/4 = 3/2$, since $2 \cdot 6 = 4 \cdot 3$. In Lean the denominators are elements of `S`, with their proofs of membership, and `Localization.mk_eq_mk_iff'` reduces the equation of the two classes to `2 * 6 = 4 * 3` in $\mathbb{Z}$.

**Example (The integers from the natural numbers).** Let $M = (\mathbb{N}, +)$ and $S = M$, written additively. A fraction is a formal difference $a - s$, and $(a, s) \sim (b, t)$ if and only if $t + a = s + b$, since addition in $\mathbb{N}$ is cancellative. The localization is $(\mathbb{Z}, +)$, with $(a, s) \mapsto a - s$. Each element of $S^{-1}M$ is a unit, so the localization at $S = M$ is a group, the Grothendieck group of $M$. The additive version of the type is `AddLocalization`.

**Example (A localization that identifies elements).** Let $M = (\mathbb{Z}/6, \cdot)$ and let $S = \{1, 3\}$. This is a submonoid, since $3 \cdot 3 = 9 = 3$ in $\mathbb{Z}/6$. By part 4 of Theorem 1, $i(x) = i(y)$ if and only if $x = y$ or $3 x = 3 y$. The element $3 x$ is $0$ for even $x$ and $3$ for odd $x$, so $i(x) = i(y)$ if and only if $x \equiv y \pmod 2$. Each fraction $a/3$ is equal to $a/1$, since $3 \cdot 1 \cdot a = 3 \cdot 3 \cdot a$. So $i$ is surjective, and $S^{-1}M$ is the monoid $(\mathbb{Z}/2, \cdot)$ with two elements. The element $3$ becomes $1$, since $3$ is odd. In this example the factor $u$ is necessary: $(3, 1) \sim (1, 1)$ with $u = 3$, but $1 \cdot 3 \ne 1 \cdot 1$.

### The library around it

The type `Localization S` is defined in `Mathlib.GroupTheory.MonoidLocalization.Basic`. Its elements are `Localization.mk a s`, and proofs about them start with `Localization.induction_on`. The relations are `Localization.r S` and `Localization.r' S`, with `Localization.r_eq_r'`, `Localization.r_iff_exists` and `Localization.mk_eq_mk_iff` for the explicit form. The rules for the operations are `Localization.mk_mul`, `Localization.mk_one`, `Localization.mk_pow` and `Localization.mk_self`.

The canonical map `Localization.monoidOf S` is a term of `Submonoid.LocalizationMap S (Localization S)`, and `Localization.mk_eq_monoidOf_mk'` connects `Localization.mk` with the fractions `Submonoid.LocalizationMap.mk'` of a general localization map. So the theorems of Section 1, such as `Submonoid.LocalizationMap.eq` and `Submonoid.LocalizationMap.lift`, apply to the concrete type. Section 2 treats the localization `Localization.Away x` at the powers of one element and the Ore localization `OreLocalization` of a noncommutative monoid, of which `Localization S` is a special case.

### Exercises

1. (A) Let each element of $S$ be a unit of $M$. Show that $i \colon M \to S^{-1}M$ is an isomorphism, by Theorem 1 and the universal property for $g = \mathrm{id}_M$.
2. (A) In the localization of $(\mathbb{Z}, \cdot)$ at the nonzero integers, decide whether $10/(-4) = (-5)/2$ and whether $0/3 = 0/7$. State the first equation in Lean with `Localization.mk`.
3. (B) Let $M = (\mathbb{N}, \cdot)$ and let $S$ be the powers of $2$. Show that $i$ is injective, and that $a/2^j$ is in the image of $i$ if and only if $2^j \mid a$.
4. (B) Let $M = (\mathbb{Z}/12, \cdot)$ and let $S = \{1, 4\}$. Check that $S$ is a submonoid, and describe $S^{-1}M$ as in the third example.
5. (B) Show that the universal property determines $S^{-1}M$: if $j \colon M \to N$ also satisfies the conclusion of Theorem 2, then there is a unique isomorphism $\varphi \colon S^{-1}M \to N$ with $\varphi \circ i = j$. Compare with `Localization.mulEquivOfQuotient`.
6. (C) Let $T = \{x \in M \mid x y \in S \text{ for some } y \in M\}$, the saturation of $S$. Show that $T$ is a submonoid that contains $S$, that $i(x)$ is a unit of $S^{-1}M$ for each $x \in T$, and that the natural map $S^{-1}M \to T^{-1}M$ is an isomorphism.

### Notes and history

The construction of fractions from a ring without zero divisors is the construction of the field of fractions. The general form with the extra factor from $S$ is needed for rings with zero divisors, and it is the form of commutative algebra: the localization of a commutative ring at a submonoid is the localization of its multiplicative monoid, with the addition $a/s + b/t = (a t + b s)/(s t)$. Mathlib builds the monoid case first and the ring case on it, in the ring theory library. Mathlib also defines `Localization S` as a special case of the Ore localization, so that the commutative and the noncommutative constructions share one set of definitions.

### Reference

<?reference?>
