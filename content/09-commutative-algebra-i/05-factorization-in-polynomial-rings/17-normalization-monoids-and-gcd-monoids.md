---
title: Normalization monoids and gcd monoids
kind: theory
modules:
  - Mathlib.Algebra.GCDMonoid.Basic
explains:
  E3: [NormalizationMonoid, GCDMonoid]
  E2: [StrongNormalizationMonoid, NormalizedGCDMonoid, StrongNormalizedGCDMonoid, IsGCDMonoid, gcdMonoidOfGCD, gcdMonoidOfLCM, gcdMonoidOfExistsGCD, gcdMonoidOfExistsLCM, normalizedGCDMonoidOfGCD, normalizedGCDMonoidOfLCM, normalizedGCDMonoidOfExistsGCD, normalizedGCDMonoidOfExistsLCM]
  E1: auto
lower:
  StrongNormalizationMonoid: "the variant of the E3 class NormalizationMonoid in which normalize is multiplicative"
  NormalizedGCDMonoid: "the combination of the two E3 classes NormalizationMonoid and GCDMonoid with normalized gcd and lcm"
  StrongNormalizedGCDMonoid: "the variant of NormalizedGCDMonoid built on StrongNormalizationMonoid"
  IsGCDMonoid: "the Prop form of the E3 class GCDMonoid, which only says that a gcd monoid structure exists"
  gcdMonoidOfGCD: "a constructor of the E3 class GCDMonoid from a gcd function alone"
  gcdMonoidOfLCM: "a constructor of the E3 class GCDMonoid from an lcm function alone, dual to gcdMonoidOfGCD"
  gcdMonoidOfExistsGCD: "a constructor of the E3 class GCDMonoid from the existence of a gcd for each pair, by choice"
  gcdMonoidOfExistsLCM: "a constructor of the E3 class GCDMonoid from the existence of an lcm for each pair, by choice"
  normalizedGCDMonoidOfGCD: "the normalized form of the constructor gcdMonoidOfGCD"
  normalizedGCDMonoidOfLCM: "the normalized form of the constructor gcdMonoidOfLCM"
  normalizedGCDMonoidOfExistsGCD: "the normalized form of the constructor gcdMonoidOfExistsGCD"
  normalizedGCDMonoidOfExistsLCM: "the normalized form of the constructor gcdMonoidOfExistsLCM"
families: []
requires: [V06.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Normalization monoids and gcd monoids

### Overview

In $\mathbb{Z}$ the two numbers $2$ and $-2$ are both greatest common divisors of $4$ and $6$. A greatest common divisor is unique only up to a unit, so a function $\gcd$ must choose one element in each class of associates. In $\mathbb{Z}$ the usual choice is the nonnegative element, and in $k[X]$ it is the monic polynomial. Mathlib puts this choice in a separate class, the normalization monoid. The class gives a unit $\operatorname{normUnit}(x)$ for each $x$, and $\operatorname{normalize}(x) = x \cdot \operatorname{normUnit}(x)$ is the chosen element of the class of $x$.

Section 13 defined gcd monoids and proved Bezout's identity. This section proves the first properties of a normalization, shows that the lcm of a gcd monoid is a least common multiple, and explains how the library builds a gcd monoid from less data. Section 4 describes the rest of the library: the gcd of a finite family and the extended Euclidean algorithm.

### Definitions

Let $\alpha$ be a commutative monoid with zero, and write $\alpha^\times$ for its group of units. Recall that $a$ and $b$ are associated, $a \sim b$, if $b = a u$ for a unit $u$.

**Definition (Normalization monoid).** A normalization on $\alpha$ is a function $\operatorname{normUnit} : \alpha \to \alpha^\times$ with

1. $\operatorname{normUnit}(0) = 1$ and $\operatorname{normUnit}(1) = 1$;
2. $\operatorname{normUnit}(a u) = u^{-1} \operatorname{normUnit}(a)$ for each $a \ne 0$ and each unit $u$.

The normalization of $x$ is $\operatorname{normalize}(x) = x \cdot \operatorname{normUnit}(x)$. An element $x$ is normalized if $\operatorname{normalize}(x) = x$.

Condition 2 says that two associated elements have the same normalization: $\operatorname{normalize}(a u) = a u u^{-1} \operatorname{normUnit}(a) = \operatorname{normalize}(a)$. So a normalization is a choice of one element in each class of associates, and the theorem below makes this exact. The condition $\operatorname{normUnit}(1) = 1$ makes $1$ the chosen element of the class of units.

::: mathlib
`NormalizationMonoid` · `Mathlib.Algebra.GCDMonoid.Basic`

`NormalizationMonoid α` is a class over `MonoidWithZero α` with the field `normUnit : α → αˣ` and the axioms `normUnit_zero`, `normUnit_one` and `normUnit_mul_units`. The map `normalize` is a plain function, unfolded by `normalize_apply`; only for a `StrongNormalizationMonoid` does the library give the homomorphism `normalizeHom`. A cancellative monoid with zero always has a normalization, by choice.

<?decl NormalizationMonoid?>
:::

**Definition (Strong normalization monoid).** A normalization is strong if $\operatorname{normUnit}(a b) = \operatorname{normUnit}(a) \operatorname{normUnit}(b)$ for $a, b \ne 0$ and $\operatorname{normUnit}(u) = u^{-1}$ for each unit $u$. Then $\operatorname{normalize}(a b) = \operatorname{normalize}(a) \operatorname{normalize}(b)$ for all $a, b$, so $\operatorname{normalize}$ is a homomorphism of monoids with zero. The library calls this class `StrongNormalizationMonoid`, the lemma `normalize_mul` gives the product rule, and `normalizeHom` is the homomorphism.

**Definition (Gcd monoid).** A gcd monoid is a cancellative commutative monoid with zero $\alpha$ with two functions $\gcd, \operatorname{lcm} : \alpha \times \alpha \to \alpha$ such that for all $a, b, c$:

1. $\gcd(a, b) \mid a$ and $\gcd(a, b) \mid b$;
2. if $c \mid a$ and $c \mid b$, then $c \mid \gcd(a, b)$;
3. $\gcd(a, b) \operatorname{lcm}(a, b) \sim a b$;
4. $\operatorname{lcm}(0, a) = \operatorname{lcm}(a, 0) = 0$.

Conditions 1 and 2 say that $\gcd(a, b)$ is a greatest common divisor. The function $\operatorname{lcm}$ only has the weak conditions 3 and 4, and the first theorem below shows that it is a least common multiple. Section 13 treats the two functions `GCDMonoid.gcd` and `GCDMonoid.lcm`. A gcd domain is a domain with a gcd monoid structure.

::: mathlib
`GCDMonoid` · `Mathlib.Algebra.GCDMonoid.Basic`

`GCDMonoid α` is a class over `CommMonoidWithZero α` that extends `IsCancelMulZero α`, with the fields `gcd`, `lcm`, `gcd_dvd_left`, `gcd_dvd_right`, `dvd_gcd`, `gcd_mul_lcm`, `lcm_zero_left` and `lcm_zero_right`. Condition 3 is an association, not an equality, so the gcd and the lcm are only fixed up to a unit. The class is data: two gcd monoid structures on the same type can differ.

<?decl GCDMonoid?>
:::

**Definition (Normalized gcd monoid).** A normalized gcd monoid is a gcd monoid with a normalization such that $\operatorname{normalize}(\gcd(a, b)) = \gcd(a, b)$ and $\operatorname{normalize}(\operatorname{lcm}(a, b)) = \operatorname{lcm}(a, b)$ for all $a, b$. If the normalization is strong, it is a strong normalized gcd monoid. The library calls these classes `NormalizedGCDMonoid` and `StrongNormalizedGCDMonoid`. In a normalized gcd monoid the gcd is a function of the two classes of associates, so the identities $\gcd(a, b) = \gcd(b, a)$ and $\gcd(\gcd(a, b), c) = \gcd(a, \gcd(b, c))$ are equalities (`gcd_comm`, `gcd_assoc`).

**Definition (The predicate of gcd monoids).** The proposition `IsGCDMonoid α` says that some gcd monoid structure on $\alpha$ exists. It holds the structure only as a proof, so two proofs are equal, and a theorem can assume it without a choice of the gcd function.

### Theorems and proofs

#### Normalizations

**Theorem (Normal forms).** Let $\alpha$ be a commutative monoid with zero with a normalization, and let $a, b, x \in \alpha$.

1. $x \sim \operatorname{normalize}(x)$, and $\operatorname{normalize}(\operatorname{normalize}(x)) = \operatorname{normalize}(x)$.
2. $\operatorname{normalize}(a) = \operatorname{normalize}(b)$ if and only if $a \sim b$.
3. $\operatorname{normalize}(x) = 0$ if and only if $x = 0$.
4. $\operatorname{normalize}(x) = 1$ if and only if $x$ is a unit.
5. Each class of associates contains exactly one normalized element.

*Proof.* (1) The element $\operatorname{normalize}(x) = x \operatorname{normUnit}(x)$ is $x$ times a unit, so $x \sim \operatorname{normalize}(x)$. For the second claim, if $x = 0$ both sides are $0$. If $x \ne 0$, put $u = \operatorname{normUnit}(x)$. Condition 2 of the definition gives $\operatorname{normUnit}(x u) = u^{-1} u = 1$, so $\operatorname{normalize}(x u) = x u \cdot 1 = \operatorname{normalize}(x)$.

(2) If $\operatorname{normalize}(a) = \operatorname{normalize}(b)$, then $a \sim \operatorname{normalize}(a) = \operatorname{normalize}(b) \sim b$ by (1). Conversely, let $b = a u$ with a unit $u$. If $a = 0$, then $b = 0$ and there is nothing to prove. If $a \ne 0$, condition 2 gives $\operatorname{normalize}(b) = a u \cdot u^{-1} \operatorname{normUnit}(a) = \operatorname{normalize}(a)$.

(3) If $x v = 0$ for the unit $v = \operatorname{normUnit}(x)$, then $x = x v v^{-1} = 0$. The converse is $\operatorname{normalize}(0) = 0$.

(4) If $x \operatorname{normUnit}(x) = 1$, then $x$ is a unit with inverse $\operatorname{normUnit}(x)$. Conversely, let $x$ be a unit. If $1 = 0$, then $\alpha = \{0\}$ and $\operatorname{normalize}(x) = 0 = 1$. If $1 \ne 0$, then condition 2 for $a = 1$ and $u = x$ gives $\operatorname{normUnit}(x) = x^{-1} \operatorname{normUnit}(1) = x^{-1}$, so $\operatorname{normalize}(x) = x x^{-1} = 1$.

(5) The element $\operatorname{normalize}(x)$ is in the class of $x$ by (1), and it is normalized by (1). If $y$ and $z$ are normalized and $y \sim z$, then $y = \operatorname{normalize}(y) = \operatorname{normalize}(z) = z$ by (2). $\square$

The library names are `associated_normalize`, `normalize_idem`, `normalize_eq_normalize_iff_associated`, `normalize_eq_zero` and `normalize_eq_one`. Because of (2), divisibility does not see the normalization: $a \mid \operatorname{normalize}(b) \iff a \mid b$ (`dvd_normalize_iff`) and $\operatorname{normalize}(a) \mid b \iff a \mid b$ (`normalize_dvd_iff`).

#### The lcm of a gcd monoid

**Theorem (Gcd and lcm in a gcd monoid).** Let $\alpha$ be a gcd monoid and let $a, b, m \in \alpha$.

1. $\gcd(a, b) = 0$ if and only if $a = b = 0$.
2. $\gcd(m a, m b) \sim m \gcd(a, b)$.
3. $a \mid \operatorname{lcm}(a, b)$ and $b \mid \operatorname{lcm}(a, b)$.
4. If $a \mid m$ and $b \mid m$, then $\operatorname{lcm}(a, b) \mid m$.

*Proof.* Write $g = \gcd(a, b)$ and $l = \operatorname{lcm}(a, b)$. Recall that in a cancellative monoid two elements that divide each other are associated (`associated_of_dvd_dvd`).

(1) If $g = 0$, then $0 \mid a$ and $0 \mid b$, so $a = b = 0$. If $a = b = 0$, then $0$ is a common divisor, so $0 \mid g$ by condition 2, and $g = 0$.

(2) If $m = 0$, both sides are $0$ by (1). Let $m \ne 0$ and $d = \gcd(m a, m b)$. Since $g \mid a$ and $g \mid b$, the element $m g$ divides $m a$ and $m b$, so $m g \mid d$. Since $m$ divides $m a$ and $m b$, also $m \mid d$; write $d = m e$. From $m e \mid m a$, say $m a = m e k$, cancellation of $m$ gives $a = e k$, so $e \mid a$. In the same way $e \mid b$, so $e \mid g$ and $d = m e \mid m g$. So $d \sim m g$.

(3) If $a = 0$, then $l = 0$ by condition 4, and $a \mid 0$, $b \mid 0$. The case $b = 0$ is the same. Let $a, b \ne 0$. Then $g \ne 0$ by (1); write $a = g a'$ and $b = g b'$. Condition 3 gives a unit $u$ with $g l = a b u = g \cdot a' g b' u$. Cancel $g$: $l = a' g b' u = a b' u = a' b u$. So $a \mid l$ and $b \mid l$.

(4) The cases $a = 0$ or $b = 0$ give $m = 0$, and then $l \mid m$. Let $a, b \ne 0$, so $g \ne 0$. From $b \mid m$ follows $a b \mid a m$, and from $a \mid m$ follows $a b \mid b m$. So $a b \mid \gcd(m a, m b)$, and by (2) $a b \mid m g$. Condition 3 gives $g l \sim a b$, so $g l \mid g m$, and cancellation of $g$ gives $l \mid m$. $\square$

In the library these are `gcd_eq_zero_iff`, `gcd_mul_left'`, `dvd_lcm_left`, `dvd_lcm_right` and `lcm_dvd`. So condition 3 of the definition is enough to make $\operatorname{lcm}$ a least common multiple, and the lcm is fixed by the gcd up to a unit.

#### Normalized structures and constructors

**Proposition (Every gcd monoid can be normalized).** A commutative monoid with zero $\alpha$ has a normalized gcd monoid structure if and only if it has a gcd monoid structure.

*Proof.* A normalized gcd monoid is a gcd monoid. Conversely, let $\alpha$ be a gcd monoid; it is cancellative. Choose one element $r(x)$ in each class of associates, with $r = 1$ on the class of units and $r(0) = 0$. For $x \ne 0$ there is a unit $u$ with $x u = r(x)$, and it is unique, since $x u = x u'$ gives $u = u'$ by cancellation. Put $\operatorname{normUnit}(x) = u$, and $\operatorname{normUnit}(0) = 1$. Then $\operatorname{normUnit}(1) = 1$. For $a \ne 0$ and a unit $v$, the element $a v$ is in the class of $a$, and $a v \cdot v^{-1} \operatorname{normUnit}(a) = r(a)$, so $\operatorname{normUnit}(a v) = v^{-1} \operatorname{normUnit}(a)$ by uniqueness. This is a normalization. Now replace $\gcd$ and $\operatorname{lcm}$ by $\operatorname{normalize} \circ \gcd$ and $\operatorname{normalize} \circ \operatorname{lcm}$. The new functions are associated to the old ones, so conditions 1 to 3 still hold, and condition 4 holds because $\operatorname{normalize}(0) = 0$. The new values are normalized by part 1 of the theorem on normal forms. $\square$

::: mathlib
`IsGCDMonoid` · `Mathlib.Algebra.GCDMonoid.Basic`

The proposition is `nonempty_normalizedGCDMonoid_iff_isGCDMonoid`: `Nonempty (NormalizedGCDMonoid α) ↔ IsGCDMonoid α`. The strong form `nonempty_strongNormalizedGCDMonoid_iff` needs in addition a strong normalization.

<?decl IsGCDMonoid?>
:::

The library also builds a gcd monoid from less data, with the constructors below. Each one takes a cancellative commutative monoid with zero with decidable equality.

**Proposition (A gcd monoid from a gcd).** Let $\alpha$ be cancellative and let $g : \alpha \times \alpha \to \alpha$ satisfy conditions 1 and 2 of a gcd monoid. Put $\operatorname{lcm}(a, b) = 0$ if $a = 0$, and otherwise let $\operatorname{lcm}(a, b)$ be the element $c$ with $a b = g(a, b) c$. Then $(g, \operatorname{lcm})$ is a gcd monoid.

*Proof.* For $a \ne 0$, $g(a, b) \mid a \mid a b$, so $c$ exists, and $g(a, b) \ne 0$ (else $0 \mid a$), so $c$ is unique. Condition 3 holds with equality for $a \ne 0$, and for $a = 0$ both sides are $0$. For condition 4, $\operatorname{lcm}(0, a) = 0$ by definition. For $a \ne 0$, $g(a, 0) c = a \cdot 0 = 0$ with $g(a, 0) \ne 0$, so $c = 0$. $\square$

This is `gcdMonoidOfGCD`. The constructor `normalizedGCDMonoidOfGCD` takes in addition a normalization with $\operatorname{normalize}(g(a, b)) = g(a, b)$, and it normalizes the lcm. The constructor `gcdMonoidOfExistsGCD` only assumes that for all $a, b$ some $c$ satisfies $d \mid a \wedge d \mid b \iff d \mid c$ for all $d$; it chooses such a $c$ for each pair and applies `gcdMonoidOfGCD`. The constructor `normalizedGCDMonoidOfExistsGCD` normalizes the chosen element.

**Proposition (A gcd monoid from an lcm).** Let $\alpha$ be cancellative and let $l : \alpha \times \alpha \to \alpha$ satisfy $a \mid l(a, b)$, $b \mid l(a, b)$, and $l(a, b) \mid m$ whenever $a \mid m$ and $b \mid m$. Put $\gcd(a, 0) = a$, $\gcd(0, b) = b$, and for $a, b \ne 0$ let $\gcd(a, b)$ be the element $c$ with $a b = c \, l(a, b)$. Then $(\gcd, l)$ is a gcd monoid.

*Proof idea.* The element $c$ exists because $l(a, b) \mid a b$, and it is unique because $a \mid l(a, b)$ and $a \ne 0$ give $l(a, b) \ne 0$. Write $l(a, b) = b k$; then $a b = c b k$, and cancellation of $b$ gives $a = c k$, so $c \mid a$; in the same way $c \mid b$. If $d \mid a$ and $d \mid b$, write $a = d a_1$ and $b = d b_1$. The element $d a_1 b_1$ is a multiple of $a$ and of $b$, so $d a_1 b_1 = l(a, b) n$ for some $n$. Then $c \, l(a, b) = a b = d \cdot d a_1 b_1 = d n \, l(a, b)$, and cancellation gives $c = d n$. The other conditions follow from $l(0, b) = 0$, which holds since $0 \mid l(0, b)$. $\square$

This is `gcdMonoidOfLCM`, with the normalized form `normalizedGCDMonoidOfLCM`. The constructors `gcdMonoidOfExistsLCM` and `normalizedGCDMonoidOfExistsLCM` assume only that for all $a, b$ some $c$ satisfies $a \mid d \wedge b \mid d \iff c \mid d$ for all $d$.

::: mathlib
`gcdMonoidOfGCD` · `Mathlib.Algebra.GCDMonoid.Basic`

The constructor takes `[DecidableEq α]`, a function `gcd` and the three proofs `gcd_dvd_left`, `gcd_dvd_right` and `dvd_gcd`, in a `CommMonoidWithZero α` with `IsCancelMulZero α`. The lcm is defined with `Classical.choose`, so the result is noncomputable.

<?decl gcdMonoidOfGCD?>
:::

### Examples

**Example (The integers).** On $\mathbb{Z}$ put $\operatorname{normUnit}(x) = 1$ for $x \ge 0$ and $\operatorname{normUnit}(x) = -1$ for $x < 0$. Then $\operatorname{normalize}(x) = |x|$. Condition 2 holds: for $a \ne 0$ and $u = -1$, the sign of $-a$ is the opposite of the sign of $a$. The normalization is strong, since the sign of a product of nonzero integers is the product of the signs, and $\operatorname{normUnit}(\pm 1) = \pm 1 = (\pm 1)^{-1}$. With $\gcd(a, b)$ the nonnegative greatest common divisor, $\mathbb{Z}$ is a strong normalized gcd monoid, and $\gcd(-4, 6) = 2$, $\operatorname{lcm}(-4, 6) = 12$. This is `Int.instStrongNormalizedGCDMonoid`.

**Example (Polynomials over a field).** Let $k$ be a field. The units of $k[X]$ are the nonzero constants. Put $\operatorname{normUnit}(f) = c^{-1}$ for $f \ne 0$ with leading coefficient $c$, and $\operatorname{normUnit}(0) = 1$. Then $\operatorname{normalize}(f)$ is the monic polynomial associated to $f$. The leading coefficient of $f u$ is $c u$ for a constant $u \ne 0$, which gives condition 2, and the leading coefficient of a product is the product of the leading coefficients, so the normalization is strong. This is `Polynomial.instNormalizationMonoid`.

**Example (A normalization that is not strong).** In $\mathbb{Z}[i]$ the units are $\pm 1, \pm i$, and multiplication by $i$ turns the plane by a right angle. For $x \ne 0$ let $\operatorname{normUnit}(x)$ be the unique unit $u$ such that $x u = a + b i$ with $a > 0$ and $b \ge 0$. The unit is unique because the four elements $x, ix, -x, -ix$ lie in the four quadrants. Condition 2 holds since $a u$ and $a$ have the same set of four associates. Here $\operatorname{normalize}(1 + i) = 1 + i$, but $(1 + i)^2 = 2i$ and $\operatorname{normalize}(2i) = 2i \cdot (-i) = 2$. So $\operatorname{normalize}((1 + i)^2) = 2 \ne 2i = \operatorname{normalize}(1 + i)^2$.

**Counterexample (A domain that is not a gcd monoid).** In $\mathbb{Z}[\sqrt{-5}]$ with the norm $N(x + y\sqrt{-5}) = x^2 + 5y^2$, the elements $6$ and $2 + 2\sqrt{-5}$ have the common divisors $2$ and $1 + \sqrt{-5}$, since $6 = (1 + \sqrt{-5})(1 - \sqrt{-5})$. Suppose $d$ is a gcd. Then $2 \mid d$ and $1 + \sqrt{-5} \mid d$, so $4 \mid N(d)$ and $6 \mid N(d)$, and $12 \mid N(d)$. Also $d \mid 6$ and $d \mid 2 + 2\sqrt{-5}$ give $N(d) \mid 36$ and $N(d) \mid 24$, so $N(d) \mid 12$. Hence $N(d) = 12$, but $x^2 + 5y^2 = 12$ has no integer solution. So the ring has no gcd monoid structure, and it is not factorial (Section 5).

### The library around it

The instances `instStrongNormalizedGCDMonoidNat` and `Int.instStrongNormalizedGCDMonoid` give the usual gcd on $\mathbb{N}$ and $\mathbb{Z}$; on $\mathbb{N}$ the only unit is $1$, so $\operatorname{normalize}$ is the identity. A Euclidean domain gets a gcd monoid structure from the algorithm of Section 13 by `EuclideanDomain.gcdMonoid`. Lemmas with a prime, such as `gcd_comm'` and `gcd_mul_left'`, hold in a plain gcd monoid and state an association; the lemmas without a prime need `NormalizedGCDMonoid` and state an equality. The equality $\gcd(a, b) \operatorname{lcm}(a, b) = \operatorname{normalize}(a b)$ needs a strong normalization, as the example of $\mathbb{Z}[i]$ shows (Exercise 4). Section 4 lists the gcd of a finite family and the lemmas on $\mathbb{N}$, and Section 5 shows that a factorial monoid with a normalization is a normalized gcd monoid.

### Exercises

1. (A) Let $k$ be a field. Show that $\operatorname{normUnit}(x) = x^{-1}$ for $x \ne 0$ defines the only normalization of $k$, and that it is strong.
2. (A) In a commutative monoid with zero with a normalization, prove that $a \mid \operatorname{normalize}(b)$ if and only if $a \mid b$.
3. (B) In a gcd monoid, prove that $\gcd(a, b) \sim \gcd(b, a)$, that $\gcd(a, 0) \sim a$ and that $\operatorname{lcm}(a, a) \sim a$.
4. (B) In a normalized gcd monoid, show that $\gcd(a, a) = \operatorname{lcm}(a, a) = \operatorname{normalize}(a)$. Use the normalization of $\mathbb{Z}[i]$ in the examples to show that $\gcd(a, b) \operatorname{lcm}(a, b) = \operatorname{normalize}(a b)$ fails for $a = b = 1 + i$, and prove this equality when the normalization is strong.
5. (B) Let $\alpha$ be a gcd monoid and let $p \in \alpha$ be irreducible. Prove that $p$ is prime. Hint: if $p \nmid a$, then $\gcd(p, a) \sim 1$, and part 2 of the theorem gives $\gcd(p b, a b) \sim b$.
6. (B) Let $\alpha$ be a cancellative commutative monoid with zero with $1 \ne 0$. Prove that a normalization of $\alpha$ is strong if and only if $\operatorname{normalize}(a b) = \operatorname{normalize}(a) \operatorname{normalize}(b)$ for all $a, b$.
7. (C) Show that $\mathbb{Z}[i]$ has a strong normalization. Hint: $\mathbb{Z}[i]$ is factorial; choose one prime in each class of associated primes, and write each nonzero element as a unit times a product of chosen primes.

### Notes and history

Gcd domains are the domains in which each pair of elements has a greatest common divisor; Kaplansky, *Commutative Rings*, treats them with the Bezout and Prüfer domains. Each factorial domain is a gcd domain, and each Bezout domain is a gcd domain, but the ring of entire functions is a Bezout domain that is not factorial. The split into a normalization and a gcd is a choice of Mathlib. It lets a single theory cover $\mathbb{N}$, where the only unit is $1$, $\mathbb{Z}$ and $k[X]$, and it explains why many lemmas of the library come in two forms, one with an equality and one with an association.

### Reference

<?reference?>
