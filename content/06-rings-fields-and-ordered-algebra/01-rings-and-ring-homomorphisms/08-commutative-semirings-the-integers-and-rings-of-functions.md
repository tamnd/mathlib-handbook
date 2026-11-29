---
title: Commutative semirings, the integers and rings of functions
kind: theory
modules:
  - Mathlib.Algebra.Ring.Int.Defs
  - Mathlib.Algebra.Ring.Pi
explains:
  E3: [CommSemiring, Int.instCommRing, Pi.ring]
  E2: [Nat.instCommSemiring, add_sq, mul_pow, Int.instIsDomain, Pi.commRing, Pi.evalRingHom, RingHom.pi]
  E1: auto
families: []
requires: [V05.C01, V05.C02, V02.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Commutative semirings, the integers and rings of functions

### Overview

Section 1 gives the axioms of a semiring and of a ring, and it uses the integers and the rings of functions as examples. This section treats three of these objects in full. The first is the commutative semiring, the structure of $\mathbb{N}$: addition and multiplication with all the usual laws, but no negatives. The second is the ring $\mathbb{Z}$. Volume 2 builds $\mathbb{Z}$ from pairs of natural numbers, and this section checks each ring axiom on these pairs. The third is the product of a family of rings, the ring of functions $i \mapsto x_i$ with $x_i \in R_i$. Its operations are pointwise, and it has a universal property: a ring homomorphism into the product is the same as a family of homomorphisms into the factors.

In Mathlib these three objects are the class `CommSemiring`, the instance `Int.instCommRing` and the instance `Pi.ring`.

### Definitions

**Definition (Commutative semiring).** A commutative semiring is a semiring $R$, in the sense of Section 1, in which $a b = b a$ for all $a, b \in R$.

So a commutative semiring has two commutative monoids, $(R, +, 0)$ and $(R, \cdot, 1)$, tied by the distributive law $a (b + c) = a b + a c$ and the rule $0 \cdot a = 0$. The other distributive law follows from commutativity. The definition gives a name to the common part of $\mathbb{N}$ and of the commutative rings. Each identity between polynomial expressions with natural coefficients that holds in $\mathbb{N}[X, Y, \dots]$ holds in every commutative semiring, so a proof of such an identity needs no subtraction. The theorem on the rules of computation below gives the first cases.

::: mathlib
`CommSemiring` · `Mathlib.Algebra.Ring.Defs`

The class `CommSemiring R` extends `Semiring R` and `CommMonoid R`, and it adds no new field. Each commutative ring is a commutative semiring through the instance path from `CommRing`. The tactic `ring` works in any `CommSemiring`, and many lemmas of Mathlib, such as `add_pow`, are stated for this class so that they apply to `ℕ` as well as to `ℤ`.

<?decl CommSemiring?>
:::

**Definition (Product of a family of rings).** Let $I$ be a set and let $(R_i)_{i \in I}$ be a family of rings. The product $\prod_{i \in I} R_i$ is the set of all families $x = (x_i)_{i \in I}$ with $x_i \in R_i$ for each $i$. Its operations are pointwise:
$$(x + y)_i = x_i + y_i, \qquad (x y)_i = x_i y_i, \qquad (-x)_i = -x_i,$$
with zero $0 = (0)_{i}$ and unit $1 = (1)_{i}$. The projection $\pi_j : \prod_i R_i \to R_j$ sends $x$ to $x_j$.

A family $x$ is the same as a function $i \mapsto x_i$ on $I$. When all the $R_i$ are one ring $R$, the product is the ring $R^I$ of all functions $I \to R$ of Section 1. When $I$ has two elements, it is the product $R \times S$.

### Theorems and proofs

**Theorem (Rules in a commutative semiring).** Let $R$ be a commutative semiring, let $a, b \in R$ and $n \in \mathbb{N}$. Then

1. $(a + b)^2 = a^2 + 2 a b + b^2$;
2. $(a b)^n = a^n b^n$;
3. $(a + b)^n = \sum_{k=0}^{n} \binom{n}{k} a^k b^{n-k}$.

*Proof.* (1) By the two distributive laws, $(a + b)^2 = (a + b)(a + b) = a a + a b + b a + b b$. Since $b a = a b$, the two middle terms are $a b + a b = (1 + 1) a b = 2 a b$. This gives the claim.

(2) Induction on $n$. For $n = 0$ both sides are $1$. Suppose $(a b)^n = a^n b^n$. Then $(a b)^{n+1} = (a b)^n (a b) = a^n b^n a b$. Commutativity and associativity let one move $a$ to the left of $b^n$, so this is $a^n a \, b^n b = a^{n+1} b^{n+1}$.

(3) The proof of the binomial theorem in Section 1 uses the distributive laws, associativity, the rule $b a^k = a^k b$ and the rule of Pascal for binomial coefficients. It never uses a negative element. So it holds word for word in a commutative semiring. $\square$

Part (1) fails in a semiring that is not commutative. In the semiring $M_2(\mathbb{N})$, let $A$ be the matrix with $1$ at the top right and $0$ elsewhere, and let $B$ be its transpose. Then $A^2 = B^2 = 0$, $A B$ has $1$ at the top left and $0$ elsewhere, and $(A + B)^2 = I$. So $(A + B)^2 \neq A^2 + 2 A B + B^2$.

::: mathlib
`add_sq` · `Mathlib.Algebra.Ring.Defs`

Part (1) is `add_sq : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2` for `[CommSemiring α]`. Part (2) is `mul_pow`, which needs only a commutative monoid. Part (3) is `add_pow` of Volume 2.

<?decl add_sq?>
:::

**Theorem (The integers form a commutative ring).** Let $\mathbb{Z}$ be the set of classes $[m, n]$ of pairs of natural numbers, with $[m, n] = [m', n']$ when $m + n' = m' + n$, as in Volume 2, Chapter 3, Section 1. With the operations
$$[m, n] + [m', n'] = [m + m', n + n'], \qquad [m, n] \cdot [m', n'] = [m m' + n n', m n' + n m'],$$
the zero $[0, 0]$ and the unit $[1, 0]$, the set $\mathbb{Z}$ is a commutative ring. The additive inverse of $[m, n]$ is $[n, m]$.

*Proof.* Volume 2 proves that the operations do not depend on the choice of the pairs. So each axiom can be checked on representatives. Each check is a computation in the commutative semiring $\mathbb{N}$.

The addition. It is the addition of $\mathbb{N} \times \mathbb{N}$ by components, so it is associative and commutative, and $[m, n] + [0, 0] = [m, n]$. For the inverse, $[m, n] + [n, m] = [m + n, n + m]$. This class is $[0, 0]$, since $(m + n) + 0 = 0 + (n + m)$. So $(\mathbb{Z}, +, [0, 0])$ is a commutative group.

The unit. $[m, n] \cdot [1, 0] = [m \cdot 1 + n \cdot 0, m \cdot 0 + n \cdot 1] = [m, n]$.

Commutativity. Exchange the two factors: $[m', n'] \cdot [m, n] = [m' m + n' n, m' n + n' m]$. By the laws of $\mathbb{N}$ this pair is equal to $(m m' + n n', m n' + n m')$, so the product is commutative. With commutativity, $[1, 0] \cdot [m, n] = [m, n]$ too.

Distributivity. Let $x = [m, n]$, $y = [a, b]$ and $z = [c, d]$. Then
$$x (y + z) = [m, n][a + c, b + d] = [m a + m c + n b + n d, m b + m d + n a + n c],$$
and
$$x y + x z = [m a + n b, m b + n a] + [m c + n d, m d + n c] = [m a + n b + m c + n d, m b + n a + m d + n c].$$
The two pairs have the same components, by the commutativity of the addition of $\mathbb{N}$. The other distributive law follows from this one and commutativity.

Associativity. With $x, y, z$ as above,
$$(x y) z = [m a + n b, m b + n a][c, d] = [m a c + n b c + m b d + n a d, m a d + n b d + m b c + n a c],$$
$$x (y z) = [m, n][a c + b d, a d + b c] = [m a c + m b d + n a d + n b c, m a d + m b c + n a c + n b d].$$
The first components have the same four terms, and so do the second components. So $(x y) z = x (y z)$.

This proves each axiom of a commutative ring. The rule $0 \cdot x = 0$ is a consequence of the other axioms, by the first theorem of Section 1. $\square$

The map $k \mapsto [k, 0]$ from $\mathbb{N}$ to $\mathbb{Z}$ keeps sums, products, $0$ and $1$, by the formulas. So $\mathbb{N}$ sits in $\mathbb{Z}$ as a sub-semiring, and the ring $\mathbb{Z}$ has no zero divisors, because a product of two nonzero natural numbers is nonzero and the signs follow the rule of signs.

::: mathlib
`Int.instCommRing` · `Mathlib.Algebra.Ring.Int.Defs`

The instance `CommRing ℤ`. Lean defines `ℤ` with two constructors, one for the natural numbers and one for the negative numbers, not with pairs, and the core library proves the laws such as associativity and distributivity by cases on the constructors. The instance collects these laws, and it sets the fields `natCast` and `intCast` to the constructor and to the identity, so that `((n : ℕ) : ℤ)` computes. The next instances in the file are `Int.instIsDomain` and `Int.instCharZero`.

<?decl Int.instCommRing?>
:::

**Theorem (The product of a family of rings).** Let $(R_i)_{i \in I}$ be a family of rings.

1. The product $\prod_i R_i$ with the pointwise operations is a ring, and each projection $\pi_j$ is a ring homomorphism.
2. The product is commutative if each $R_i$ is commutative.
3. (Universal property.) Let $S$ be a ring, and let $f_i : S \to R_i$ be a ring homomorphism for each $i$. There is exactly one ring homomorphism $f : S \to \prod_i R_i$ with $\pi_i \circ f = f_i$ for each $i$. It is $f(s) = (f_i(s))_{i \in I}$.
4. An element $x$ is a unit of the product if and only if $x_i$ is a unit of $R_i$ for each $i$.

*Proof.* (1) Two families are equal if and only if they agree at each index. So an axiom holds in the product if it holds at each index. At the index $i$, each side of an axiom is computed in $R_i$ by the pointwise rules. For example, $(x (y + z))_i = x_i (y_i + z_i)$ and $(x y + x z)_i = x_i y_i + x_i z_i$, and these agree by the distributive law of $R_i$. The other axioms are the same, and $(x + (-x))_i = x_i - x_i = 0$ gives the inverse. The projection $\pi_j$ keeps sums, products and $1$, by the definition of the operations.

(2) $(x y)_i = x_i y_i = y_i x_i = (y x)_i$ for each $i$.

(3) Existence. Put $f(s) = (f_i(s))_i$. Then $f(s + t)_i = f_i(s + t) = f_i(s) + f_i(t) = (f(s) + f(t))_i$, and the same holds for products and for $1$. So $f$ is a ring homomorphism, and $\pi_i(f(s)) = f_i(s)$. Uniqueness. If $g$ is a homomorphism with $\pi_i \circ g = f_i$ for each $i$, then $g(s)_i = f_i(s) = f(s)_i$ for each $i$ and each $s$. So $g = f$.

(4) If $x y = 1$ and $y x = 1$, then $x_i y_i = 1$ and $y_i x_i = 1$ for each $i$. Conversely, if each $x_i$ has an inverse $y_i$, then $y = (y_i)_i$ is an inverse of $x$. The choice of one inverse for each index is possible because the inverse of a unit is unique, so no choice principle is needed. $\square$

::: mathlib
`Pi.ring` · `Mathlib.Algebra.Ring.Pi`

The instance `Ring (∀ i, f i)` for a family `f : I → Type v` with `[∀ i, Ring (f i)]`. It is built from `Pi.semiring` and `Pi.addCommGroup`, and the pointwise rules are lemmas such as `Pi.mul_apply` and `Pi.add_apply`. Part (2) is the instance `Pi.commRing`. The projection is `Pi.evalRingHom f i`, and the homomorphism of part (3) is `RingHom.pi`. Part (4) is `Pi.isUnit_iff`, which holds already for monoids.

<?decl Pi.ring?>
:::

### Examples

**Example (Three commutative semirings).** (1) The natural numbers $\mathbb{N}$ with the usual operations. This is the instance `Nat.instCommSemiring`. (2) The nonnegative reals $[0, \infty)$ with the usual operations. In Mathlib this is the type `NNReal`, written `ℝ≥0`. It is not a ring, since $1$ has no additive inverse in it. (3) The set $\{0, 1\}$ with $a + b = \max(a, b)$ and $a \cdot b = \min(a, b)$. Both operations are associative and commutative, $\max(a, 0) = a$ and $\min(a, 1) = a$, and $\min(0, a) = 0$. Distributivity is $\min(a, \max(b, c)) = \max(\min(a, b), \min(a, c))$, which holds in each of the eight cases. Here $1 + 1 = 1$, so this semiring is not a ring: $1 + x = 0$ has no solution, since $\max(1, x) = 1$.

**Example (A computation with pairs).** In the model of $\mathbb{Z}$ by pairs, $-2 = [0, 2]$ and $3 = [3, 0]$. The product is $[0, 2][3, 0] = [0 \cdot 3 + 2 \cdot 0, 0 \cdot 0 + 2 \cdot 3] = [0, 6]$, which is $-6$. The product $(-2)(-2) = [0, 2][0, 2] = [0 + 4, 0 + 0] = [4, 0] = 4$. This is the rule of signs, which the formula for the product builds in.

**Example (Sequences).** The ring $\mathbb{Z}^{\mathbb{N}}$ of integer sequences is commutative, by part (2). The sequence $e = (1, 0, 1, 0, \dots)$ is an idempotent: $e^2 = e$. The sequences $e$ and $1 - e = (0, 1, 0, 1, \dots)$ are nonzero, and $e (1 - e) = 0$. So $\mathbb{Z}^{\mathbb{N}}$ is not a domain, although $\mathbb{Z}$ is one. By part (4), the units of $\mathbb{Z}^{\mathbb{N}}$ are the sequences with each term equal to $1$ or $-1$, since these are the units of $\mathbb{Z}$.

**Example (Real functions).** The ring $\mathbb{R}^{\mathbb{R}}$ of all functions $\mathbb{R} \to \mathbb{R}$ is commutative. Let $f(x) = \max(x, 0)$ and $g(x) = \max(-x, 0)$. Both are nonzero, and $f(x) g(x) = 0$ for each $x$, since one of the two factors is $0$ at each point. A function $h$ is a unit if and only if $h(x) \neq 0$ for each $x$, by part (4). So $x \mapsto x^2 + 1$ is a unit, with inverse $x \mapsto 1/(x^2 + 1)$, and $x \mapsto x$ is not.

**Example (The universal property).** Let $f_n : \mathbb{Z} \to \mathbb{Z}/n$ be the reduction modulo $n$ for each $n \geq 1$. The universal property gives a ring homomorphism $f : \mathbb{Z} \to \prod_{n \ge 1} \mathbb{Z}/n$, $k \mapsto (k \bmod n)_{n}$. It is injective: if $f(k) = 0$, then $n \mid k$ for each $n$, and $n = |k| + 1$ gives $k = 0$.

### The library around it

The class `CommSemiring` sits in the lattice of `Mathlib.Algebra.Ring.Defs` between `Semiring` and `CommRing`. Many lemmas need only it: `add_sq`, `add_pow`, `mul_pow`, and the lemmas on divisibility of Section 4. A lemma stated for `CommRing` does not apply to `ℕ`, so the first question about a lemma is often which class it needs.

The instances on `ℤ` come in a fixed order. The file `Mathlib.Algebra.Ring.Int.Defs` gives `Int.instCommRing` first, then `Int.instIsDomain` and `Int.instCharZero`. Short-cut instances such as `Int.instSemiring` and `Int.instCommSemiring` let instance search stop early. The cast from `ℤ` to a ring keeps the operations, by `Int.cast_mul` and `Int.cast_add`, and it is the ring homomorphism `Int.castRingHom` of Section 2.

The product of a family in Mathlib is a dependent function type `∀ i, f i`. All the algebraic instances on it live in files named `Pi`: `Pi.semiring`, `Pi.ring`, `Pi.commRing`, and the non-unital forms such as `Pi.nonUnitalRing`. The constant family is the ring homomorphism `Pi.constRingHom`. The element of the product that is $x$ at the index $i$ and $0$ elsewhere is `Pi.single i x`, and `Pi.single_mul` says that it keeps products.

**Common errors of a learner.**

- A family of rings `f : I → Type v` needs an instance for each index: `[∀ i, Ring (f i)]`, not `[Ring (f i)]` for one `i`.
- A function `x : ∀ i, f i` is evaluated at an index, and the goal `(x * y) i = x i * y i` closes by `Pi.mul_apply` or by definition.
- The equality of two families is proved by function extensionality, one index at a time.

### Exercises

1. (A) Show that $(a + b)^3 = a^3 + 3 a^2 b + 3 a b^2 + b^3$ in a commutative semiring, with no subtraction.
2. (A) In the model of $\mathbb{Z}$ by pairs, compute $[2, 5] \cdot [4, 1]$ and $[2, 5] + [4, 1]$, and give the integers that they stand for.
3. (A) Find all the idempotents of $\mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}$, and all its units.
4. (B) Show that the set of ideals of a commutative ring $R$, with the sum $I + J$ and the product $I J$ of Chapter 2, is a commutative semiring with zero $\{0\}$ and unit $R$. Show that it is not a ring when $R \neq \{0\}$.
5. (B) Let $(R_i)_{i \in I}$ be a family of nonzero rings with $I$ of at least two elements. Show that the product $\prod_i R_i$ has zero divisors.
6. (B) In the model of $\mathbb{Z}$ by pairs, prove directly that $x y = 0$ implies $x = 0$ or $y = 0$. Hint: choose representatives of the form $[k, 0]$ or $[0, k]$.
7. (C) Let $X$ be a set, let $x \in X$, and let $\varphi : \mathbb{Z}^X \to \mathbb{Z}$ be a ring homomorphism with $\varphi(1_{\{x\}}) = 1$, where $1_{\{x\}}$ is $1$ at $x$ and $0$ elsewhere. Show that $\varphi(f) = f(x)$ for each $f$. Hint: write $f = f(x) 1_{\{x\}} + f \cdot 1_{X \setminus \{x\}}$ and compute $\varphi(1_{X \setminus \{x\}})$.

### Notes and history

The construction of the integers as classes of pairs of natural numbers is the standard one in textbooks on the foundations of arithmetic, such as Landau, *Foundations of Analysis*. The semirings of the example with $\max$ and $\min$ appear in the study of logic and of shortest paths, under the names Boolean semiring and tropical semiring. Products of families of rings are in each algebra text, for example Bourbaki, *Algebra*, Chapter I, and Lang, *Algebra*, Chapter II.

### Reference

<?reference?>
