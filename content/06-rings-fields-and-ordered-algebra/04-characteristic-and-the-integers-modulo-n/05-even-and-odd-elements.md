---
title: Even and odd elements
kind: theory
modules:
  - Mathlib.Algebra.Ring.Parity
explains:
  E3: [Odd]
  E2: [Odd.mul, Odd.add_odd, Even.add_odd, Odd.pow, Odd.neg, Odd.map, Int.even_or_odd, Int.not_even_iff_odd]
  E1: auto
families: []
requires: [V05.C01, V06.C01, V06.C02, V02.C03]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Even and odd elements

### Overview

Section 3 describes the library for parity. This section gives the theory of odd elements in full. An element of a semiring is odd if it has the form $2 k + 1$. The definition makes sense in each semiring, and the rules of school arithmetic hold in this generality: a product of odd elements is odd, the sum of two odd elements is even, and a ring homomorphism sends odd elements to odd elements. The dichotomy "each element is even or odd, and not both" is a special property of rings such as $\mathbb{Z}$ and $\mathbb{Z}/2$. It fails in each ring in which $2$ is a unit, such as $\mathbb{Q}$ and $\mathbb{Z}/3$.

In Mathlib the predicate is `Odd`.

### Definitions

**Definition (Odd element).** Let $R$ be a semiring. An element $a \in R$ is odd if $a = 2 k + 1$ for some $k \in R$. Here $2 = 1 + 1$.

Volume 5 defines an even element as an element of the form $r + r$. In a semiring $r + r = 2 r$, so the even elements are the elements $2 r$. So $a$ is odd if and only if $a = e + 1$ for an even element $e$. The definition does not ask for a unique $k$, and it does not say that an odd element is not even. For the natural numbers it is the usual notion. The theorems below show which of the usual rules hold in each semiring and which hold only in special rings.

::: mathlib
`Odd` · `Mathlib.Algebra.Ring.Parity`

The predicate `Odd a` is `∃ m, a = 2 * m + 1` for `[Semiring α]`, and `odd_iff_exists_bit1` restates it. The predicate `Even` of Volume 5 needs only an addition, but `Odd` needs the unit and the multiplication, so it is defined for semirings.

<?decl Odd?>
:::

### Theorems and proofs

**Theorem (Arithmetic of odd elements).** Let $R$ be a semiring and $a, b \in R$.

1. If $a$ and $b$ are odd, then $a b$ is odd and $a + b$ is even.
2. If $a$ is even and $b$ is odd, then $a + b$ is odd.
3. If $a$ is odd, then $a^n$ is odd for each $n \in \mathbb{N}$.
4. If $R$ is a ring and $a$ is odd, then $-a$ is odd.
5. If $f : R \to S$ is a homomorphism of semirings and $a$ is odd, then $f(a)$ is odd.

*Proof.* Write $a = 2 k + 1$ and $b = 2 l + 1$ when they are odd. The element $2 = 1 + 1$ commutes with each element, by the distributive laws.

(1) $a b = (2 k + 1)(2 l + 1) = 2 k \cdot 2 l + 2 k + 2 l + 1 = 2 (2 k l + k + l) + 1$, so $a b$ is odd. Next $a + b = 2 k + 2 l + 2 = 2 (k + l + 1)$, which is even.

(2) Write $a = 2 r$. Then $a + b = 2 r + 2 l + 1 = 2 (r + l) + 1$.

(3) Induction on $n$. For $n = 0$, $a^0 = 1 = 2 \cdot 0 + 1$. If $a^n$ is odd, then $a^{n+1} = a^n a$ is odd by (1).

(4) $-a = -2 k - 1 = 2 (-k - 1) + 1$, since $-1 = -2 + 1$.

(5) $f(2) = f(1) + f(1) = 2$, so $f(a) = f(2) f(k) + f(1) = 2 f(k) + 1$. $\square$

::: mathlib
`Odd.mul` · `Mathlib.Algebra.Ring.Parity`

Part (1) is `Odd.mul` and `Odd.add_odd`, part (2) is `Even.add_odd`, part (3) is `Odd.pow`, part (4) is `Odd.neg` and part (5) is `Odd.map`, which accepts each type of map in `RingHomClass`.

<?decl Odd.mul?>
:::

**Theorem (Parity in the integers).** Each integer is even or odd, and no integer is both.

*Proof.* Let $n \in \mathbb{Z}$. By the division algorithm of Volume 2, $n = 2 q + r$ with $q \in \mathbb{Z}$ and $r \in \{0, 1\}$. If $r = 0$, then $n$ is even. If $r = 1$, then $n$ is odd.

Suppose that $n = 2 r$ and $n = 2 k + 1$. Then $2 (r - k) = 1$, so $2$ divides $1$ in $\mathbb{Z}$. A nonzero multiple of $2$ has absolute value at least $2$, so this is false. $\square$

The same proof works in $\mathbb{N}$. So an integer is odd exactly when it is not even, and exactly when its residue modulo $2$ is $1$.

::: mathlib
`Int.even_or_odd` · `Mathlib.Algebra.Ring.Int.Parity`

The first part is `Int.even_or_odd`. The exclusion is `Int.not_even_iff_odd : ¬Even n ↔ Odd n`, with the companion `Int.not_odd_iff_even`. The link with residues is `Int.odd_iff : Odd n ↔ n % 2 = 1`. The forms for `ℕ` are `Nat.even_or_odd` and `Nat.not_even_iff_odd`.

<?decl Int.even_or_odd?>
:::

**Theorem (When two is a unit).** Let $R$ be a ring in which $2$ is a unit. Then each element of $R$ is both even and odd. If $R$ is a nonzero ring in which some element is both even and odd, then $2$ is a unit.

*Proof.* Let $u$ be the inverse of $2$ and $a \in R$. Then $a = 2 (u a)$ is even, and $a = 2 \big(u (a - 1)\big) + 1$ is odd.

Conversely, let $a = 2 r = 2 k + 1$. Then $1 = 2 (r - k)$. Since $2$ commutes with $r - k$, also $(r - k) \cdot 2 = 1$. So $r - k$ is a two-sided inverse of $2$. $\square$

So in a ring, the dichotomy of the integers fails exactly when $2$ is a unit, in the sense that then each element is both. The second part does not need $R \neq 0$, but in the zero ring $2 = 0$ is a unit anyway.

**Counterexample (The theorem needs a ring).** In the semiring $[0, \infty)$ of nonnegative reals, $2$ is a unit. Each element $a = 2 \cdot (a/2)$ is even. But $0$ is not odd, since $2 k + 1 \geq 1$ for each $k \geq 0$. The odd elements are exactly the elements $a \geq 1$.

### Examples

**Example (The ring $\mathbb{Z}/6$).** The element $2$ is not a unit of $\mathbb{Z}/6$, since $2 x$ is even as an integer for each $x$ and so is never $1$ modulo $6$. The even elements are $2 \cdot \{0, \dots, 5\} = \{0, 2, 4\}$, and the odd elements are $\{1, 3, 5\}$. So each element is even or odd, and not both, as in $\mathbb{Z}$. By part (5) of the first theorem, the reduction $\mathbb{Z} \to \mathbb{Z}/6$ sends odd integers to odd elements.

**Example (The ring $\mathbb{Z}/3$).** Here $2 \cdot 2 = 4 = 1$, so $2$ is a unit. By the last theorem each element is both even and odd. For example $0 = 2 \cdot 1 + 1$ and $1 = 2 \cdot 2$.

**Example (The ring $\mathbb{Z}/2$).** Here $2 = 0$, so the only even element is $0$, and the only odd element is $1$. This is the reason why parity in $\mathbb{Z}$ is the residue modulo $2$: an integer $n$ is odd if and only if its image in $\mathbb{Z}/2$ is $1$.

**Example (The rationals).** In $\mathbb{Q}$ the element $2$ is a unit, so each rational number is both even and odd. For example $1 = 2 \cdot \frac{1}{2}$ and $0 = 2 \cdot (-\frac{1}{2}) + 1$. A theorem on odd integers does not transfer to $\mathbb{Q}$ through the cast unless it uses only the rules of the first theorem.

### The library around it

The module `Mathlib.Algebra.Ring.Parity` holds the general rules: `Odd.mul`, `Odd.add_odd`, `Odd.add_even`, `Even.add_odd`, `Odd.sub_odd`, `Odd.pow`, `Odd.neg` and `Odd.map`, with the constants `odd_one`, `odd_neg_one` and `even_two`. The casts keep parity, by `Odd.natCast`. The sign $(-1)^n$ depends on the parity of $n$: `Odd.neg_one_pow` gives $(-1)^n = -1$ for odd $n$. The equivalence of the last theorem with the evenness of each element is `isUnit_two_iff_forall_even` of Section 3.

The facts that need the division algorithm are in `Mathlib.Algebra.Ring.Int.Parity` for `ℤ` and in `Mathlib.Algebra.Ring.Parity` for `ℕ`. They are stated as equivalences that a `simp` call can use: `Int.odd_mul : Odd (m * n) ↔ Odd m ∧ Odd n` and `Int.odd_pow : Odd (m ^ n) ↔ Odd m ∨ n = 0`. The product of consecutive integers is even, `Int.even_mul_succ_self`. In $\mathbb{N}$ an odd number is positive, `Odd.pos`.

**Common errors of a learner.**

- In a general ring, `¬Even a` does not give `Odd a`. Use `Int.not_even_iff_odd` only for `ℤ`.
- A goal `Odd 7` is an existential statement. Give the witness $3$, or rewrite with `Nat.odd_iff` and compute the residue.

### Exercises

1. (A) Show that $3 + 5 \cdot 7$ is even with the rules of the first theorem, and give the witness $k$ with $3 + 5 \cdot 7 = 2 k$.
2. (A) List the even and the odd elements of $\mathbb{Z}/4$ and of $\mathbb{Z}/5$.
3. (B) Let $n \geq 2$. Show that $2$ is a unit of $\mathbb{Z}/n$ if and only if $n$ is odd. Deduce that in $\mathbb{Z}/n$ each element is even or odd and not both if and only if $n$ is even.
4. (B) Show that an integer $n$ is odd if and only if $n^2$ is odd.
5. (B) Let $R$ be a ring of characteristic $2$. Show that $0$ is the only even element and $1$ is the only odd element.
6. (B) Find a semiring in which some element is neither even nor odd. Hint: try $\mathbb{N} \times \mathbb{N}$.
7. (C) Show that $i$ is neither even nor odd in $\mathbb{Z}[i]$. Describe all the even and all the odd elements of $\mathbb{Z}[i]$. Hint: $i = 2 k + 1$ needs $k = (i - 1)/2$.

### Notes and history

The parity of an integer is one of the oldest notions of arithmetic. The extension of the words even and odd to all semirings is a convention of formal libraries, in which a definition is stated in the largest generality where it makes sense. The last theorem shows the price: outside $\mathbb{Z}$ and its quotients by even numbers, the two notions need not exclude each other.

### Reference

<?reference?>
