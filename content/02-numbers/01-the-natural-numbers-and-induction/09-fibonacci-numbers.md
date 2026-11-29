---
title: The Fibonacci numbers and their greatest common divisors
kind: theory
modules:
  - Mathlib.Data.Nat.Fib.Basic
explains:
  E3: [Nat.fib, Nat.fib_gcd]
  E2: [Nat.fib_succ_eq_succ_sum, Nat.fib_succ_eq_sum_choose, Nat.fib_two_mul, Nat.fib_two_mul_add_one, Nat.fastFib]
  E1: auto
lower:
  Nat.fib_succ_eq_succ_sum: "a sum identity for Nat.fib, proved by induction from Nat.fib_add_two"
  Nat.fib_succ_eq_sum_choose: "an identity that links Nat.fib with Nat.choose along the diagonals of Pascal's triangle, proved by induction in two steps"
  Nat.fib_two_mul: "the special case of Nat.fib_add with the indices n and n - 1, the even step of Nat.fastFib"
  Nat.fib_two_mul_add_one: "the special case of Nat.fib_add with two equal indices, the odd step of Nat.fastFib"
  Nat.fastFib: "an implementation of Nat.fib by the doubling formulas, equal to it by Nat.fastFib_eq"
families: []
requires: [V01.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Fibonacci numbers and their greatest common divisors

### Overview

The Fibonacci numbers are the simplest sequence defined by a recursion in two steps: each term is the sum of the two terms before it. The sequence starts $0, 1, 1, 2, 3, 5, 8, 13$. It appears in many parts of mathematics. The number of ways to tile a strip of length $n$ with tiles of length $1$ and $2$ is $F_{n + 1}$, the theorem of Zeckendorf in Section 8 writes each number as a sum of Fibonacci numbers, and the ratio $F_{n + 1} / F_n$ tends to the golden ratio.

This section defines the sequence and proves its main arithmetic property, the strong divisibility $\gcd(F_m, F_n) = F_{\gcd(m, n)}$. The proof uses three facts. The first is the addition formula $F_{m + n + 1} = F_m F_n + F_{m + 1} F_{n + 1}$. The second is that two consecutive Fibonacci numbers are coprime. With these two facts, the pair of indices $(m, n)$ follows the steps of Euclid's algorithm, and the pair of values $(F_m, F_n)$ follows the same steps. The third fact is $F_0 = 0$, which ends the algorithm at the correct value.

The addition formula also gives the doubling formulas for $F_{2n}$ and $F_{2n + 1}$. They compute $F_n$ with a number of steps proportional to the number of binary digits of $n$, and Mathlib uses them for the evaluation of `Nat.fib`. The section also proves two sum formulas: a sum of Fibonacci numbers, and a sum of binomial coefficients along a diagonal of Pascal's triangle.

The section needs the recursion of the first section of this chapter and the binomial coefficients of the third section. For the greatest common divisor it uses Euclid's lemma from Chapter 2.

### Definitions

**Definition (Fibonacci numbers).** The Fibonacci numbers are the sequence $(F_n)_{n \in \mathbb{N}}$ of natural numbers with
$$F_0 = 0, \qquad F_1 = 1, \qquad F_{n + 2} = F_n + F_{n + 1}.$$

The recursion theorem of Section 1 gives exactly one such sequence: apply it to the pairs $(F_n, F_{n + 1})$, with the start value $(0, 1)$ and the step $(a, b) \mapsto (b, a + b)$. The first properties follow by induction. Each $F_n$ is at most $F_{n + 1}$, because $F_{n + 2} = F_n + F_{n + 1} \geq F_{n + 1}$. Each $F_n$ with $n \geq 1$ is positive, because $F_1 = F_2 = 1$ and the sequence does not decrease. From $n = 2$ on, the sequence is strictly increasing, because $F_{n + 3} = F_{n + 1} + F_{n + 2}$ and $F_{n + 1} \geq 1$.

::: mathlib
`Nat.fib` · `Mathlib.Data.Nat.Fib.Basic`

Mathlib defines `Nat.fib n` as the first coordinate of the $n$-th iterate of the map $(a, b) \mapsto (b, a + b)$ on the pair $(0, 1)$. This is the construction above, and it takes $n$ steps where the naive recursion takes a number of steps that grows like $F_n$. The recursion is the lemma `Nat.fib_add_two`, with a proof in Section 6 of this chapter. The values are `Nat.fib_zero`, `Nat.fib_one` and `Nat.fib_two`, and the first properties are `Nat.fib_le_fib_succ`, `Nat.fib_pos`, `Nat.fib_mono` and `Nat.fib_strictMonoOn`.

<?decl Nat.fib?>
:::

**Definition (Fast Fibonacci).** For $n \in \mathbb{N}$, the fast Fibonacci pair of $n$ is defined by recursion on the binary digits of $n$. The pair of $0$ is $(0, 1)$. If the pair of $m$ is $(a, b)$, then the pair of $2m$ is $(a (2b - a), a^2 + b^2)$, and the pair of $2m + 1$ is $(a^2 + b^2, b (2a + b))$. The fast Fibonacci number of $n$ is the first coordinate of the pair of $n$.

The doubling formulas below show that the pair of $n$ is $(F_n, F_{n + 1})$. So the fast Fibonacci number is $F_n$, and it needs only about $\log_2 n$ steps.

- `Nat.fastFib`: the fast Fibonacci number, with the pair `Nat.fastFibAux`. The lemma `Nat.fastFibAux_eq` says that the pair of $n$ is $(F_n, F_{n + 1})$, and `Nat.fastFib_eq` says that `Nat.fastFib n = Nat.fib n`.

### Theorems and proofs

#### Two sum formulas

**Proposition.** For each $n$, $F_{n + 1} = 1 + \sum_{k < n} F_k$.

*Proof.* Induction on $n$. For $n = 0$ the sum is empty and $F_1 = 1$. For the step, $F_{n + 2} = F_n + F_{n + 1} = F_n + 1 + \sum_{k < n} F_k = 1 + \sum_{k < n + 1} F_k$. $\square$

- `Nat.fib_succ_eq_succ_sum`: the proposition, as `fib (n + 1) = (∑ k ∈ Finset.range n, fib k) + 1`.

**Proposition (Diagonals of Pascal's triangle).** For each $n$, $F_{n + 1} = \sum_{i + j = n} \binom{i}{j}$, a sum over the pairs $(i, j)$ of natural numbers with $i + j = n$.

*Proof.* Write $S(n)$ for the sum. Then $S(0) = \binom{0}{0} = 1 = F_1$ and $S(1) = \binom{1}{0} + \binom{0}{1} = 1 = F_2$. So it suffices to prove $S(n + 2) = S(n) + S(n + 1)$. In $S(n + 2)$, the term with $j = 0$ is $\binom{n + 2}{0} = 1$, and the term with $i = 0$ and $j = n + 2$ is $0$. Each other term has the form $\binom{i + 1}{j + 1}$ with $i + j = n$, and Pascal's rule gives $\binom{i + 1}{j + 1} = \binom{i}{j} + \binom{i}{j + 1}$. The terms $\binom{i}{j}$ with $i + j = n$ add up to $S(n)$. The terms $\binom{i}{j + 1}$ with $i + j = n$ are the terms of $S(n + 1)$ with a second index at least $1$, so they add up to $S(n + 1) - 1$. So $S(n + 2) = 1 + S(n) + S(n + 1) - 1 = S(n) + S(n + 1)$. $\square$

- `Nat.fib_succ_eq_sum_choose`: the proposition, with the sum over the pairs $(i, j)$ with $i + j = n$, proved by `Nat.twoStepInduction`.

#### The addition formula and the doubling formulas

**Lemma (Addition formula).** For all $m, n \in \mathbb{N}$, $F_{m + n + 1} = F_m F_n + F_{m + 1} F_{n + 1}$.

*Proof.* Induction on $n$, for all $m$ at once. For $n = 0$ the right side is $F_m \cdot 0 + F_{m + 1} \cdot 1 = F_{m + 1}$. For the step, apply the hypothesis to $m + 1$ in place of $m$: $F_{m + n + 2} = F_{m + 1} F_n + F_{m + 2} F_{n + 1}$. Write $F_{m + 2} = F_m + F_{m + 1}$. The right side is then $F_m F_{n + 1} + F_{m + 1} (F_n + F_{n + 1}) = F_m F_{n + 1} + F_{m + 1} F_{n + 2}$, which is the claim for $n + 1$. $\square$

This is `Nat.fib_add`. Section 6 of this chapter states it with the same proof.

**Corollary (Doubling formulas).** For each $n$, $F_{2n + 1} = F_{n + 1}^2 + F_n^2$ and $F_{2n} = F_n (2 F_{n + 1} - F_n)$.

*Proof.* The lemma with $m = n$ gives the first formula. For the second, the case $n = 0$ is $0 = 0$. For $n \geq 1$, the lemma with the indices $n$ and $n - 1$ gives $F_{2n} = F_n F_{n - 1} + F_{n + 1} F_n = F_n (F_{n - 1} + F_{n + 1})$. The recursion gives $F_{n - 1} = F_{n + 1} - F_n$, so $F_{n - 1} + F_{n + 1} = 2 F_{n + 1} - F_n$. The subtraction is a true subtraction in $\mathbb{N}$, because $F_n \leq F_{n + 1}$. $\square$

- `Nat.fib_two_mul_add_one`: the first formula.
- `Nat.fib_two_mul`: the second formula, with the truncated subtraction of `ℕ`.

The proof that the fast Fibonacci pair of $n$ is $(F_n, F_{n + 1})$ is an induction on the binary digits of $n$. The step for $2m$ uses the corollary, and the step for $2m + 1$ uses the first formula and $F_{2m + 2} = F_{2m} + F_{2m + 1} = F_{m + 1} (2 F_m + F_{m + 1})$, which is `Nat.fib_two_mul_add_two`.

#### Strong divisibility

**Lemma (Consecutive Fibonacci numbers are coprime).** For each $n$, $\gcd(F_n, F_{n + 1}) = 1$.

*Proof.* Induction on $n$. For $n = 0$, $\gcd(0, 1) = 1$. For the step, a number divides $F_{n + 1}$ and $F_{n + 2} = F_n + F_{n + 1}$ if and only if it divides $F_{n + 1}$ and $F_n$. So $\gcd(F_{n + 1}, F_{n + 2}) = \gcd(F_{n + 1}, F_n) = 1$. $\square$

**Lemma (Shift).** For all $m, n, q \in \mathbb{N}$, $\gcd(F_m, F_{n + q m}) = \gcd(F_m, F_n)$.

*Proof.* First let $q = 1$. If $n = 0$, both sides are $\gcd(F_m, F_m) = F_m = \gcd(F_m, 0)$. If $n = k + 1$, the addition formula with the indices $k$ and $m$ gives $F_{n + m} = F_k F_m + F_{k + 1} F_{m + 1}$. A common divisor of $F_m$ and $F_{n + m}$ is a common divisor of $F_m$ and $F_{k + 1} F_{m + 1}$, and conversely, because the two numbers differ by a multiple of $F_m$. Let $d$ divide $F_m$ and $F_{k + 1} F_{m + 1}$. Then $d$ is coprime to $F_{m + 1}$ by the previous lemma, because $d$ divides $F_m$. So $d$ divides $F_{k + 1}$ by Euclid's lemma (Chapter 2). Conversely, a common divisor of $F_m$ and $F_{k + 1}$ divides $F_{k + 1} F_{m + 1}$. So $\gcd(F_m, F_{n + m}) = \gcd(F_m, F_{k + 1}) = \gcd(F_m, F_n)$. The general case follows by induction on $q$, because $n + (q + 1) m = (n + q m) + m$. $\square$

In Lean the two lemmas are `Nat.fib_coprime_fib_succ` and `Nat.gcd_fib_add_mul_self`, and the case $q = 1$ is `Nat.gcd_fib_add_self`.

**Theorem (Strong divisibility of the Fibonacci numbers).** For all $m, n \in \mathbb{N}$,
$$F_{\gcd(m, n)} = \gcd(F_m, F_n).$$

*Proof.* Strong induction on $m$, for all $n$ at once. If $m = 0$, then $\gcd(0, n) = n$ and $\gcd(F_0, F_n) = \gcd(0, F_n) = F_n$, so both sides are $F_n$. Let $m > 0$, and suppose the claim for all smaller first indices. Divide $n$ by $m$: $n = r + q m$ with $0 \leq r < m$. A number divides $m$ and $n$ if and only if it divides $r$ and $m$, so $\gcd(m, n) = \gcd(r, m)$. The shift lemma gives $\gcd(F_m, F_n) = \gcd(F_m, F_{r + q m}) = \gcd(F_m, F_r) = \gcd(F_r, F_m)$. Since $r < m$, the hypothesis of the induction for the pair $(r, m)$ gives $\gcd(F_r, F_m) = F_{\gcd(r, m)}$. So $\gcd(F_m, F_n) = F_{\gcd(r, m)} = F_{\gcd(m, n)}$. $\square$

::: mathlib
`Nat.fib_gcd` · `Mathlib.Data.Nat.Fib.Basic`

The statement is `fib (gcd m n) = gcd (fib m) (fib n)`, with no hypotheses. The proof is the induction of Euclid's algorithm on the pair $(m, n)$, with `Nat.gcd_fib_add_mul_self` for the step. The lemma `Nat.isStrongDvdSequence_fib` states the theorem with the predicate `Nat.IsStrongDvdSequence` of Section 6.

<?decl Nat.fib_gcd?>
:::

**Corollary.** If $m \mid n$, then $F_m \mid F_n$.

*Proof.* If $m \mid n$, then $\gcd(m, n) = m$, so $\gcd(F_m, F_n) = F_m$ by the theorem. So $F_m$ divides $F_n$. $\square$

This is `Nat.isDvdSequence_fib`, in the form `IsDvdSequence Nat.fib`.

### Examples

**Example (The first values).** The recursion gives the table below.

| $n$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $F_n$ | $0$ | $1$ | $1$ | $2$ | $3$ | $5$ | $8$ | $13$ | $21$ | $34$ | $55$ | $89$ | $144$ |

Check the sum formula at $n = 6$: $1 + (0 + 1 + 1 + 2 + 3 + 5) = 13 = F_7$. Check the diagonal formula at $n = 5$: the pairs with $i + j = 5$ give $\binom{5}{0} + \binom{4}{1} + \binom{3}{2} + \binom{2}{3} + \binom{1}{4} + \binom{0}{5} = 1 + 4 + 3 + 0 + 0 + 0 = 8 = F_6$. Check the addition formula with $m = 4$ and $n = 5$: $F_4 F_5 + F_5 F_6 = 15 + 40 = 55 = F_{10}$.

**Example (Fast computation of $F_{21}$).** The binary digits of $21$ are $10101$, so the fast pairs go along $1, 2, 5, 10, 21$. The pair of $1 = 2 \cdot 0 + 1$ is $(0^2 + 1^2, 1 \cdot (0 + 1)) = (1, 1)$. The pair of $2$ is $(1 \cdot (2 - 1), 1 + 1) = (1, 2)$. The pair of $5 = 2 \cdot 2 + 1$ is $(1 + 4, 2 \cdot (2 + 2)) = (5, 8)$. The pair of $10$ is $(5 \cdot (16 - 5), 25 + 64) = (55, 89)$. The pair of $21 = 2 \cdot 10 + 1$ is $(55^2 + 89^2, 89 \cdot (110 + 89)) = (10946, 17711)$. So $F_{21} = 10946$ after five steps, where the recursion needs twenty.

**Example (A greatest common divisor).** Take $m = 12$ and $n = 18$. Then $F_{12} = 144$ and $F_{18} = 2584$. Euclid's algorithm gives $2584 = 17 \cdot 144 + 136$, then $144 = 1 \cdot 136 + 8$, then $136 = 17 \cdot 8$. So $\gcd(144, 2584) = 8$. The theorem predicts $F_{\gcd(12, 18)} = F_6 = 8$.

**Counterexample (The start value $F_0 = 0$ is needed).** The Lucas numbers satisfy the same recursion with the start values $L_0 = 2$ and $L_1 = 1$: they are $2, 1, 3, 4, 7, 11, 18$. Consecutive Lucas numbers are coprime, by the proof of the first lemma. But $\gcd(L_3, L_6) = \gcd(4, 18) = 2$, and $L_{\gcd(3, 6)} = L_3 = 4$. The proof of the theorem fails at the base case: $\gcd(L_0, L_n)$ is not $L_n$ in general.

### The library around it

The module `Mathlib.Data.Nat.Fib.Basic` has more order lemmas: `Nat.fib_lt_fib` compares two values for indices from $2$ on, `Nat.le_fib_self` says $n \leq F_n$ for $n \geq 5$, and `Nat.fib_eq_zero` says that $F_n = 0$ only for $n = 0$. The subtraction form of the recursion is `Nat.fib_add_two_sub_fib_add_one`, and `Nat.fib_add_one` is the recursion for $n \neq 0$ in the form $F_{n + 1} = F_{n - 1} + F_n$.

The lemma `Nat.fib_eq_fastFib` says `Nat.fib = Nat.fastFib`. It has the attribute `csimp`, so the compiled code and `#eval` use the fast algorithm for `Nat.fib`. A proof by `decide` still unfolds the definition by iteration.

Section 6 of this chapter treats divisibility sequences, and Section 8 proves the theorem of Zeckendorf with `Nat.greatestFib` and `Nat.zeckendorf`.

### Exercises

1. (A) Compute $F_{14}$ and $F_{15}$ from $F_7 = 13$ and $F_8 = 21$ with the doubling formulas.
2. (A) Prove $\sum_{k \leq n} F_k^2 = F_n F_{n + 1}$ by induction on $n$.
3. (B) Prove that $F_n$ is even if and only if $3 \mid n$. Use the values of $F_n$ modulo $2$, or the theorem and $F_3 = 2$.
4. (B) Let $m \geq 3$. Prove that $F_m \mid F_n$ implies $m \mid n$, with the theorem and the strict monotonicity of the sequence from index $2$.
5. (B) Prove that there are infinitely many primes with the theorem: if $p_1, \dots, p_k$ were all the primes, the numbers $F_{p_1}, \dots, F_{p_k}$ would be pairwise coprime, and each would need a prime factor of its own. Explain why $F_2 = 1$ needs care.
6. (B) For the Lucas numbers of the counterexample, prove $L_n = F_{n - 1} + F_{n + 1}$ for $n \geq 1$, and $F_{2n} = F_n L_n$.
7. (C) Let $m \geq 1$. Prove that the sequence of pairs $(F_n \bmod m, F_{n + 1} \bmod m)$ is periodic from $n = 0$, and conclude that $m$ divides $F_k$ for some $k \geq 1$.

### Notes and history

The sequence is named after Leonardo of Pisa, called Fibonacci, who described it with a problem about the growth of a population of rabbits. The property $\gcd(F_m, F_n) = F_{\gcd(m, n)}$ is called strong divisibility, and a sequence with this property is a strong divisibility sequence. The Lucas numbers and the general sequences $U_n$ with $U_{n + 2} = P U_{n + 1} - Q U_n$ carry the name of Lucas, who studied their divisibility. The doubling formulas are the entries of the square of the matrix with the rows $(F_{n + 1}, F_n)$ and $(F_n, F_{n - 1})$, which is the $n$-th power of the matrix with the rows $(1, 1)$ and $(1, 0)$.

### Reference

<?reference?>
