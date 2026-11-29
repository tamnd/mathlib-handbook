---
title: Numbers in a base, the theorem of Lucas and the theorem of Zeckendorf
kind: theory
modules:
  - Mathlib.Data.Nat.Choose.Lucas
  - Mathlib.Data.Nat.Digits.Div
  - Mathlib.Data.Nat.Fib.Zeckendorf
explains:
  E3: [Choose.lucas_theorem, Nat.three_dvd_iff, Nat.zeckendorfEquiv]
  E2: [Choose.choose_modEq_choose_mod_mul_choose_div, Nat.nine_dvd_iff, List.IsZeckendorfRep, Nat.zeckendorf, Nat.greatestFib]
  E1: auto
lower:
  List.IsZeckendorfRep: "the domain of Nat.zeckendorfEquiv"
  Nat.zeckendorf: "the forward map of Nat.zeckendorfEquiv"
  Nat.greatestFib: "the greedy step of Nat.zeckendorf"
families: []
requires: [V01.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Numbers in a base, the theorem of Lucas and the theorem of Zeckendorf

### Overview

A natural number has many representations. In base $10$ it is a list of decimal digits. In base $p$ it is a list of digits from $0$ to $p - 1$. It is also a sum of Fibonacci numbers. This section proves three theorems about such representations. The test of divisibility by $3$ reads the decimal digits. The theorem of Lucas computes $\binom{n}{k}$ modulo a prime $p$ from the base $p$ digits of $n$ and $k$. The theorem of Zeckendorf says that each number is a sum of Fibonacci numbers with indices at least $2$ apart, in exactly one way.

The proofs use the division algorithm and Euclid's lemma, which Chapter 2 proves in Section 1 and Section 2.

### Definitions

**Definition (Digits).** Let $b \geq 2$. The list of digits of $n$ in base $b$ is defined by strong recursion: the list of $0$ is empty, and for $n > 0$ the list of $n$ is $n \bmod b$ followed by the list of $\lfloor n / b \rfloor$. The value of a list $(d_0, d_1, \dots, d_{\ell - 1})$ in base $b$ is $\sum_i d_i b^i$.

The recursion stops, because $\lfloor n / b \rfloor < n$ for $n > 0$ and $b \geq 2$. The first digit of the list is the digit of the units. Each digit is less than $b$, and the last digit is not $0$. The digit sum $s_b(n)$ is the sum of the list. For $b = 10$ write $s(n)$.

**Definition (Congruence modulo m).** Let $m \geq 1$. Two integers $a$ and $c$ are congruent modulo $m$, written $a \equiv c \pmod m$, if $m \mid a - c$.

Chapter 3 treats congruences in full. This section uses only that the relation is an equivalence relation and that congruences can be added and multiplied: $a a' - c c' = a (a' - c') + (a - c) c'$.

**Definition (Zeckendorf list).** The Fibonacci numbers are $F_0 = 0$, $F_1 = 1$ and $F_{k + 2} = F_k + F_{k + 1}$. A Zeckendorf list is a list $(a_1, a_2, \dots, a_r)$ of natural numbers with $a_{j + 1} + 2 \leq a_j$ for each $j < r$, and $a_r \geq 2$ if $r \geq 1$. Its value is $F_{a_1} + \dots + F_{a_r}$.

The conditions exclude the three ways to shorten a sum of Fibonacci numbers: $F_0 = 0$ adds nothing, $F_1 = F_2$ repeats a value, and $F_k + F_{k + 1}$ is the single term $F_{k + 2}$. The empty list is a Zeckendorf list with value $0$.

::: mathlib
`List.IsZeckendorfRep` · `Mathlib.Data.Nat.Fib.Zeckendorf`

The predicate says that the list `l ++ [0]` is a chain for the relation $b + 2 \leq a$. The extra $0$ gives the condition $a_r \geq 2$.

<?decl List.IsZeckendorfRep?>
:::

**Definition (The greedy list).** For $n > 0$, let $g(n)$ be the greatest index $k$ with $F_k \leq n$. The greedy list of $0$ is empty. For $n > 0$, the greedy list of $n$ is $g(n)$ followed by the greedy list of $n - F_{g(n)}$.

The index $g(n)$ exists. An induction gives $F_{m + 2} \geq m + 1$ for each $m$: $F_2 = 1$, $F_3 = 2$, and $F_{m + 4} = F_{m + 2} + F_{m + 3} \geq F_{m + 3} + 1$. So $F_{n + 2} > n$, and only the indices below $n + 2$ can have $F_k \leq n$. Since $F_2 = 1 \leq n$, also $g(n) \geq 2$, so $F_{g(n)} \geq 1$ and the recursion stops.

::: mathlib
`Nat.greatestFib` · `Mathlib.Data.Nat.Fib.Zeckendorf`

The function is defined with `Nat.findGreatest` below $n + 1$, and it has the value $0$ at $n = 0$. The lemmas `Nat.fib_greatestFib_le` and `Nat.lt_fib_greatestFib_add_one` say $F_{g(n)} \leq n < F_{g(n) + 1}$. The greedy list is `Nat.zeckendorf`, with the equation `Nat.zeckendorf_of_pos`.

<?decl Nat.greatestFib?>
:::

**Definition (The Zeckendorf correspondence).** The Zeckendorf correspondence is the map from $\mathbb{N}$ to the set of Zeckendorf lists that sends $n$ to its greedy list. Its inverse sends a list to its value.

The theorem of Zeckendorf below says that the two maps are inverse to each other. The correspondence replaces the powers of a base by the Fibonacci numbers.

::: mathlib
`Nat.zeckendorfEquiv` · `Mathlib.Data.Nat.Fib.Zeckendorf`

The definition is an equivalence `ℕ ≃ {l // l.IsZeckendorfRep}`. Its forward map is `Nat.zeckendorf` with the proof `Nat.isZeckendorfRep_zeckendorf`, and its inverse is `fun l => (l.map Nat.fib).sum`. The two inverse laws are `Nat.sum_zeckendorf_fib` and `Nat.zeckendorf_sum_fib`, the existence and the uniqueness of the theorem.

<?decl Nat.zeckendorfEquiv?>
:::

### Theorems and proofs

#### Divisibility by 3

**Lemma (Value of the digits).** Let $b \geq 2$. The value in base $b$ of the list of digits of $n$ is $n$.

*Proof.* Strong induction on $n$. For $n = 0$ the list is empty, and its value is $0$. Let $n > 0$, $d = n \bmod b$ and $m = \lfloor n / b \rfloor$. The list of $n$ is $d$ followed by the list of $m$. So its value is $d + b \cdot v$, where $v$ is the value of the list of $m$. Since $m < n$, the hypothesis gives $v = m$. So the value is $d + b m = n$, by the division algorithm. $\square$

**Theorem (Divisibility by 3).** For each $n \in \mathbb{N}$, $3 \mid n$ if and only if $3 \mid s(n)$, where $s(n)$ is the sum of the decimal digits of $n$.

*Proof.* Let $(d_0, \dots, d_{\ell - 1})$ be the decimal digits of $n$. By the lemma, $n = \sum_i d_i 10^i$, and $s(n) = \sum_i d_i$. First, $9 \mid 10^i - 1$ for each $i$, by induction: $10^0 - 1 = 0$, and $10^{i + 1} - 1 = 10 (10^i - 1) + 9$. Next, $d_i 10^i \geq d_i$ for each $i$, so $n \geq s(n)$ and
$$n - s(n) = \sum_i d_i (10^i - 1).$$
Each term is a multiple of $9$, so $9 \mid n - s(n)$, and in particular $3 \mid n - s(n)$. Now $n = s(n) + (n - s(n))$. If $3 \mid s(n)$, then $3$ divides the sum $n$. If $3 \mid n$, then $3$ divides the difference $s(n) = n - (n - s(n))$ of two multiples of $3$. $\square$

The same proof gives the test by $9$.

::: mathlib
`Nat.three_dvd_iff` · `Mathlib.Data.Nat.Digits.Div`

The statement is `3 ∣ n ↔ 3 ∣ (Nat.digits 10 n).sum`. The list `Nat.digits 10 n` starts with the digit of the units, and the value lemma is `Nat.ofDigits_digits`. Mathlib proves the test as a case of `Nat.dvd_iff_dvd_digits_sum`, which needs only `10 % 3 = 1`. The test by $9$ is `Nat.nine_dvd_iff`, and the congruence $n \equiv s(n) \pmod 3$ is `Nat.modEq_three_digits_sum`.

<?decl Nat.three_dvd_iff?>
:::

#### The theorem of Lucas

The idea of the proof is a computation with polynomials. Modulo a prime $p$, the polynomial $(1 + X)^p$ is $1 + X^p$. So $(1 + X)^n$ splits by the base $p$ digits of $n$, and the coefficient of $X^k$ splits by the digits of $k$. The proof uses polynomials with integer coefficients and their products. They belong to the volume on rings, and this section needs only the product rule for the coefficients. Two such polynomials $A$ and $B$ are congruent modulo $p$ if each coefficient of $A - B$ is a multiple of $p$.

**Lemma (Prime rows).** Let $p$ be a prime and $0 < k < p$. Then $p \mid \binom{p}{k}$.

*Proof.* The factorial formula of Section 3 gives $\binom{p}{k} \cdot k! \cdot (p - k)! = p!$, and $p$ divides $p!$. Each factor $j$ of $k!$ and of $(p - k)!$ satisfies $1 \leq j < p$, so $p \nmid j$. By the general form of Euclid's lemma (Chapter 2, Section 2), $p$ does not divide $k! (p - k)!$. Then the same lemma gives $p \mid \binom{p}{k}$. $\square$

**Lemma (Products of congruent polynomials).** If $A \equiv B$ and $C \equiv D$ modulo $p$, then $A C \equiv B D$. So $A^q \equiv B^q$ for each $q$. Also $(1 + X)^p \equiv 1 + X^p$.

*Proof.* Write $A C - B D = A (C - D) + (A - B) D$. Each coefficient of $A (C - D)$ is a sum of products of a coefficient of $A$ with a coefficient of $C - D$, and each such product is a multiple of $p$. The same holds for $(A - B) D$. The claim on powers follows by induction on $q$. By the binomial theorem of Section 3, the coefficients of $(1 + X)^p$ are the numbers $\binom{p}{k}$. For $0 < k < p$ they are multiples of $p$ by the first lemma, and the coefficients of $X^0$ and $X^p$ are $1$. $\square$

**Lemma (One digit).** Let $p$ be a prime, $n = q p + r$ and $k = j p + i$ with $0 \leq r, i < p$. Then
$$\binom{n}{k} \equiv \binom{r}{i} \binom{q}{j} \pmod p.$$

*Proof.* By the second lemma,
$$(1 + X)^n = \left((1 + X)^p\right)^q (1 + X)^r \equiv (1 + X^p)^q (1 + X)^r.$$
The coefficient of $X^k$ on the left is $\binom{n}{k}$. On the right, the binomial theorem gives
$$(1 + X^p)^q (1 + X)^r = \sum_{j' = 0}^{q} \sum_{i' = 0}^{r} \binom{q}{j'} \binom{r}{i'} X^{p j' + i'}.$$
The coefficient of $X^k$ is the sum of the terms with $p j' + i' = k$. In each such term $0 \leq i' \leq r < p$. So the uniqueness part of the division algorithm gives $j' = j$ and $i' = i$. If $j \leq q$ and $i \leq r$, there is exactly one term, $\binom{q}{j} \binom{r}{i}$. Otherwise the sum is empty and equals $0$, and $\binom{q}{j} \binom{r}{i} = 0$ too, because $\binom{q}{j} = 0$ for $j > q$ and $\binom{r}{i} = 0$ for $i > r$. Congruent polynomials have congruent coefficients, so the claim holds. $\square$

**Theorem (Lucas).** Let $p$ be a prime and $a \in \mathbb{N}$, and let $n, k < p^a$. Put $n_i = \lfloor n / p^i \rfloor \bmod p$ and $k_i = \lfloor k / p^i \rfloor \bmod p$, the base $p$ digits of $n$ and $k$. Then
$$\binom{n}{k} \equiv \prod_{i = 0}^{a - 1} \binom{n_i}{k_i} \pmod p.$$

*Proof.* First drop the bound on $n$ and $k$, and prove for each $a$ the congruence $(*)$:
$$\binom{n}{k} \equiv \binom{\lfloor n / p^a \rfloor}{\lfloor k / p^a \rfloor} \prod_{i = 0}^{a - 1} \binom{n_i}{k_i} \pmod p.$$
The proof is an induction on $a$. For $a = 0$ the product is empty, and $\lfloor n / 1 \rfloor = n$. For the step, let $N = \lfloor n / p^a \rfloor$ and $K = \lfloor k / p^a \rfloor$. Apply the lemma on one digit to $N$ and $K$:
$$\binom{N}{K} \equiv \binom{N \bmod p}{K \bmod p} \binom{\lfloor N / p \rfloor}{\lfloor K / p \rfloor}.$$
Here $N \bmod p = n_a$ and $K \bmod p = k_a$. Also $\lfloor N / p \rfloor = \lfloor n / p^{a + 1} \rfloor$. To see this, write $n = p^a N + s$ with $s < p^a$ and $N = p M + t$ with $t < p$. Then $n = p^{a + 1} M + (p^a t + s)$, and $p^a t + s \leq p^a (p - 1) + p^a - 1 < p^{a + 1}$, so the uniqueness of the division algorithm gives $\lfloor n / p^{a + 1} \rfloor = M$. The same holds for $k$. Substitute this congruence into $(*)$ for $a$, and use that congruences can be multiplied. This gives $(*)$ for $a + 1$.

Now let $n, k < p^a$. Then $\lfloor n / p^a \rfloor = 0$ and $\lfloor k / p^a \rfloor = 0$, so the first factor of $(*)$ is $\binom{0}{0} = 1$. $\square$

::: mathlib
`Choose.lucas_theorem` · `Mathlib.Data.Nat.Choose.Lucas`

The theorem is an alias of `Choose.choose_modEq_prod_range_choose`. It states the congruence in `ℤ`, as `Int.ModEq` with the notation `[ZMOD ↑p]`, on the casts of the natural numbers. The prime is the instance argument `[Fact (Nat.Prime p)]`, and the digits are written `n / p ^ i % p`. The form in `ℕ` is `Choose.lucas_theorem_nat`, and the lemma on one digit is `Choose.choose_modEq_choose_mod_mul_choose_div`.

<?decl Choose.lucas_theorem?>
:::

#### The theorem of Zeckendorf

**Lemma (Bound for a Zeckendorf list).** Let $(a_1, \dots, a_r)$ be a Zeckendorf list and $m \geq 1$. If $r = 0$, or if $r \geq 1$ and $a_1 < m$, then $F_{a_1} + \dots + F_{a_r} < F_m$.

*Proof.* The Fibonacci numbers increase: $F_{k + 1} \geq F_k$ for each $k$, since $F_1 = F_0 + 1$ and $F_{k + 2} = F_{k + 1} + F_k$. Also $F_m \geq 1$ for $m \geq 1$. Induction on $r$. For $r = 0$ the value is $0 < F_m$. Let $r \geq 1$ and $a = a_1 < m$. The rest $(a_2, \dots, a_r)$ is a Zeckendorf list. Its first entry is at most $a - 2$, so it is less than $a - 1$, and $a - 1 \geq 1$ because $a \geq 2$. The hypothesis for $a - 1$ gives $F_{a_2} + \dots + F_{a_r} < F_{a - 1}$. So the value of the list is less than $F_a + F_{a - 1} = F_{a + 1} \leq F_m$, since $a + 1 \leq m$. $\square$

**Theorem (Zeckendorf).** Each $n \in \mathbb{N}$ is the value of exactly one Zeckendorf list, and this list is the greedy list of $n$.

*Proof.* Existence, by strong induction on $n$. The claim is: the greedy list of $n$ is a Zeckendorf list with value $n$, and its first entry is $g(n)$ if $n > 0$. For $n = 0$ the list is empty. Let $n > 0$ and $k = g(n)$. Then $k \geq 2$ and $F_k \leq n < F_{k + 1}$, because $k$ is the greatest index with $F_k \leq n$ and the Fibonacci numbers increase. Let $n' = n - F_k$. Then $n' < F_{k + 1} - F_k = F_{k - 1}$, and $n' < n$. By the hypothesis, the greedy list of $n'$ is a Zeckendorf list with value $n'$. If $n' > 0$, its first entry $g(n')$ satisfies $F_{g(n')} \leq n' < F_{k - 1}$, so $g(n') < k - 1$, that is $g(n') + 2 \leq k$. So $k$ followed by the greedy list of $n'$ is a Zeckendorf list. Its value is $F_k + n' = n$.

Uniqueness, by induction on the length of a Zeckendorf list $l$ with value $n$. The claim is that $l$ is the greedy list of $n$. If $l$ is empty, then $n = 0$, and the greedy list of $0$ is empty. Let $l = (a, a_2, \dots, a_r)$, and let $l'$ be the rest. Then $n = F_a + v$, where $v$ is the value of $l'$. So $F_a \leq n$, and $n \geq 1$ since $a \geq 2$. The lemma, applied with $m = a + 1$, gives $n < F_{a + 1}$. Each index $m' > a$ has $F_{m'} \geq F_{a + 1} > n$. So $a$ is the greatest index with $F_a \leq n$, that is $a = g(n)$. The greedy list of $n$ is $a$ followed by the greedy list of $n - F_a = v$. By the hypothesis for the shorter list $l'$, the greedy list of $v$ is $l'$. So the greedy list of $n$ is $l$. $\square$

The two parts are the two inverse laws of the correspondence. Existence says that the value of the greedy list of $n$ is $n$. Uniqueness says that the greedy list of the value of $l$ is $l$.

### Examples

**Example (A test by 3 and by 9).** Let $n = 123456789$. The digit sum is $1 + 2 + \dots + 9 = 45$. Both $3$ and $9$ divide $45$, so both divide $n$. Indeed $n = 9 \cdot 13717421$.

**Counterexample (The test fails for 7).** The number $21 = 3 \cdot 7$ has the digit sum $3$, and $7 \nmid 3$. The proof breaks because $7 \nmid 10 - 1$. The digit sum detects a divisor $m$ only when $m \mid 10 - 1$, that is for $m = 1, 3, 9$.

**Example (Lucas for p = 3).** Take $n = 17$ and $k = 8$. In base $3$, $17 = 1 \cdot 9 + 2 \cdot 3 + 2$ and $8 = 0 \cdot 9 + 2 \cdot 3 + 2$. Both are less than $3^3$. The theorem gives
$$\binom{17}{8} \equiv \binom{2}{2} \binom{2}{2} \binom{1}{0} = 1 \pmod 3.$$
Check: $\binom{17}{8} = 24310$, and $24310 = 3 \cdot 8103 + 1$. Now take $n = 10 = 1 \cdot 9 + 0 \cdot 3 + 1$ and $k = 3 = 0 \cdot 9 + 1 \cdot 3 + 0$. The middle factor is $\binom{0}{1} = 0$, so $3 \mid \binom{10}{3} = 120$.

**Example (Odd entries of Pascal's triangle).** For $p = 2$ each factor $\binom{n_i}{k_i}$ is $\binom{0}{0}$, $\binom{1}{0}$, $\binom{1}{1}$ or $\binom{0}{1}$, and only the last is $0$. So $\binom{n}{k}$ is odd if and only if each binary digit $1$ of $k$ is also a digit $1$ of $n$. For $n = 5$, with the digits $1, 0, 1$, the values of $k$ with this property are $0, 1, 4, 5$. Row $5$ is $1, 5, 10, 10, 5, 1$, and its odd entries are at $k = 0, 1, 4, 5$.

**Counterexample (Lucas needs a prime).** Take the base $4$, which is not prime, with $n = 4$ and $k = 2$. The digits are $(0, 1)$ and $(2, 0)$, so the product of the theorem is $\binom{0}{2} \binom{1}{0} = 0$. But $\binom{4}{2} = 6 \not\equiv 0 \pmod 4$. The proof fails at the first lemma: $4 \nmid \binom{4}{2}$.

**Example (Two Zeckendorf lists).** The Fibonacci numbers from $F_2$ are $1, 2, 3, 5, 8, 13, 21, 34, 55, 89$. For $n = 64$, the greedy rule takes $F_{10} = 55$, then $F_6 = 8$ for the rest $9$, then $F_2 = 1$. So the Zeckendorf list of $64$ is $(10, 6, 2)$. For $n = 20$ it takes $F_7 = 13$, then $F_5 = 5$, then $F_3 = 2$, and the list is $(7, 5, 3)$.

**Counterexample (Without the gaps there is no uniqueness).** The number $3$ is $F_4$, and it is also $F_3 + F_2 = 2 + 1$. The list $(4)$ is a Zeckendorf list, but the list $(3, 2)$ has a gap of $1$, so it is not. In the same way $20 = F_7 + F_5 + F_3$ is also $F_6 + F_5 + F_4 + F_3 + F_2 + F_1 = 8 + 5 + 3 + 2 + 1 + 1$, a sum with distinct indices and gaps of $1$. The condition $a_{j + 1} + 2 \leq a_j$ excludes these sums, and the condition $a_r \geq 2$ excludes $F_1$.

### The library around it

The module `Mathlib.Data.Nat.Choose.Lucas` also has `Choose.choose_mul_mul_modEq_choose`: $\binom{p a}{p b} \equiv \binom{a}{b} \pmod p$. The lemma on prime rows is `Nat.Prime.dvd_choose_self`. The general digit test is `Nat.dvd_iff_dvd_digits_sum`, and the bound for a Zeckendorf list is `List.IsZeckendorfRep.sum_fib_lt`.

### Exercises

1. (A) Decide with the digit sum whether $3$ divides $98765$ and $87654$. Find the remainders modulo $9$.
2. (B) Let $b \geq 2$. Prove that $b - 1 \mid n$ if and only if $b - 1 \mid s_b(n)$. *Hint.* Follow the proof of the test by $3$ with $b^i - 1$.
3. (B) Use the theorem of Lucas to show that $\binom{p^a}{k} \equiv 0 \pmod p$ for each prime $p$ and $0 < k < p^a$.
4. (B) Compute $\binom{100}{30} \bmod 7$ with the theorem of Lucas. *Hint.* $100 = 2 \cdot 49 + 0 \cdot 7 + 2$.
5. (B) Find the Zeckendorf lists of $33$ and of $54$ with the greedy rule.
6. (B) Let $k \geq 1$. Prove that the Zeckendorf lists with all entries less than $k$ are exactly the lists of the numbers $n < F_k$. Deduce that there are exactly $F_k$ such lists. *Hint.* Use the bound for a Zeckendorf list and the existence proof.
7. (C) Prove that the number of odd entries in row $n$ of Pascal's triangle is $2^t$, where $t$ is the number of binary digits $1$ of $n$.

### Notes and history

The test by $9$ is the method of casting out nines of school arithmetic. The two theorems carry the names of Édouard Lucas and Édouard Zeckendorf.

### Reference

<?reference?>
