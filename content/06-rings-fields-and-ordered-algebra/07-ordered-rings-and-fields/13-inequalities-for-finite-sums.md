---
title: Inequalities for finite sums and Hermite's identity
kind: theory
modules:
  - Mathlib.Algebra.Order.Chebyshev
  - Mathlib.Algebra.Order.Floor.BigOperators
explains:
  E3: [MonovaryOn.sum_mul_sum_le_card_mul_sum, Finset.abs_sum_mul_le_mul_of_abs_sum_range_le, Int.sum_floor_add_div]
  E2: [AntivaryOn.card_mul_sum_le_sum_mul_sum, Multiset.sq_sum_le_card_mul_sum_sq, Finset.sum_mul_le_sum_mul_of_sum_range_le, Finset.sum_mul_le_mul_of_sum_range_le, Finset.mul_le_sum_mul_of_le_sum_range]
  E1: auto
lower:
  AntivaryOn.card_mul_sum_le_sum_mul_sum: "the mirror form of the sum inequality of Chebyshev, with the same proof"
  Multiset.sq_sum_le_card_mul_sum_sq: "a special case of the sum inequality of Chebyshev, stated for multisets"
  Finset.sum_mul_le_sum_mul_of_sum_range_le: "the comparison step of the proof of Abel's inequality"
  Finset.sum_mul_le_mul_of_sum_range_le: "the upper half of Abel's inequality"
  Finset.mul_le_sum_mul_of_le_sum_range: "the lower half of Abel's inequality"
families: []
requires: [V06.C01, V06.C03, V03, V04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Inequalities for finite sums and Hermite's identity

### Overview

Section 4 lists the inequalities for finite sums in the library and gives them with short sketches. This section proves three of them in full. The sum inequality of Chebyshev compares the product of two sums with the sum of the products, when the two sequences vary in the same direction. Abel's inequality bounds a sum $\sum f(i) g(i)$ with a decreasing nonnegative weight $g$ by the partial sums of $f$. Its proof is the summation by parts, the discrete form of the integration by parts. Hermite's identity is an identity for the floor function of Section 3: it writes $\lfloor n x \rfloor$ as a sum of $n$ floors.

The three results use only the rules of computation in a linearly ordered ring from Section 1 and the floor function of Section 3. In this section $R$ is a linearly ordered ring, and $|s|$ is the number of elements of a finite set $s$.

### Definitions

**Definition (Monovarying and antivarying functions).** Let $s$ be a set, and let $f, g : s \to R$. The functions $f$ and $g$ *monovary* on $s$ if $g(i) < g(j)$ implies $f(i) \le f(j)$ for all $i, j \in s$. They *antivary* on $s$ if $g(i) < g(j)$ implies $f(j) \le f(i)$.

Two increasing sequences monovary, and an increasing and a decreasing sequence antivary. The definition asks for less than monotonicity: no order on $s$ is needed, and on the set where $g$ is constant, $f$ is free.

**Definition (Partial sums).** For $f : \mathbb{N} \to R$ and $k \in \mathbb{N}$, the partial sum is $S_k = \sum_{i < k} f(i)$, with $S_0 = 0$.

The partial sums are the tool of Abel's inequality: a sum with large terms of both signs can have small partial sums, as for $f(i) = (-1)^i$.

### Theorems and proofs

**Theorem (Sum inequality of Chebyshev).** Let $s$ be a finite set, and let $f, g : s \to R$ monovary on $s$. Then
$$\Big( \sum_{i \in s} f(i) \Big) \Big( \sum_{i \in s} g(i) \Big) \le |s| \sum_{i \in s} f(i) g(i).$$

*Proof.* Consider the double sum
$$D = \sum_{i \in s} \sum_{j \in s} (f(i) - f(j))(g(i) - g(j)).$$
Each term is nonnegative. If $g(i) < g(j)$, then $f(i) \le f(j)$, and the term is a product of two numbers that are at most $0$. If $g(j) < g(i)$, then $f(j) \le f(i)$, and the term is a product of two numbers that are at least $0$. If $g(i) = g(j)$, the term is $0$. So $D \ge 0$. Expand each term into $f(i) g(i) - f(i) g(j) - f(j) g(i) + f(j) g(j)$ and sum over $i$ and $j$. The first and the last parts give $|s| \sum_i f(i) g(i)$ each, and each of the two middle parts gives $(\sum_i f(i))(\sum_j g(j))$. So
$$D = 2 \Big( |s| \sum_{i \in s} f(i) g(i) - \Big( \sum_{i \in s} f(i) \Big) \Big( \sum_{i \in s} g(i) \Big) \Big).$$
In an ordered ring, $2 y \ge 0$ gives $y \ge 0$, since $y < 0$ gives $y + y < 0$. This is the claim. $\square$

The proof does not use the commutativity of $R$, since the products keep the order $f$ before $g$.

::: mathlib
`MonovaryOn.sum_mul_sum_le_card_mul_sum` · `Mathlib.Algebra.Order.Chebyshev`

The theorem for a `Finset s` and `MonovaryOn f g ↑s`. Mathlib states it for a semiring with `IsStrictOrderedRing` and `ExistsAddOfLE`, so that it also applies to $\mathbb{N}$ and $\mathbb{R}_{\ge 0}$, where there is no subtraction. The form for all of a finite type is `Monovary.sum_mul_sum_le_card_mul_sum` of Section 4.

<?decl MonovaryOn.sum_mul_sum_le_card_mul_sum?>
:::

**Corollary.** If $f$ and $g$ antivary on the finite set $s$, then $|s| \sum_{i \in s} f(i) g(i) \le (\sum_{i \in s} f(i))(\sum_{i \in s} g(i))$.

*Proof.* The same double sum has nonpositive terms now, so the inequality is reversed. $\square$

::: mathlib
`AntivaryOn.card_mul_sum_le_sum_mul_sum` · `Mathlib.Algebra.Order.Chebyshev`

The corollary, with the hypothesis `AntivaryOn f g ↑s`.

<?decl AntivaryOn.card_mul_sum_le_sum_mul_sum?>
:::

**Corollary.** For each finite family $(a_i)$ of elements of $R$ with $n$ members, $(\sum_i a_i)^2 \le n \sum_i a_i^2$.

*Proof.* A function monovaries with itself. Apply the theorem with $f = g = a$. $\square$

::: mathlib
`Multiset.sq_sum_le_card_mul_sum_sq` · `Mathlib.Algebra.Order.Chebyshev`

The corollary for a multiset `m`: `m.sum ^ 2 ≤ m.card * (m.map (· ^ 2)).sum`. The form for a function on a `Finset` is `sq_sum_le_card_mul_sum_sq` of Section 4. The proof lists the members of the multiset, with repetitions, as a finite set.

<?decl Multiset.sq_sum_le_card_mul_sum_sq?>
:::

The next results are about a sum $\sum_{i < n} f(i) g(i)$ with a weight $g$ that decreases. The first step rewrites the sum with the partial sums $S_k$ of $f$.

**Lemma (Summation by parts).** Let $f, g : \mathbb{N} \to R$ and $n \ge 1$. Then
$$\sum_{i < n} f(i) g(i) = S_n \, g(n - 1) + \sum_{i < n - 1} S_{i+1} (g(i) - g(i + 1)).$$

*Proof.* Since $f(i) = S_{i+1} - S_i$, the sum is $\sum_{i < n} S_{i+1} g(i) - \sum_{i < n} S_i g(i)$. In the second sum the term $i = 0$ is $0$, and the shift $i \mapsto i + 1$ makes it $\sum_{i < n - 1} S_{i+1} g(i + 1)$. Take the term $i = n - 1$ out of the first sum, and collect the two sums. $\square$

**Proposition (Comparison of weighted sums).** Let $f, c, g : \mathbb{N} \to R$, and let $T_k$ be the partial sums of $c$. Suppose that $S_k \le T_k$ for each $k \le n$, that $g(i) \ge 0$ for each $i$, and that $g(0) \ge g(1) \ge \dots \ge g(n - 1)$. Then $\sum_{i < n} f(i) g(i) \le \sum_{i < n} c(i) g(i)$.

*Proof.* For $n = 0$ both sides are $0$. For $n \ge 1$, apply the lemma to $f - c$, whose partial sums are $S_k - T_k$:
$$\sum_{i < n} (f(i) - c(i)) g(i) = (S_n - T_n) g(n - 1) + \sum_{i < n - 1} (S_{i+1} - T_{i+1})(g(i) - g(i + 1)).$$
In each term the first factor is at most $0$ and the second factor is at least $0$. So the sum is at most $0$. $\square$

::: mathlib
`Finset.sum_mul_le_sum_mul_of_sum_range_le` · `Mathlib.Algebra.Order.Chebyshev`

The proposition, with the hypotheses `∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i`, `0 ≤ g` and `AntitoneOn g (Set.Iio n)`. The identity of the lemma is `Finset.sum_range_by_parts`, in a form for modules.

<?decl Finset.sum_mul_le_sum_mul_of_sum_range_le?>
:::

**Corollary.** Let $f, g$ be as in the proposition. If $S_k \le M$ for each $k \le n$, then $\sum_{i < n} f(i) g(i) \le M g(0)$. If $m \le S_k$ for each $k \le n$, then $m g(0) \le \sum_{i < n} f(i) g(i)$.

*Proof.* Let $c(0) = M$ and $c(i) = 0$ for $i \ge 1$. Then $T_0 = 0 = S_0$ and $T_k = M$ for $k \ge 1$, so the proposition applies. For $n \ge 1$, $\sum_{i < n} c(i) g(i) = M g(0)$. For $n = 0$ the sum is $0$, and $0 \le M g(0)$ since $M \ge S_0 = 0$. The second claim follows in the same way, with the roles of $f$ and $c$ exchanged. $\square$

::: mathlib
`Finset.sum_mul_le_mul_of_sum_range_le` · `Mathlib.Algebra.Order.Chebyshev`

The upper bound: `(∀ k ≤ n, ∑ i ∈ range k, f i ≤ M) → 0 ≤ g → AntitoneOn g (Set.Iio n) → ∑ i ∈ range n, f i * g i ≤ M * g 0`.

<?decl Finset.sum_mul_le_mul_of_sum_range_le?>
:::

::: mathlib
`Finset.mul_le_sum_mul_of_le_sum_range` · `Mathlib.Algebra.Order.Chebyshev`

The lower bound `m * g 0 ≤ ∑ i ∈ range n, f i * g i`, with the same hypotheses on `g`.

<?decl Finset.mul_le_sum_mul_of_le_sum_range?>
:::

**Theorem (Abel's inequality).** Let $f, g : \mathbb{N} \to R$, let $n \in \mathbb{N}$ and $M \in R$. Suppose that $|S_k| \le M$ for each $k \le n$, that $g(i) \ge 0$ for each $i$, and that $g(0) \ge g(1) \ge \dots \ge g(n - 1)$. Then
$$\Big| \sum_{i < n} f(i) g(i) \Big| \le M g(0).$$

*Proof.* The hypothesis gives $-M \le S_k \le M$ for each $k \le n$. The corollary with the upper bound $M$ gives $\sum_{i<n} f(i) g(i) \le M g(0)$. The corollary with the lower bound $m = -M$ gives $-M g(0) \le \sum_{i<n} f(i) g(i)$. The two inequalities together are the claim. $\square$

The bound does not depend on $n$. This is the base of the convergence tests of Dirichlet and of Abel for series.

::: mathlib
`Finset.abs_sum_mul_le_mul_of_abs_sum_range_le` · `Mathlib.Algebra.Order.Chebyshev`

The statement `(∀ k ≤ n, |∑ i ∈ range k, f i| ≤ M) → 0 ≤ g → AntitoneOn g (Set.Iio n) → |∑ i ∈ range n, f i * g i| ≤ M * g 0`, for a ring with a linear order and `IsOrderedRing`. The hypothesis `0 ≤ g` is on all of $\mathbb{N}$, and the monotonicity is only on the indices below `n`.

<?decl Finset.abs_sum_mul_le_mul_of_abs_sum_range_le?>
:::

**Theorem (Hermite's identity).** Let $K$ be a linearly ordered field with a floor function, let $x \in K$ and $n \in \mathbb{N}$. Then
$$\sum_{i < n} \left\lfloor x + \frac{i}{n} \right\rfloor = \lfloor n x \rfloor.$$

*Proof.* For $n = 0$ both sides are $0$. Let $n \ge 1$. Section 3 shows that $\lfloor y + k \rfloor = \lfloor y \rfloor + k$ for each integer $k$. Put $k = \lfloor x \rfloor$ and $t = x - k$, so that $0 \le t < 1$. Put $r = \lfloor n t \rfloor$. Since $0 \le n t < n$, the integer $r$ satisfies $0 \le r \le n - 1$, and $r \le n t < r + 1$. So for $0 \le i < n$,
$$\frac{r + i}{n} \le t + \frac{i}{n} < \frac{r + i + 1}{n}.$$
If $i \le n - 1 - r$, then $0 \le t + i/n < 1$, and $\lfloor x + i/n \rfloor = k$. If $i \ge n - r$, then $1 \le t + i/n < (2n - 1)/n < 2$, and $\lfloor x + i/n \rfloor = k + 1$. There are exactly $r$ indices $i$ with $n - r \le i \le n - 1$. So the left side is $n k + r$. On the right side, $\lfloor n x \rfloor = \lfloor n t + n k \rfloor = n k + \lfloor n t \rfloor = n k + r$. $\square$

::: mathlib
`Int.sum_floor_add_div` · `Mathlib.Algebra.Order.Floor.BigOperators`

The statement `∑ i ∈ range n, ⌊x + i / n⌋ = ⌊n * x⌋` for a field with a linear order, `IsOrderedRing` and `FloorRing`. The case $n = 0$ needs no hypothesis, since $i / 0 = 0$ in the convention of Mathlib and the sum is empty. The rule for the integer shift is `Int.floor_add_intCast`.

<?decl Int.sum_floor_add_div?>
:::

### Examples

**Example (Chebyshev for three terms).** Let $f = g = (1, 2, 3)$ on $s = \{0, 1, 2\}$. The left side is $6 \cdot 6 = 36$, and the right side is $3 (1 + 4 + 9) = 42$. With $g = (3, 2, 1)$ the functions antivary, and the corollary gives $3 (3 + 4 + 3) = 30 \le 36$.

**Counterexample (Chebyshev needs the hypothesis).** Let $f = (1, 0)$ and $g = (0, 1)$. They antivary and do not monovary. The left side of the theorem is $1 \cdot 1 = 1$, and the right side is $2 (0 + 0) = 0$. So the inequality of the theorem fails.

**Example (An alternating sum).** Let $f(i) = (-1)^i$ and $g(i) = 1/(i + 1)$ in $\mathbb{Q}$. The partial sums of $f$ are $0, 1, 0, 1, \dots$, so $|S_k| \le 1$ for each $k$. The weight $g$ is positive and decreasing. Abel's inequality gives $|1 - 1/2 + 1/3 - \dots \pm 1/n| \le 1$ for each $n$. For $n = 3$ the sum is $5/6$.

**Counterexample (Abel needs a decreasing weight).** Let $f = (-1, 2)$ and $g = (0, 1)$, with $n = 2$. The partial sums are $0, -1, 1$, so $M = 1$ is a bound. The weight is nonnegative and increasing. The sum is $\sum_{i < 2} f(i) g(i) = 2$, and $M g(0) = 0$.

**Example (Hermite's identity).** For $x = 1/3$ and $n = 3$, the left side is $\lfloor 1/3 \rfloor + \lfloor 2/3 \rfloor + \lfloor 1 \rfloor = 1$, and $\lfloor 3 x \rfloor = 1$. For $x = 13/5$ and $n = 2$, the left side is $\lfloor 13/5 \rfloor + \lfloor 31/10 \rfloor = 2 + 3 = 5$, and $\lfloor 26/5 \rfloor = 5$. In the proof, $k = 2$, $t = 3/5$ and $r = \lfloor 6/5 \rfloor = 1$, so exactly one index gives $k + 1$.

### The library around it

The module `Mathlib.Algebra.Order.Chebyshev` has the forms of the sum inequality of Chebyshev for a `Finset` and for a `Fintype`, and the corollaries for squares and powers: `sq_sum_le_card_mul_sum_sq`, `pow_sum_le_card_mul_sum_pow` and `sum_div_card_sq_le_sum_sq_div_card`. Section 4 describes them. The inequality of Cauchy and Schwarz for finite sums is `Finset.sum_mul_sq_le_sq_mul_sq`. Summation by parts is `Finset.sum_range_by_parts`. The predicates `MonovaryOn` and `AntivaryOn` are in `Mathlib.Order.Monotone.Monovary`, with the rearrangement inequality nearby.

The module `Mathlib.Algebra.Order.Floor.BigOperators` also has the integer form of Hermite's identity, `Int.sum_range_add_ediv`: $\sum_{i < n} \lfloor (m + i)/n \rfloor = m$ for an integer $m$ and $n > 0$, with the division of integers that rounds down. Section 6 gives the rest of the floor function.

**Common errors of a learner.**

- `Finset.range k` is $\{0, \dots, k - 1\}$, so the hypotheses of Abel's inequality are on $S_0, \dots, S_n$, and $S_0 = 0$ forces $M \ge 0$.
- The weight in Abel's inequality is evaluated at $0$, not at $n - 1$.

### Exercises

1. (A) Check the sum inequality of Chebyshev for $f = (1, 4, 9)$ and $g = (1, 2, 3)$.
2. (A) Use Hermite's identity with $n = 2$ to show $\lfloor x \rfloor + \lfloor x + 1/2 \rfloor = \lfloor 2x \rfloor$, and check it at $x = 7/10$ and at $x = -7/10$.
3. (B) Derive the corollary on antivarying functions from the theorem, applied to $f$ and $-g$.
4. (B) Let $g : \mathbb{N} \to \mathbb{Q}$ be nonnegative and decreasing. Show that $|\sum_{i < n} (-1)^i g(i)| \le g(0)$ for each $n$.
5. (B) Prove $\lfloor x \rfloor + \lfloor x + 1/3 \rfloor + \lfloor x + 2/3 \rfloor = \lfloor 3 x \rfloor$ directly, by the three cases for $x - \lfloor x \rfloor$.
6. (B) Derive $\sum_{i < n} \lfloor (m + i)/n \rfloor = m$ for $m \in \mathbb{Z}$ and $n \ge 1$ from Hermite's identity with $x = m/n$.
7. (C) Let $f$ and $g$ be strictly increasing on $\{0, \dots, n - 1\}$ with $n \ge 2$. Show that the inequality of Chebyshev is strict. Hint: find a positive term of the double sum.

### Notes and history

The sum inequality is the discrete form of an inequality of Chebyshev for integrals of two monotone functions. Abel used the summation by parts to study power series on the circle of convergence, and the same identity gives the test of Dirichlet for series. Hermite's identity is a classical exercise on the floor function, and the case $n = 2$ is often used in number theory.

### Reference

<?reference?>
