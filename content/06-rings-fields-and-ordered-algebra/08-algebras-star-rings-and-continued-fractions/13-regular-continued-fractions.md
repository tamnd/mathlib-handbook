---
title: Regular continued fractions
kind: theory
modules:
  - Mathlib.Algebra.ContinuedFractions.Euler
  - Mathlib.Algebra.ContinuedFractions.Basic
  - Mathlib.Algebra.ContinuedFractions.Computation.Approximations
  - Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
explains:
  E3: [ContFract]
  E2: [ContFract.of, SimpContFract.of_isContFract, SimpContFract.IsContFract, "ContFract.convs_eq_convs'", SimpContFract.convs_eq_sum_of_forall_le, "GenContFract.of_one_le_get?_partDen", "GenContFract.convs'", "GenContFract.of_convs_eq_convs'", GenContFract.of_partNum_eq_one, GenContFract.exists_int_eq_of_partDen, "GenContFract.le_of_succ_get?_den", GenContFract.abs_sub_convs_le]
  E1: auto
lower:
  "ContFract.convs_eq_convs'": "the regular case of the agreement of the two convergents, which Section 16 treats"
  ContFract.of: "the regular form of GenContFract.of, by the theorem that the algorithm gives a regular continued fraction"
  "GenContFract.of_one_le_get?_partDen": "the bound on the terms in the proof that the algorithm gives a regular continued fraction"
  "GenContFract.convs'": "the direct value of a finite fraction, a second definition of the convergents of Section 3"
  "GenContFract.of_convs_eq_convs'": "the case of the expansion of the agreement of the two convergents, by the regular case"
  GenContFract.of_partNum_eq_one: "a step of the proof that the algorithm gives a regular continued fraction"
  GenContFract.exists_int_eq_of_partDen: "the terms of the algorithm are floors, so they are integers"
  "GenContFract.le_of_succ_get?_den": "a one line consequence of the recurrence for the denominators"
  GenContFract.abs_sub_convs_le: "the error bound of Section 3 in a general ordered field, with a short proof from the complete quotients"
families: []
requires: [V06.C05, V06.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Regular continued fractions

### Overview

Section 3 develops the algorithm of continued fractions, the convergents $p_n / q_n$ and the determinant identity. Its proofs use one hypothesis on the terms at many places: the terms $a_1, a_2, \dots$ are positive. This section gives a name to the continued fractions with this property, the regular continued fractions, and proves the facts that depend on it. The denominators $q_n$ are positive and grow at least as fast as the Fibonacci numbers. The convergents are the partial sums of an alternating series. The convergents of even index increase, those of odd index decrease, and each infinite regular continued fraction has a value. Last, the algorithm of Section 3 always gives a regular continued fraction. Its terms are integers, its two kinds of convergents agree, and its convergents satisfy the error bound of Section 3 in each ordered field with a floor function.

In Mathlib the regular continued fractions over a field $K$ form the type `ContFract K`.

### Definitions

**Definition (Regular continued fraction).** A regular continued fraction over an ordered field $K$ is a finite or infinite sequence $a_0; a_1, a_2, \dots$ of elements of $K$, with $a_n > 0$ for each $n \ge 1$. Its continuants $p_n, q_n$ are given by the recurrences of Section 3:
$$p_{-2} = 0, \quad p_{-1} = 1, \quad q_{-2} = 1, \quad q_{-1} = 0, \qquad p_n = a_n p_{n-1} + p_{n-2}, \quad q_n = a_n q_{n-1} + q_{n-2},$$
and its $n$-th convergent is $c_n = p_n / q_n$.

The usual case is $K = \mathbb{R}$ with integer terms, $a_0 \in \mathbb{Z}$ and $a_n \ge 1$ for $n \ge 1$. These are the simple continued fractions of Section 3. The definition allows terms in $K$, as Mathlib does, because the algebra of the recurrences does not need integers. In the language of Section 3, a regular continued fraction is a generalized continued fraction whose partial numerators are all $1$ and whose partial denominators are all positive.

The first property is the positivity of the denominators. For $n \ge 0$, $q_n > 0$: indeed $q_0 = a_0 \cdot 0 + 1 = 1$, $q_1 = a_1 > 0$, and $q_n = a_n q_{n-1} + q_{n-2} > 0$ by induction. So each convergent is defined. If the terms are integers, then $q_n \ge q_{n-1} + q_{n-2}$, and $q_n \ge F_{n+1}$ as in Section 3.

::: mathlib
`ContFract` · `Mathlib.Algebra.ContinuedFractions.Basic`

`ContFract K` is the subtype of `SimpContFract K` of the fractions with `SimpContFract.IsContFract`: each partial denominator that exists is positive. A `SimpContFract K` is in turn a `GenContFract K` whose partial numerators are all $1$. The terms are elements of `K`, not integers, and the index of the partial denominators starts at $0$ for the term $a_1$.

<?decl ContFract?>
:::

### Theorems and proofs

**Theorem (Euler's sum).** Let $a_0; a_1, a_2, \dots$ be a regular continued fraction with at least $n + 1$ terms. Then
$$c_n = a_0 + \sum_{i=0}^{n-1} \frac{(-1)^i}{q_i q_{i+1}}.$$

*Proof.* The determinant identity of Section 3 for the index $i + 1$ is $p_{i+1} q_i - p_i q_{i+1} = (-1)^i$. Its proof uses only the recurrences, so it holds over each field. Since $q_i$ and $q_{i+1}$ are positive, division by $q_i q_{i+1}$ gives
$$c_{i+1} - c_i = \frac{(-1)^i}{q_i q_{i+1}}.$$
Sum over $0 \le i \le n - 1$. The left side telescopes to $c_n - c_0$, and $c_0 = p_0 / q_0 = a_0 / 1 = a_0$. $\square$

::: mathlib
`SimpContFract.convs_eq_sum_of_forall_le` · `Mathlib.Algebra.ContinuedFractions.Euler`

The statement is `(↑s).convs n = (↑s).h + ∑ i ∈ Finset.range n, (-1) ^ i / ((↑s).dens i * (↑s).dens (i + 1))` for a `SimpContFract K`. It asks that the fraction does not stop before $n$ and that the denominators up to $n$ are not $0$. For a regular continued fraction the second hypothesis holds by the positivity of $q_m$.

<?decl SimpContFract.convs_eq_sum_of_forall_le?>
:::

**Theorem (Alternation of the convergents).** Let $a_0; a_1, a_2, \dots$ be a regular continued fraction. For $n \ge 2$,
$$p_n q_{n-2} - p_{n-2} q_n = (-1)^n a_n, \qquad c_n - c_{n-2} = \frac{(-1)^n a_n}{q_n q_{n-2}}.$$
So $c_0 < c_2 < c_4 < \dots$ and $c_1 > c_3 > c_5 > \dots$, and $c_{2j} < c_{2k+1}$ for all $j, k$ for which the convergents exist.

*Proof.* Put the recurrences for $p_n$ and $q_n$ into the left side:
$$(a_n p_{n-1} + p_{n-2}) q_{n-2} - p_{n-2} (a_n q_{n-1} + q_{n-2}) = a_n (p_{n-1} q_{n-2} - p_{n-2} q_{n-1}).$$
The determinant identity for the index $n - 1$ gives $p_{n-1} q_{n-2} - p_{n-2} q_{n-1} = (-1)^{n-2} = (-1)^n$. This is the first formula. Divide it by $q_n q_{n-2} > 0$ to get the second. Since $a_n > 0$, the difference $c_n - c_{n-2}$ is positive for even $n$ and negative for odd $n$. This gives the two monotone chains.

By the proof of Euler's sum, $c_{i+1} - c_i = (-1)^i / (q_i q_{i+1})$. So $c_{2k} < c_{2k+1}$ and $c_{2j} < c_{2j-1}$ for $j \ge 1$. Let $j, k$ be given. If $j \le k$, then $c_{2j} \le c_{2k} < c_{2k+1}$. If $j > k$, then $2j - 1 \ge 2k + 1$, and $c_{2j} < c_{2j-1} \le c_{2k+1}$. $\square$

**Theorem (Infinite regular continued fractions converge).** Let $a_0 \in \mathbb{Z}$ and $a_1, a_2, \dots$ be an infinite sequence of positive integers. Then the convergents $c_n$ have a limit $x \in \mathbb{R}$, and $c_{2j} < x < c_{2k+1}$ for all $j, k$.

*Proof.* By the last theorem, the sequence $(c_{2j})$ increases and is bounded above by $c_1$, and $(c_{2k+1})$ decreases and is bounded below by $c_0$. By the completeness of $\mathbb{R}$, they have limits $x_e \le x_o$. For each $m$,
$$0 \le x_o - x_e \le c_{2m+1} - c_{2m} = \frac{1}{q_{2m} q_{2m+1}} \le \frac{1}{F_{2m+1} F_{2m+2}}.$$
The right side tends to $0$, so $x_e = x_o$. Call this limit $x$. Then $c_n \to x$, since both subsequences tend to $x$. The inequalities are strict because the chains are strictly monotone. $\square$

**Theorem (The algorithm gives a regular continued fraction).** Let $K$ be an ordered field with a floor function and $v \in K$. The terms $a_0, a_1, \dots$ of the algorithm of Section 3 applied to $v$ satisfy $a_n \ge 1$ for $n \ge 1$. So they form a regular continued fraction.

*Proof.* Let $n \ge 0$ and suppose the algorithm does not stop at step $n$. Then $x_n \ne \lfloor x_n \rfloor$, and $0 \le x_n - \lfloor x_n \rfloor < 1$ by the definition of the floor. So $0 < x_n - a_n < 1$, and $x_{n+1} = 1/(x_n - a_n) > 1$. Then $a_{n+1} = \lfloor x_{n+1} \rfloor \ge 1$, since $1 \le x_{n+1}$ and the floor is monotone with $\lfloor 1 \rfloor = 1$. The partial numerators are $1$ by construction. $\square$

::: mathlib
`SimpContFract.of_isContFract` · `Mathlib.Algebra.ContinuedFractions.Computation.Approximations`

The statement `(SimpContFract.of v).IsContFract` for `v : K` in a linearly ordered field with `[FloorRing K]`. With it, `ContFract.of v` is the expansion of `v` as an element of `ContFract K`. The bound $a_n \ge 1$ itself is `GenContFract.of_one_le_get?_partDen`.

<?decl SimpContFract.of_isContFract?>
:::

The expansion of $v$ has more properties than regularity. The next statements give them.

- `ContFract.of`: the expansion of `v` as an element of `ContFract K`, by the theorem above.
- `GenContFract.of_one_le_get?_partDen`: each partial denominator of `GenContFract.of v` is at least $1$.

**Definition (Values of a fraction).** Let $h; (a_0, b_0), (a_1, b_1), \dots$ be a generalized continued fraction. Its *$n$-th value* is the value of the finite fraction $h + a_0 / (b_0 + a_1 / (b_1 + \cdots + a_{n-1} / b_{n-1}))$, computed from the inside out.

*Proof idea.* The value is a fold over the first $n$ pairs, from the last pair to the first. It needs no continuants, so it can differ from the convergent $p_n / q_n$ when a denominator is $0$ on the way.

::: mathlib
`GenContFract.convs'` · `Mathlib.Algebra.ContinuedFractions.Basic`

`g.convs' n : K` is the $n$-th value, and `g.convs : Stream' K` is the sequence of the convergents $p_n / q_n$ of Section 3.

<?decl GenContFract.convs'?>
:::

**Proposition (The two convergents of the expansion).** For each $v \in K$, the convergents $p_n / q_n$ of the expansion of $v$ equal its $n$-th values, for each $n$.

*Proof.* By the theorem above, the expansion is a regular continued fraction. For a regular continued fraction, the two convergents agree by `ContFract.convs_eq_convs'`, which is the theorem on convergents as values of Section 3. $\square$

- `GenContFract.of_convs_eq_convs'`: the equality `(GenContFract.of v).convs = (GenContFract.of v).convs'`.

**Proposition (Integer terms).** Each partial numerator of the expansion of $v$ is $1$, and each partial denominator is the image of an integer.

*Proof.* The pair of index $n$ is $(1, \lfloor x_{n+1} \rfloor)$, with $x_{n+1}$ the complete quotient. The floor is an integer. $\square$

- `GenContFract.of_partNum_eq_one`: a partial numerator `a` of `GenContFract.of v` is `1`.
- `GenContFract.exists_int_eq_of_partDen`: a partial denominator `b` of `GenContFract.of v` is `↑z` for some `z : ℤ`.

**Proposition (Growth of the denominators).** If $b$ is the partial denominator of index $n$ of the expansion of $v$, then $b q_n \le q_{n+1}$.

*Proof.* The recurrence gives $q_{n+1} = b q_n + q_{n-1}$, and $q_{n-1} \ge 0$. $\square$

- `GenContFract.le_of_succ_get?_den`: the inequality `b * (GenContFract.of v).dens n ≤ (GenContFract.of v).dens (n + 1)`.

**Theorem (Error bound).** Let $K$ be an ordered field with a floor function and $v \in K$. If the expansion of $v$ does not stop at $n$, then
$$\left| v - \frac{p_n}{q_n} \right| \le \frac{1}{q_n q_{n+1}}.$$

*Proof.* Section 3 gives $v = [a_0; a_1, \dots, a_n, x_{n+1}]$, so $v = (x_{n+1} p_n + p_{n-1}) / (x_{n+1} q_n + q_{n-1})$ by the recurrences. The determinant identity then gives $v - p_n / q_n = \pm 1 / (q_n (x_{n+1} q_n + q_{n-1}))$. Since $x_{n+1} \ge a_{n+1}$, the second factor is at least $a_{n+1} q_n + q_{n-1} = q_{n+1}$. $\square$

::: mathlib
`GenContFract.abs_sub_convs_le` · `Mathlib.Algebra.ContinuedFractions.Computation.Approximations`

The hypothesis is `¬(GenContFract.of v).TerminatedAt n`, and the bound is `1 / (dens n * dens (n + 1))`. The proof needs no completeness, so it holds in each ordered field with `[FloorRing K]`.

<?decl GenContFract.abs_sub_convs_le?>
:::

### Examples

**Example (Euler's sum for $415/93$).** Section 3 gives $415/93 = [4; 2, 6, 7]$ with $q_0, q_1, q_2, q_3 = 1, 2, 13, 93$. Euler's sum is
$$4 + \frac{1}{1 \cdot 2} - \frac{1}{2 \cdot 13} + \frac{1}{13 \cdot 93} = 4 + \frac{6}{13} + \frac{1}{1209} = 4 + \frac{559}{1209} = 4 + \frac{43}{93} = \frac{415}{93},$$
since $559 = 13 \cdot 43$ and $1209 = 13 \cdot 93$.

**Example (The convergents of $\sqrt 2$).** For $[1; 2, 2, 2, \dots]$ the convergents are $1, \frac{3}{2}, \frac{7}{5}, \frac{17}{12}, \frac{41}{29}, \dots$. The theorem on alternation gives $1 < \frac{7}{5} < \frac{41}{29} < \dots < \sqrt 2 < \dots < \frac{17}{12} < \frac{3}{2}$. For instance $c_3 - c_1 = \frac{17}{12} - \frac{3}{2} = -\frac{1}{12}$, and the formula gives $(-1)^3 a_3 / (q_3 q_1) = -2 / (12 \cdot 2) = -\frac{1}{12}$.

**Example (The golden ratio).** For $[1; 1, 1, \dots]$ the denominators are $q_n = F_{n+1}$, the Fibonacci numbers. Euler's sum and the limit theorem give
$$\frac{1 + \sqrt 5}{2} = 1 + \frac{1}{1 \cdot 1} - \frac{1}{1 \cdot 2} + \frac{1}{2 \cdot 3} - \frac{1}{3 \cdot 5} + \cdots.$$

**Counterexample (A zero term).** The sequence $1; 0, 1$ is not regular, since $a_1 = 0$. Here $q_1 = a_1 q_0 + q_{-1} = 0$, so the convergent $c_1 = p_1 / q_1$ is not defined, and Euler's sum has the term $1/(q_0 q_1)$ with a zero denominator. The value $1 + 1/(0 + 1/1) = 2$ still exists, but the theorems of this section do not apply.

### The library around it

The basic file `Mathlib.Algebra.ContinuedFractions.Basic` defines the three levels `GenContFract`, `SimpContFract` and `ContFract`, with coercions from each level to the one above. The predicate `SimpContFract.IsContFract` asks for positive partial denominators, and `GenContFract.IsSimpContFract` asks for partial numerators equal to $1$. The algorithm gives an element of each level: `GenContFract.of`, `SimpContFract.of` and `ContFract.of`. The proofs that the algorithm lands in the smaller levels are `GenContFract.of_isSimpContFract` and `SimpContFract.of_isContFract`, with `GenContFract.of_partNum_eq_one` for the numerators.

For a regular continued fraction the two ways to compute a convergent agree with no hypothesis: `ContFract.convs_eq_convs'` says that the convergents `convs` from the continuants equal the values `convs'` of the finite fractions. This is the theorem "Convergents as values" of Section 3. The determinant identity `SimpContFract.determinant` holds already for simple continued fractions, and Euler's sum `SimpContFract.convs_eq_sum_of_forall_le` is its telescoped form.

**Common errors of a learner.**

- An element `c : ContFract K` is a pair of a simple continued fraction and a proof. Coerce it twice, `(↑↑c : GenContFract K)`, to use the lemmas on generalized continued fractions.
- The index of `partDens` starts at $0$ for the term $a_1$, but the index of `dens` starts at $0$ for $q_0$.

### Exercises

1. (A) Compute $p_n$, $q_n$ and $c_n$ for $[2; 1, 2, 1, 1, 4]$, and check Euler's sum for $n = 5$.
2. (A) Check the alternation formula for $n = 2$ and $n = 3$ on the fraction $415/93 = [4; 2, 6, 7]$.
3. (B) Show that $[a_0; a_1, \dots, a_n] = [a_0; a_1, \dots, a_n - 1, 1]$ when $a_n > 1$ is an integer, and that the two expansions have the same convergents up to the index $n - 1$.
4. (B) Let $a_0; a_1, a_2, \dots$ be a regular continued fraction over $\mathbb{R}$ with real terms. Show that $q_n \ge 1$ need not hold, and that the convergents still alternate.
5. (B) Show that $\frac{1 + \sqrt 5}{2}$ lies strictly between $F_{2k+2}/F_{2k+1}$ and $F_{2k+3}/F_{2k+2}$ for each $k \ge 0$.
6. (C) Let $x$ be the value of an infinite regular continued fraction with integer terms. Show that $x$ is irrational. Hint: use $|x - c_n| < 1/(q_n q_{n+1})$ and write $x = a/b$.

### Notes and history

The series form of the convergents carries the name of Euler, and the file `Euler` of Mathlib takes its name from it. The word "regular" for the continued fractions with partial numerators $1$ and positive partial denominators follows the books of Perron, *Die Lehre von den Kettenbrüchen*, and of Khinchin, *Continued Fractions*. Both books prove the convergence theorem of this section.

### Reference

<?reference?>
