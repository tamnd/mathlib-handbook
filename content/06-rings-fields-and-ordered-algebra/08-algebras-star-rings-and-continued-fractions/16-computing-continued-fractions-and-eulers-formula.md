---
title: Computing continued fractions and Euler's formula
kind: theory
modules:
  - Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
  - Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
  - Mathlib.Algebra.ContinuedFractions.Computation.Translations
  - Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv
  - Mathlib.Algebra.ContinuedFractions.Euler
explains:
  E3: [GenContFract.convs_euler]
  E2: [GenContFract.compExactValue, GenContFract.compExactValue_correctness_of_stream_eq_some, GenContFract.of_correctness_of_terminatedAt, GenContFract.coe_of_rat_eq, GenContFract.IntFractPair.succ_nth_stream_eq_none_iff, GenContFract.IntFractPair.succ_nth_stream_eq_some_iff, "GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero", "GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream", "GenContFract.convs_eq_convs'", GenContFract.IsEuler, GenContFract.euler, GenContFract.toEuler, GenContFract.convs_toEuler]
  E1: auto
lower:
  GenContFract.compExactValue: "an auxiliary value for the correctness proof of the algorithm; it is the formula for the convergents of Section 3"
  GenContFract.compExactValue_correctness_of_stream_eq_some: "the theorem on convergents as values of Section 3, at the complete quotient of each step"
  GenContFract.of_correctness_of_terminatedAt: "a short corollary of the exact value at each step; Section 3 proves the finite case with full detail"
  GenContFract.coe_of_rat_eq: "a transfer lemma from the rationals to a general field; its proof is a direct induction"
  GenContFract.IntFractPair.succ_nth_stream_eq_none_iff: "the unfolded definition of the stream of the algorithm"
  GenContFract.IntFractPair.succ_nth_stream_eq_some_iff: "the unfolded definition of the stream of the algorithm"
  "GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero": "an index lemma between the stream and the pairs of the expansion"
  "GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream": "an index lemma between the stream and the pairs of the expansion"
  "GenContFract.convs_eq_convs'": "the agreement of two definitions of the same value; the proof is a computation by induction"
  GenContFract.IsEuler: "a predicate for the form of the main theorem; the theorem is the main result"
  GenContFract.euler: "the fraction in the statement of the main theorem"
  GenContFract.toEuler: "a construction from the determinant identity; it only rewrites a fraction in the form of the main theorem"
  GenContFract.convs_toEuler: "a consequence of the main theorem and the determinant identity"
families: []
requires: [V06.C03, V06.C07, V03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Computing continued fractions and Euler's formula

### Overview

This section follows the algorithm of Section 3 into the library. It states the recursion of the stream of integer and fractional parts, proves that the value is exact at each step, and compares the two definitions of the convergents in Mathlib. The main theorem is Euler's continued fraction formula. It writes the partial sums of a series
$$h + \rho_0 + \rho_0 \rho_1 + \rho_0 \rho_1 \rho_2 + \cdots$$
as the convergents of one continued fraction. With the determinant identity, each continued fraction with nonzero denominators has this form.

In this section $K$ is a field with a linear order that makes it a strict ordered ring, and with a floor function, as in Chapter 7. For the algorithm on $x \in K$ the notation of Section 3 stays: $x_0 = x$, $a_n = \lfloor x_n \rfloor$, $x_{n+1} = 1/(x_n - a_n)$, and $p_n / q_n$ is the $n$-th convergent. Also $r_n = x_n - a_n$ is the fractional part at step $n$, so $0 \le r_n < 1$, and the algorithm stops at step $n$ when $r_n = 0$.

For a generalized continued fraction with head $h$ and pairs $(a_0, b_0), (a_1, b_1), \dots$, the continuants are
$$A_{-1} = 1, \quad B_{-1} = 0, \quad A_0 = h, \quad B_0 = 1,$$
$$A_{n+1} = b_n A_n + a_n A_{n-1}, \qquad B_{n+1} = b_n B_n + a_n B_{n-1},$$
as long as the pair $(a_n, b_n)$ exists. After the last pair the continuants stay constant. The $n$-th convergent is $C_n = A_n / B_n$. It uses the pairs of index below $n$. For the expansion of $x$ the pairs are $(1, a_{n+1})$, and then $A_n = p_n$ and $B_n = q_n$.

### Definitions

**Definition (Exact value).** Let $(P', Q')$ and $(P, Q)$ be two pairs of elements of $K$, and let $r \in K$. The *exact value* of these data is $P / Q$ if $r = 0$, and otherwise
$$\frac{r^{-1} P + P'}{r^{-1} Q + Q'}.$$

The second formula is the value of one more step of the recurrence, with the partial numerator $1$ and the partial denominator $r^{-1}$. When $(P', Q') = (p_{n-1}, q_{n-1})$, $(P, Q) = (p_n, q_n)$ and $r = r_n$, it is the formula of Section 3 for $[a_0; a_1, \dots, a_n, t]$ with $t = r_n^{-1} = x_{n+1}$.

::: mathlib
`GenContFract.compExactValue` · `Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating`

`GenContFract.compExactValue pconts conts fr` is `conts.a / conts.b` if `fr = 0`. Otherwise it applies `GenContFract.nextConts 1 fr⁻¹ pconts conts` and divides the two parts of the result. The pairs `pconts` and `conts` hold two consecutive continuants.

<?decl GenContFract.compExactValue?>
:::

**Definition (Euler continued fraction).** Let $h \in K$ and let $\rho_0, \rho_1, \rho_2, \dots$ be a finite or infinite sequence in $K$. The *Euler continued fraction* of $h$ and $\rho$ has head $h$, first pair $(\rho_0, 1)$, and pair $(-\rho_n, 1 + \rho_n)$ at each index $n \ge 1$:
$$h + \cfrac{\rho_0}{1 - \cfrac{\rho_1}{1 + \rho_1 - \cfrac{\rho_2}{1 + \rho_2 - \cdots}}}$$
It has a pair at index $n$ exactly when $\rho_n$ exists. A generalized continued fraction is an *Euler fraction* if its first pair has $b_0 = 1$ and each later pair has $a_n + b_n = 1$.

The Euler continued fraction of $h$ and $\rho$ is an Euler fraction, since $-\rho_n + (1 + \rho_n) = 1$. Conversely, an Euler fraction is the Euler continued fraction of its head and of $\rho_0 = a_0$, $\rho_n = -a_n$ for $n \ge 1$.

::: mathlib
`GenContFract.euler` · `Mathlib.Algebra.ContinuedFractions.Euler`

`GenContFract.euler h ρ` takes `ρ : Stream'.Seq K`, a finite or infinite sequence, and maps the pair of index `0` to `⟨ρ₀, 1⟩` and the pair of index `n + 1` to `⟨-ρₙ₊₁, 1 + ρₙ₊₁⟩`. The fraction terminates at `n` exactly when `ρ` does (`GenContFract.terminatedAt_euler`).

<?decl GenContFract.euler?>
:::

::: mathlib
`GenContFract.IsEuler` · `Mathlib.Algebra.ContinuedFractions.Euler`

`g.IsEuler` says that for each pair `⟨aₙ, bₙ⟩` of index `n` of `g`, `bₙ = 1` if `n = 0` and `aₙ + bₙ = 1` otherwise. The lemma `GenContFract.isEuler_iff_exists_euler` says that `g.IsEuler` holds exactly when `g = GenContFract.euler g.h ρ` for some `ρ`.

<?decl GenContFract.IsEuler?>
:::

**Definition (Euler transform).** Let $g$ be a generalized continued fraction with head $h$, pairs $(a_n, b_n)$ and denominators $B_n$. Its *Euler transform* is the Euler continued fraction of $h$ and the sequence
$$\rho_0 = \frac{a_0}{b_0}, \qquad \rho_n = -\frac{a_n B_{n-1}}{B_{n+1}} \quad (n \ge 1),$$
which has the same length as the sequence of pairs of $g$.

The choice of $\rho_n$ comes from the determinant identity.

::: mathlib
`GenContFract.toEuler` · `Mathlib.Algebra.ContinuedFractions.Euler`

`g.toEuler` is `GenContFract.euler g.h ρ`, where `ρ` is the sequence of the definition, written with `g.dens`. The lemma `GenContFract.IsEuler.toEuler` says that the transform does not change an Euler fraction.

<?decl GenContFract.toEuler?>
:::

### Theorems and proofs

**Proposition (Recursion of the stream).** Let $x \in K$, and let $s_n$ be the pair $(a_n, r_n)$ when the algorithm reaches step $n$, and nothing otherwise. Then $s_0 = (\lfloor x \rfloor, x - \lfloor x \rfloor)$. The pair $s_{n+1}$ is missing exactly when $s_n$ is missing or $r_n = 0$. If $s_{n+1}$ exists, then $s_n$ exists, $r_n \ne 0$, and $s_{n+1} = (\lfloor r_n^{-1} \rfloor, r_n^{-1} - \lfloor r_n^{-1} \rfloor)$.

*Proof.* This is the definition of the algorithm: step $n + 1$ is reached exactly when step $n$ is reached and does not stop, and then $x_{n+1} = r_n^{-1}$. $\square$

::: mathlib
`GenContFract.IntFractPair.succ_nth_stream_eq_none_iff` · `Mathlib.Algebra.ContinuedFractions.Computation.Translations`

`GenContFract.IntFractPair.stream v` is the stream of the proposition, with values in `Option (IntFractPair K)`. A pair has the fields `b` (the integer part, in `ℤ`) and `fr` (the fractional part). The lemma says `stream v (n + 1) = none ↔ stream v n = none ∨ ∃ ifp, stream v n = some ifp ∧ ifp.fr = 0`.

<?decl GenContFract.IntFractPair.succ_nth_stream_eq_none_iff?>
:::

::: mathlib
`GenContFract.IntFractPair.succ_nth_stream_eq_some_iff` · `Mathlib.Algebra.ContinuedFractions.Computation.Translations`

The lemma says that `stream v (n + 1) = some ifp_succ_n` holds exactly when there is `ifp_n` with `stream v n = some ifp_n`, `ifp_n.fr ≠ 0` and `IntFractPair.of ifp_n.fr⁻¹ = ifp_succ_n`. Here `IntFractPair.of y` is the pair of `⌊y⌋` and `Int.fract y`.

<?decl GenContFract.IntFractPair.succ_nth_stream_eq_some_iff?>
:::

The expansion `GenContFract.of x` reads its pairs from this stream with a shift of one. Its head is $a_0$, and its pair of index $n$ is $(1, a_{n+1})$. So the pair of index $n$ exists exactly when the stream reaches step $n + 1$, and the expansion terminates at $n$ exactly when $s_{n+1}$ is missing.

::: mathlib
`GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream` · `Mathlib.Algebra.ContinuedFractions.Computation.Translations`

If `stream v (n + 1) = some ifp_succ_n`, then `(of v).s.get? n = some ⟨1, ifp_succ_n.b⟩`. The partial denominator is the integer part `ifp_succ_n.b`, cast to `K`.

<?decl GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream?>
:::

::: mathlib
`GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero` · `Mathlib.Algebra.ContinuedFractions.Computation.Translations`

The same pair from step `n`: if `stream v n = some ifp_n` and `ifp_n.fr ≠ 0`, then `(of v).s.get? n = some ⟨1, (IntFractPair.of ifp_n.fr⁻¹).b⟩`, that is, $(1, \lfloor r_n^{-1} \rfloor)$.

<?decl GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero?>
:::

**Theorem (Exact value at each step).** Let $x \in K$, and suppose that the algorithm reaches step $n$. Then $x$ is the exact value of $(p_{n-1}, q_{n-1})$, $(p_n, q_n)$ and $r_n$. That is, $x = p_n / q_n$ if $r_n = 0$, and otherwise
$$x = \frac{r_n^{-1} p_n + p_{n-1}}{r_n^{-1} q_n + q_{n-1}}.$$

*Proof.* The proof of the theorem on convergents as values in Section 3 uses only the field operations and $t > 0$, so it holds in $K$. If $r_n = 0$, then $x_n = a_n$, so $x = [a_0; a_1, \dots, a_n] = p_n / q_n$. If $r_n \ne 0$, then $x_{n+1} = r_n^{-1}$ and $x = [a_0; a_1, \dots, a_n, x_{n+1}]$. The theorem of Section 3 with $n + 1$ in place of $n$ and $t = x_{n+1} > 0$ gives the formula. $\square$

::: mathlib
`GenContFract.compExactValue_correctness_of_stream_eq_some` · `Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating`

If `stream v n = some ifp_n`, then `v = compExactValue ((of v).contsAux n) ((of v).contsAux (n + 1)) ifp_n.fr`. Here `contsAux (n + 1)` is the continuant pair $(p_n, q_n)$ and `contsAux n` is $(p_{n-1}, q_{n-1})$, with `contsAux 0 = ⟨1, 0⟩`.

<?decl GenContFract.compExactValue_correctness_of_stream_eq_some?>
:::

**Corollary (A finite expansion is exact).** If the expansion of $x$ terminates at $n$, then $x = C_n = p_n / q_n$.

*Proof.* Termination at $n$ means that $s_{n+1}$ is missing. By the recursion of the stream, either $s_n$ is missing or $r_n = 0$. In the second case the theorem gives $x = p_n / q_n$. In the first case $n \ge 1$, since $s_0$ always exists, and the expansion terminates at $n - 1$. Induction on $n$ gives $x = C_{n-1}$, and $C_n = C_{n-1}$ since the convergents are constant after termination. $\square$

::: mathlib
`GenContFract.of_correctness_of_terminatedAt` · `Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating`

The statement is `(of v).TerminatedAt n → v = (of v).convs n`. The form with the stream is `GenContFract.of_correctness_of_nth_stream_eq_none`, and `GenContFract.of_correctness_of_terminates` and `GenContFract.of_correctness_atTop_of_terminates` drop the index.

<?decl GenContFract.of_correctness_of_terminatedAt?>
:::

**Proposition (Expansions of rationals in $K$).** Let $q \in \mathbb{Q}$, and let $x$ be the image of $q$ in $K$. Then for each $n$ the stream of $x$ at step $n$ is the image of the stream of $q$ at step $n$. In particular the expansion of $x$ in $K$ is the image of the expansion of $q$ in $\mathbb{Q}$.

*Proof.* The map $\mathbb{Q} \to K$ is an injective ring homomorphism that respects the order. For $m \in \mathbb{Z}$, $m \le q$ holds in $\mathbb{Q}$ exactly when it holds in $K$, so the floor of the image of $q$ is $\lfloor q \rfloor$. The map also respects differences and inverses, and an image is $0$ only for $0$. So induction on $n$ with the recursion of the stream gives the first claim. The pairs of the expansion are read from the stream, so the second claim follows. $\square$

So the expansion of $x$ terminates exactly when the expansion of $q$ terminates, and the theorem of Section 3 on rational numbers holds in each $K$ of this section. Its proof in Section 3 runs the Euclidean algorithm in $\mathbb{Q}$. For the other direction, a finite expansion of $x$ gives $x = C_n$, and $C_n$ is built from integers by field operations.

::: mathlib
`GenContFract.coe_of_rat_eq` · `Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat`

If `v = (q : K)`, then the fraction with head `((of q).h : K)` and pairs `(of q).s` mapped by `Rat.cast` is `of v`. The step for the stream is `GenContFract.IntFractPair.coe_stream_nth_rat_eq`. The theorem of Section 3, `GenContFract.terminates_iff_rat`, combines this lemma with `GenContFract.terminates_of_rat` and `GenContFract.exists_rat_eq_of_terminates`.

<?decl GenContFract.coe_of_rat_eq?>
:::

**Proposition (Recurrence and direct value).** Let $g$ be a generalized continued fraction, and suppose that $a_m > 0$ and $b_m > 0$ for each pair of index $m < n$. Then $C_n$ equals the direct value
$$h + \cfrac{a_0}{b_0 + \cfrac{a_1}{\ddots + \cfrac{a_{n-2}}{b_{n-2} + \cfrac{a_{n-1}}{b_{n-1}}}}}.$$

*Proof idea.* Induction on $n$. Replace the last two pairs $(a_{n-1}, b_{n-1})$ and $(a_n, b_n)$ by the one pair $(a_{n-1}, b_{n-1} + a_n / b_n)$. This does not change the direct value. By the theorem on convergents as values of Section 3, in its general form, it does not change the convergent either. The positive entries make each denominator $b + a/b'$ positive, so no division by $0$ occurs. $\square$

::: mathlib
`GenContFract.convs_eq_convs'` · `Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv`

`g.convs n` is the convergent of the recurrence and `g.convs' n` is the direct value. The lemma says `g.convs n = g.convs' n` when each pair `gp` of index `m < n` has `0 < gp.a ∧ 0 < gp.b`. The step that merges two pairs is `GenContFract.squashGCF`, with `GenContFract.succ_nth_conv_eq_squashGCF_nth_conv`.

<?decl GenContFract.convs_eq_convs'?>
:::

**Theorem (Euler's continued fraction formula).** Let $h \in K$ and let $\rho_0, \rho_1, \dots$ be a finite or infinite sequence in $K$. Put $\rho_j = 0$ for each index $j$ beyond the end of the sequence. Then for each $n \ge 0$ the $n$-th convergent of the Euler continued fraction of $h$ and $\rho$ is
$$C_n = h + \sum_{i=0}^{n-1} \prod_{j=0}^{i} \rho_j = h + \rho_0 + \rho_0 \rho_1 + \cdots + \rho_0 \rho_1 \cdots \rho_{n-1}.$$

*Proof.* Let $A_n$ and $B_n$ be the continuants of the fraction. The pairs are $(a_0, b_0) = (\rho_0, 1)$ and $(a_n, b_n) = (-\rho_n, 1 + \rho_n)$ for $n \ge 1$, as long as $\rho_n$ exists.

First, $B_n = 1$ for each $n \ge 0$. Induction on $n$. By definition $B_0 = 1$. If $\rho_0$ exists, $B_1 = 1 \cdot B_0 + \rho_0 B_{-1} = 1 + 0 = 1$. For $n \ge 1$, suppose $B_n = B_{n-1} = 1$. If $\rho_n$ exists, then
$$B_{n+1} = (1 + \rho_n) B_n - \rho_n B_{n-1} = 1 + \rho_n - \rho_n = 1.$$
If a pair is missing, the sequence has ended, and $B_{n+1} = B_n = 1$.

Second, for each $n \ge 0$,
$$A_{n+1} - A_n = \prod_{j=0}^{n} \rho_j.$$
Induction on $n$. For $n = 0$: if $\rho_0$ exists, $A_1 = 1 \cdot A_0 + \rho_0 A_{-1} = h + \rho_0$, so $A_1 - A_0 = \rho_0$. If $\rho_0$ is missing, $A_1 = A_0$ and $\rho_0 = 0$ by the convention. For $n \ge 1$, suppose the claim holds for $n - 1$. If $\rho_n$ exists, the recurrence gives
$$A_{n+1} = (1 + \rho_n) A_n - \rho_n A_{n-1}, \qquad A_{n+1} - A_n = \rho_n (A_n - A_{n-1}) = \rho_n \prod_{j=0}^{n-1} \rho_j.$$
If $\rho_n$ is missing, then $A_{n+1} = A_n$, and the product is $0$ since its factor $\rho_n$ is $0$.

Now the sum telescopes:
$$A_n = A_0 + \sum_{i=0}^{n-1} (A_{i+1} - A_i) = h + \sum_{i=0}^{n-1} \prod_{j=0}^{i} \rho_j.$$
Since $B_n = 1$, the convergent is $C_n = A_n / B_n = A_n$. $\square$

So the Euler continued fraction is a way to write a series as a continued fraction. If the products $\rho_0 \cdots \rho_i$ are the terms $t_i$ of a series with nonzero terms, then $\rho_0 = t_0$ and $\rho_i = t_i / t_{i-1}$ for $i \ge 1$, and the convergents are the partial sums.

::: mathlib
`GenContFract.convs_euler` · `Mathlib.Algebra.ContinuedFractions.Euler`

The statement is `(euler h ρ).convs n = h + ∑ i ∈ Finset.range n, ∏ j ∈ Finset.range (i + 1), (ρ.get? j).getD 0`. The term `(ρ.get? j).getD 0` is $\rho_j$ if it exists and $0$ otherwise, which is the convention of the theorem. The two steps of the proof are `GenContFract.IsEuler.dens_eq_one` (all denominators are $1$) and `GenContFract.nums_euler` (the formula for $A_n$).

<?decl GenContFract.convs_euler?>
:::

**Proposition (The Euler transform keeps the convergents).** Let $g$ be a generalized continued fraction with $B_n \ne 0$ for each $n$. Then $g$ and its Euler transform have the same convergents.

*Proof.* The determinant identity of Section 3 holds for each generalized continued fraction in the form $A_n B_{n+1} - B_n A_{n+1} = \prod_{i=0}^{n} (-a_i)$, with $a_i = 0$ after the last pair, by the same induction. Divide by $B_n B_{n+1}$ to get $C_{n+1} - C_n = d_n$ with
$$d_n = -\frac{\prod_{i=0}^{n} (-a_i)}{B_n B_{n+1}}.$$
Then $d_0 = a_0 / B_1 = a_0 / b_0 = \rho_0$, and for $n \ge 1$ a direct computation gives $d_n = \rho_n d_{n-1}$ with $\rho_n = -a_n B_{n-1} / B_{n+1}$. So $d_n = \rho_0 \rho_1 \cdots \rho_n$ by induction, and this holds also after the last pair, where both sides are $0$. Hence $C_n = h + \sum_{i<n} d_i$, and Euler's formula says that this is the $n$-th convergent of the transform. $\square$

::: mathlib
`GenContFract.convs_toEuler` · `Mathlib.Algebra.ContinuedFractions.Euler`

The statement is `(∀ m, g.dens m ≠ 0) → g.toEuler.convs = g.convs`, an equality of sequences. The form for the indices up to `n` is `GenContFract.convs_toEuler_of_forall_le`. The general determinant identity is `GenContFract.determinant`, and the formula $C_n = h + \sum_{i<n} d_i$ is `GenContFract.convs_eq_sum_of_forall_le`.

<?decl GenContFract.convs_toEuler?>
:::

### Examples

**Example (The stream of $415/93$).** Section 3 gives $415/93 = [4; 2, 6, 7]$. The stream is $s_0 = (4, 43/93)$, $s_1 = (2, 7/43)$, $s_2 = (6, 1/7)$ and $s_3 = (7, 0)$, and $s_4$ is missing since $r_3 = 0$. The pairs of the expansion are $(1, 2)$, $(1, 6)$ and $(1, 7)$ at the indices $0$, $1$ and $2$, so the expansion terminates at $3$, and the corollary gives $415/93 = C_3 = p_3 / q_3$.

**Example (The exact value for $\sqrt 2$).** Take $x = \sqrt 2$ and $n = 1$. Then $p_0 = q_0 = 1$, $p_1 = 3$, $q_1 = 2$ and $r_1 = x_1 - 2 = \sqrt 2 - 1$, so $r_1^{-1} = \sqrt 2 + 1$. The theorem gives
$$\frac{3(\sqrt 2 + 1) + 1}{2(\sqrt 2 + 1) + 1} = \frac{3\sqrt 2 + 4}{2\sqrt 2 + 3} = \frac{(3\sqrt 2 + 4)(2\sqrt 2 - 3)}{8 - 9} = \frac{-\sqrt 2}{-1} = \sqrt 2.$$

**Example (A geometric series and the number $e$).** With $h = 0$ and $\rho_j = y$ for each $j$, Euler's formula gives $C_n = y + y^2 + \cdots + y^n$. For $n = 2$ the fraction is $y / (1 - y/(1 + y)) = y(1 + y)$, as the formula says. With $h = 1$ and $\rho_j = 1/(j + 1)$, the products are $1/(i+1)!$, so
$$C_n = 1 + \frac{1}{1!} + \frac{1}{2!} + \cdots + \frac{1}{n!}.$$
For $n = 2$: $1 + 1/(1 - (1/2)/(3/2)) = 1 + 3/2 = 5/2$. The convergents are the partial sums of the series for $e$.

**Example (The Euler transform of the golden ratio).** For $\varphi = [1; 1, 1, \dots]$ the pairs are $(1, 1)$ and $B_n = F_{n+1}$. So $\rho_0 = 1$ and $\rho_n = -F_n / F_{n+2}$, and $\rho_0 \cdots \rho_n = (-1)^n / (F_{n+1} F_{n+2})$. The convergents are $2$, $2 - 1/2 = 3/2$ and $3/2 + 1/6 = 5/3$, as in Section 3.

**Counterexample (The two convergents can differ).** In Mathlib $y / 0 = 0$. Take $h = 0$ and the pairs $(1, 1)$, $(1, -1)$, $(1, 1)$. The direct value is $1/(1 + 1/(-1 + 1/1)) = 1/(1 + 0) = 1$. The recurrence gives $(A_1, B_1) = (1, 1)$, $(A_2, B_2) = (-1, 0)$ and $(A_3, B_3) = (0, 1)$, so $C_3 = 0$. The pair $(1, -1)$ breaks the hypothesis of positivity.

### The library around it

The files of this section are in the folder `Mathlib.Algebra.ContinuedFractions` of Section 3. The file `Euler` needs only a field, with no order. Its results `GenContFract.convs_eq_sum_of_forall_le` and `SimpContFract.convs_eq_sum_of_forall_le` write each convergent as a sum, and Section 13 uses the second for regular continued fractions.

### Exercises

1. (A) Compute the stream of $67/29$, and find the index at which its expansion terminates.
2. (A) Check the theorem on the exact value for the golden ratio at $n = 1$.
3. (B) Find $h$ and $\rho$ such that the convergents of the Euler continued fraction are the partial sums of $1 - 1/2 + 1/3 - 1/4 + \cdots$. Write the fraction up to $\rho_2$.
4. (B) Show that every Euler fraction has $B_n = 1$ for each $n$, directly from the definition.
5. (B) Show that the Euler transform of an Euler fraction is the fraction itself.
6. (B) Prove the general determinant identity $A_n B_{n+1} - B_n A_{n+1} = \prod_{i=0}^{n} (-a_i)$ by induction on $n$.
7. (C) Deduce the formula for $x - p_n/q_n$ of Section 3 from the theorem on the exact value.

### Notes and history

Euler found his formula when he turned series into continued fractions, and he used it to study the number $e$. The formula is an identity of finite sums, so it holds in each field.

### Reference

<?reference?>
