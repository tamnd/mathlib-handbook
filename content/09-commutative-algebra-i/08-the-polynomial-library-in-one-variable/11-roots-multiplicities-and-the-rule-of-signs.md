---
title: Roots, multiplicities and the rule of signs
kind: theory
modules:
  - Mathlib.Algebra.Polynomial.Div
  - Mathlib.Algebra.Polynomial.Roots
  - Mathlib.Algebra.Polynomial.RuleOfSigns
explains:
  E3: [Polynomial.rootMultiplicity, Polynomial.roots, Polynomial.roots_countP_pos_le_signVariations]
  E2: [Polynomial.signVariations]
  E1: auto
lower:
  Polynomial.signVariations: "the count of sign changes of the coefficients, the bound in Polynomial.roots_countP_pos_le_signVariations"
families: []
requires: [V06.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Roots, multiplicities and the rule of signs

### Overview

The polynomial $(X - 1)^2 (X + 2)$ has two distinct roots, but it is natural to count the root $1$ twice. This section makes the count precise. It defines the multiplicity of a root, proves that multiplicities add under products over a domain, and collects the roots with their multiplicities into a finite multiset whose size is at most the degree. It then proves the rule of signs of Descartes: over an ordered ring, the number of positive roots of a polynomial, counted with multiplicity, is at most the number of sign changes in its sequence of coefficients. The section uses the factor theorem of Section 10.

### Definitions

Let $R$ be a commutative ring.

**Definition (Multiplicity of a root).** Let $p \in R[X]$ be nonzero and $a \in R$. The multiplicity of $a$ as a root of $p$ is the largest $m \ge 0$ with $(X - a)^m \mid p$. It is written $\operatorname{mult}_a(p)$. For $p = 0$ the convention is $\operatorname{mult}_a(0) = 0$.

The multiplicity measures how often the factor $X - a$ splits off $p$. A root of multiplicity $1$ is a simple root, and a root of multiplicity at least $2$ is a multiple root.

The largest $m$ exists. The polynomial $(X - a)^m$ is monic of degree $m$. If $p = (X - a)^m s$, then $s \ne 0$, and the coefficient of $p$ in degree $m + \deg s$ is the leading coefficient of $s$, which is not zero. So $m \le \deg p$, and the set of these $m$ is bounded.

The first properties follow from the factor theorem of Section 10.

1. $\operatorname{mult}_a(p) > 0$ if and only if $p(a) = 0$, for $p \ne 0$.
2. For $p \ne 0$, $\operatorname{mult}_a(p) = m$ if and only if $p = (X - a)^m s$ for some $s$ with $s(a) \ne 0$.

*Proof of 2.* Let $m = \operatorname{mult}_a(p)$ and $p = (X - a)^m s$. If $s(a) = 0$, then $s = (X - a) s'$ by the factor theorem, and $(X - a)^{m + 1} \mid p$, against the choice of $m$. Conversely, let $p = (X - a)^m s$ with $s(a) \ne 0$, and suppose $p = (X - a)^{m + 1} t$. Then $(X - a)^m \bigl( s - (X - a) t \bigr) = 0$. A monic polynomial times a nonzero polynomial is nonzero, by the computation of the leading coefficient above. So $s = (X - a) t$ and $s(a) = 0$, a contradiction. $\square$

::: mathlib
`Polynomial.rootMultiplicity` · `Mathlib.Algebra.Polynomial.Div`

`rootMultiplicity a p : ℕ` is defined over any `Ring`, with the junk value `0` at `p = 0` (`Polynomial.rootMultiplicity_zero`). The two halves of the definition are `Polynomial.pow_rootMultiplicity_dvd` and `Polynomial.pow_rootMultiplicity_not_dvd`, and `Polynomial.le_rootMultiplicity_iff` says `n ≤ rootMultiplicity a p ↔ (X - C a) ^ n ∣ p` for $p \ne 0$. Property 1 is `Polynomial.rootMultiplicity_pos`, and property 2 is `Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd` with `Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero`.

<?decl Polynomial.rootMultiplicity?>
:::

Now let $R$ be an integral domain.

**Definition (Multiset of roots).** Let $p \in R[X]$ be nonzero. The multiset of roots of $p$ is the finite multiset $\operatorname{roots}(p)$ in which each $a \in R$ occurs exactly $\operatorname{mult}_a(p)$ times. For $p = 0$ the convention is $\operatorname{roots}(0) = \emptyset$.

A multiset is a set in which an element can occur more than once. The multiset of roots is the right object for the formulas of Vieta and for the factorization $p = c \prod (X - a)$ of a split polynomial, where a root of multiplicity $m$ gives $m$ equal factors.

The definition needs a proof that only finitely many $a$ have $\operatorname{mult}_a(p) > 0$. The theorem on the number of roots below gives it, with the bound $|\operatorname{roots}(p)| \le \deg p$. By property 1 above, $a \in \operatorname{roots}(p)$ if and only if $p \ne 0$ and $p(a) = 0$.

::: mathlib
`Polynomial.roots` · `Mathlib.Algebra.Polynomial.Roots`

`p.roots : Multiset R` needs `[CommRing R] [IsDomain R]`. It is built from `Polynomial.exists_multiset_roots` by choice, and `Polynomial.count_roots` says `p.roots.count a = rootMultiplicity a p`. Membership is `Polynomial.mem_roots`, the bound is `Polynomial.card_roots'`, and the product rule is `Polynomial.roots_mul`. For `p = 0` the library returns the empty multiset, `Polynomial.roots_zero`, although every element is a root of $0$.

<?decl Polynomial.roots?>
:::

Let $R$ be a linearly ordered commutative ring with the strict rules of signs: $a, b > 0$ implies $ab > 0$, and $a < b$ implies $a + c < b + c$. Then $R$ is an integral domain, since $|ab| = |a| |b| > 0$ for $a, b \ne 0$.

**Definition (Sign changes).** Let $c_1, \dots, c_s$ be a finite sequence in $R$. Delete its zero terms. The number of sign changes of the sequence is the number of adjacent pairs in the rest that have opposite signs. For $P \in R[X]$, the number $V(P)$ is the number of sign changes of the sequence of coefficients $P_d, P_{d-1}, \dots, P_0$, with $d = \deg P$. Also $V(0) = 0$.

For example, $V(X^3 - X^2 - X + 1) = 2$: the signs are $+, -, -, +$. A factor $X^k$ only adds zeros at the end of the sequence, so $V(X^k P) = V(P)$. A nonzero constant factor $c$ keeps or reverses all the signs, so $V(cP) = V(P)$.

### Theorems and proofs

**Theorem (Multiplicity of a product).** Let $R$ be an integral domain, $p, q \in R[X]$ with $pq \ne 0$, and $a \in R$. Then
$$\operatorname{mult}_a(pq) = \operatorname{mult}_a(p) + \operatorname{mult}_a(q).$$

*Proof.* Both $p$ and $q$ are nonzero. By property 2, $p = (X - a)^m s$ and $q = (X - a)^n t$ with $m = \operatorname{mult}_a(p)$, $n = \operatorname{mult}_a(q)$, $s(a) \ne 0$ and $t(a) \ne 0$. Then $pq = (X - a)^{m + n} st$, and $(st)(a) = s(a) t(a) \ne 0$, since $R$ is a domain. By property 2 again, $\operatorname{mult}_a(pq) = m + n$. $\square$

**Theorem (Number of roots).** Let $R$ be an integral domain and $p \in R[X]$ nonzero. Then only finitely many $a \in R$ have $\operatorname{mult}_a(p) > 0$, and
$$\sum_{a \in R} \operatorname{mult}_a(p) \le \deg p.$$
For nonzero $p, q$, $\operatorname{roots}(pq) = \operatorname{roots}(p) + \operatorname{roots}(q)$, the sum of multisets.

*Proof.* Induction on $\deg p$. If $p$ has no root, all multiplicities are $0$ by property 1, and the claim holds. Let $p(a) = 0$. By the factor theorem $p = (X - a) q$, and $\deg q = \deg p - 1$ by the degree formula over a domain. For each $b$, the theorem on products gives $\operatorname{mult}_b(p) = \operatorname{mult}_b(X - a) + \operatorname{mult}_b(q)$. Here $\operatorname{mult}_b(X - a)$ is $1$ for $b = a$ and $0$ for $b \ne a$, by property 2 with $s = 1$ and with $s = X - a$. By the induction hypothesis only finitely many $b$ have $\operatorname{mult}_b(q) > 0$, and
$$\sum_b \operatorname{mult}_b(p) = 1 + \sum_b \operatorname{mult}_b(q) \le 1 + \deg q = \deg p.$$
The formula for $\operatorname{roots}(pq)$ is the theorem on products, read for each element $a$. $\square$

The proof of the rule of signs rests on one lemma, which says that a factor $X - \eta$ with $\eta > 0$ always creates a new sign change.

**Lemma (Sign changes of a subsequence).** Let $u$ be a finite sequence in $R$ and $w$ a subsequence of the nonzero terms of $u$. Then $u$ has at least as many sign changes as $w$.

*Proof.* Let $w_k, w_{k+1}$ be adjacent terms of $w$ with opposite signs. The nonzero terms of $u$ from $w_k$ to $w_{k+1}$ start with one sign and end with the other, so at least one adjacent pair among them changes sign. For different $k$ these stretches of $u$ share at most an end point, so the pairs found are different. $\square$

**Lemma (A positive root adds a sign change).** Let $Q \in R[X]$ be nonzero and $\eta > 0$. Then $V((X - \eta) Q) \ge V(Q) + 1$.

*Proof.* Write $Q = X^k Q'$ with $Q'(0) \ne 0$. Then $(X - \eta) Q = X^k (X - \eta) Q'$, and the factor $X^k$ changes neither side. So assume $Q_0 \ne 0$. Let $d = \deg Q$, $v = V(Q)$ and $\varepsilon$ the sign of $Q_d$. Let $P = (X - \eta) Q$. Its coefficients are
$$P_{d + 1} = Q_d, \qquad P_i = Q_{i - 1} - \eta Q_i \ (1 \le i \le d), \qquad P_0 = -\eta Q_0.$$
Mark the places where the signs of $Q$ change. Put $j_0 = d$, and for $k \ge 1$ let $j_k$ be the largest index $j < j_{k-1}$ with $Q_j \ne 0$ and a sign opposite to the sign of $Q_{j_{k-1}}$. This gives $d = j_0 > j_1 > \cdots > j_v \ge 0$, the sign of $Q_{j_k}$ is $(-1)^k \varepsilon$, and each nonzero $Q_i$ with $j_k < i \le j_{k-1}$ has the sign $(-1)^{k-1} \varepsilon$. Each nonzero $Q_i$ with $i \le j_v$ has the sign $(-1)^v \varepsilon$, since no change follows $j_v$.

Now read the signs of $P$ at the places $j_k + 1$. For $k = 0$, $P_{d+1} = Q_d$ has the sign $\varepsilon$. For $1 \le k \le v$,
$$P_{j_k + 1} = Q_{j_k} - \eta Q_{j_k + 1}.$$
The first term has the sign $(-1)^k \varepsilon$. The index $j_k + 1$ lies in the stretch $j_k < i \le j_{k-1}$, so $Q_{j_k + 1}$ is $0$ or has the sign $(-1)^{k-1} \varepsilon$, and $-\eta Q_{j_k + 1}$ is $0$ or has the sign $(-1)^k \varepsilon$, as $\eta > 0$. A sum of two elements of the same sign, or of one such element and $0$, has that sign. So $P_{j_k + 1}$ has the sign $(-1)^k \varepsilon$. Finally $Q_0 \ne 0$ has the sign $(-1)^v \varepsilon$, so $P_0 = -\eta Q_0$ has the sign $(-1)^{v + 1} \varepsilon$.

The indices $d + 1 = j_0 + 1 > j_1 + 1 > \cdots > j_v + 1 > 0$ are distinct. So $P_{j_0 + 1}, \dots, P_{j_v + 1}, P_0$ is a subsequence of $v + 2$ nonzero coefficients of $P$ with alternating signs, and it has $v + 1$ sign changes. By the lemma on subsequences, $V(P) \ge v + 1$. $\square$

**Theorem (Rule of signs of Descartes).** Let $R$ be a linearly ordered commutative ring with the strict rules of signs, and $P \in R[X]$. The number of positive elements of $\operatorname{roots}(P)$, counted with multiplicity, is at most $V(P)$.

*Proof.* Let $N(P)$ be the number of positive elements of $\operatorname{roots}(P)$, with multiplicity. Induction on $N(P)$. If $N(P) = 0$, the claim is $0 \le V(P)$. Let $N(P) = n + 1$. Then $\operatorname{roots}(P)$ is not empty, so $P \ne 0$, and it contains some $\eta > 0$. So $P(\eta) = 0$, and the factor theorem gives $P = (X - \eta) Q$ with $Q \ne 0$. By the theorem on the number of roots,
$$\operatorname{roots}(P) = \operatorname{roots}(X - \eta) + \operatorname{roots}(Q) = \{\eta\} + \operatorname{roots}(Q),$$
so $N(Q) = n$. By the induction hypothesis $n \le V(Q)$, and by the lemma $V(Q) + 1 \le V(P)$. So $N(P) = n + 1 \le V(P)$. $\square$

::: mathlib
`Polynomial.roots_countP_pos_le_signVariations` · `Mathlib.Algebra.Polynomial.RuleOfSigns`

The statement `P.roots.countP (0 < ·) ≤ P.signVariations` under `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`. The number `Polynomial.signVariations P` is `List.signVariations` of the list `Polynomial.coeffList P`, which ignores the zeros. The lemma on a positive root is `Polynomial.succ_signVariations_le_X_sub_C_mul`, and the rule for a constant factor is `Polynomial.signVariations_C_mul`. The library proves only the inequality, not the classical addition that the difference is even.

<?decl Polynomial.roots_countP_pos_le_signVariations?>
:::

### Examples

**Example (Multiplicities of $(X - 1)^2 (X + 2)$).** Let $p = (X - 1)^2 (X + 2) = X^3 - 3X + 2 \in \mathbb{Z}[X]$. Property 2 with $s = X + 2$ and $s(1) = 3 \ne 0$ gives $\operatorname{mult}_1(p) = 2$. Property 2 with $s = (X - 1)^2$ and $s(-2) = 9 \ne 0$ gives $\operatorname{mult}_{-2}(p) = 1$. Every other $a$ has $p(a) \ne 0$, so $\operatorname{mult}_a(p) = 0$. So $\operatorname{roots}(p) = \{1, 1, -2\}$, of size $3 = \deg p$. The derivative $p' = 3X^2 - 3$ vanishes at the multiple root $1$ and not at the simple root $-2$.

**Example (A multiple root at $0$).** Let $p = X^4 - X^2 = X^2 (X - 1)(X + 1) \in \mathbb{Q}[X]$. Then $\operatorname{mult}_0(p) = 2$, by property 2 with $s = X^2 - 1$ and $s(0) = -1$. The theorem on products gives the same result: $\operatorname{mult}_0(X^2) = 2$ and $\operatorname{mult}_0(X^2 - 1) = 0$. So $\operatorname{roots}(p) = \{0, 0, 1, -1\}$.

**Example (Roots depend on the ring).** The polynomial $X^2 + 1$ has $\operatorname{roots} = \emptyset$ over $\mathbb{R}$, since $x^2 + 1 \ge 1$ for real $x$. Over $\mathbb{C}$ it has $\operatorname{roots} = \{i, -i\}$. Likewise $X^2 - 2$ has no roots over $\mathbb{Q}$, since $\sqrt 2$ is irrational, and the roots $\{\sqrt 2, -\sqrt 2\}$ over $\mathbb{R}$. The size of the multiset reaches the degree only when the polynomial splits into linear factors.

**Example (The rule of signs is sharp here).** Let $P = X^3 - X^2 - X + 1$ over $\mathbb{R}$. Its signs are $+, -, -, +$, so $V(P) = 2$. Indeed $P = (X - 1)^2 (X + 1)$, whose positive roots are $1, 1$: two, counted with multiplicity. For the negative roots, $P(-X) = -X^3 - X^2 + X + 1$ has the signs $-, -, +, +$ and one sign change, and $P$ has exactly one negative root, $-1$.

**Counterexample (The bound is not always reached).** Let $P = X^2 - X + 1$ over $\mathbb{R}$. Its signs are $+, -, +$, so $V(P) = 2$. But $P = (X - \tfrac12)^2 + \tfrac34 > 0$ for all real $x$, so $P$ has no root at all. The rule gives only an upper bound.

**Counterexample (The ring must be a domain).** Over $\mathbb{Z}/8$, the polynomial $X^2 - 1$ has the four roots $1, 3, 5, 7$, more than its degree. The proof of the theorem on the number of roots fails at the factorization $X^2 - 1 = (X - 1)(X + 1)$: the root $3$ is a root of neither factor, since $(3 - 1)(3 + 1) = 8 = 0$ with both factors nonzero. This is why `Polynomial.roots` needs `[IsDomain R]`.

### The library around it

Section 5 of this chapter is the guide to the multiplicity of a root, and Section 6 is the guide to the multiset of roots: `Polynomial.roots_X_sub_C`, `Polynomial.roots_pow`, `Polynomial.roots_C_mul`, the comparison `Polynomial.roots.le_of_dvd` for a divisor, and the theory of split polynomials. Chapter 5, Section 3 relates the multiplicity to the derivative. The general notion of multiplicity in a monoid is `multiplicity`, and `Polynomial.rootMultiplicity_eq_multiplicity` compares the two. For negative roots, `Polynomial.roots_comp_neg_X` turns the roots of $P(-X)$ into the negatives of the roots of $P$, so the rule of signs applied to $P(-X)$ bounds the negative roots of $P$.

- `Polynomial.signVariations`: the number $V(P)$ for `P : R[X]` over a semiring with `[LinearOrder R]`, defined as `List.signVariations` of `Polynomial.coeffList P`. The list function drops the zeros before it counts the adjacent pairs of opposite signs, as in the definition above.

### Exercises

1. (A) Compute $\operatorname{mult}_a(p)$ for all $a$ and $\operatorname{roots}(p)$ for $p = X^5 - 2X^4 + X^3 \in \mathbb{Q}[X]$.
2. (A) Use the rule of signs on $P$ and on $P(-X)$ to bound the positive and the negative real roots of $P = X^4 + 2X^3 - X - 5$.
3. (B) Let $K$ be a field of characteristic $0$ and $p \in K[X]$ nonzero. Show that $\operatorname{mult}_a(p) \ge 2$ if and only if $p(a) = 0$ and $p'(a) = 0$.
4. (B) Let $R$ be an integral domain and $p \in R[X]$ monic with $|\operatorname{roots}(p)| = \deg p$. Show that $p = \prod_{a \in \operatorname{roots}(p)} (X - a)$, the product over the multiset.
5. (B) Show that $X^n - 1$ has at most one positive real root for every $n \ge 1$, and at most two real roots in total.
6. (C) Prove the classical addition to the rule of signs over $\mathbb{R}$: $V(P)$ minus the number of positive roots is even. Hint: compare the sign of the leading coefficient with the sign of the lowest nonzero coefficient, and use the intermediate value theorem on $(0, \infty)$.

### Notes and history

The rule of signs appears in the *Géométrie* of René Descartes, and every text on the theory of equations proves it. The proof here, by the lemma on a factor $X - \eta$, is the standard one, and it is the proof that Mathlib follows.

### Reference

<?reference?>
