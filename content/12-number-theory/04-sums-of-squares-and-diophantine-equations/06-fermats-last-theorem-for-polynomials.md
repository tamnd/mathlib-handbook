---
title: Fermat's last theorem for polynomials
kind: theory
modules:
  - Mathlib.NumberTheory.FLT.Basic
  - Mathlib.NumberTheory.FLT.MasonStothers
  - Mathlib.NumberTheory.FLT.Polynomial
explains:
  E3: [FermatLastTheorem, Polynomial.abc]
  E2: [Polynomial.flt, Polynomial.flt_catalan]
  E1: auto
families: []
requires: [V06.C05, V06.C06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Fermat's last theorem for polynomials

### Overview

Section 1 of this chapter defined Fermat's statement and proved it for the exponent $4$. For integers the full statement is very deep, and Mathlib states it as a proposition without a proof. For polynomials over a field the situation is different. The equation $a^n + b^n = c^n$ with coprime nonconstant polynomials has no solution for $n \ge 3$, and the proof takes one page. The key is the theorem of Mason and Stothers, an analogue of the $abc$ conjecture for polynomials. It says that in a relation $a + b + c = 0$ of coprime polynomials, the degrees are bounded by the number of distinct roots of $abc$.

This section first gives the definition of Fermat's last theorem with its first properties. Then it proves the theorem of Mason and Stothers with the Wronskian $ab' - a'b$, and deduces Fermat's last theorem for polynomials.

### Definitions

**Definition (Fermat's last theorem).** For a semiring $R$ and $n \in \mathbb{N}$, the statement $\mathrm{FLT}(R, n)$ says that $a^n + b^n \neq c^n$ for all nonzero $a, b, c \in R$. Fermat's last theorem is the statement that $\mathrm{FLT}(\mathbb{N}, n)$ holds for every $n \ge 3$.

The motivation is the contrast with $n = 2$, where Section 1 of this chapter gave infinitely many solutions. The statement fails for $n = 1$ and $n = 2$, and it is true for $n = 0$, since $1 + 1 \neq 1$. The next proposition gives its first properties.

**Proposition (First properties).** Let $n \in \mathbb{N}$.

1. If $m \mid n$ and $\mathrm{FLT}(\mathbb{N}, m)$ holds, then $\mathrm{FLT}(\mathbb{N}, n)$ holds.
2. $\mathrm{FLT}(\mathbb{N}, n)$ holds if and only if $\mathrm{FLT}(\mathbb{Z}, n)$ holds.

*Proof.* For 1, write $n = mk$. If $a^n + b^n = c^n$ with $a, b, c \neq 0$, then $(a^k)^m + (b^k)^m = (c^k)^m$ with nonzero entries, against $\mathrm{FLT}(\mathbb{N}, m)$.

For 2, a solution in $\mathbb{N}$ is a solution in $\mathbb{Z}$, so $\mathrm{FLT}(\mathbb{Z}, n)$ gives $\mathrm{FLT}(\mathbb{N}, n)$. Conversely, let $a^n + b^n = c^n$ in $\mathbb{Z}$ with nonzero entries. If $n$ is even, then $|a|^n + |b|^n = |c|^n$ is a solution in $\mathbb{N}$. Let $n$ be odd. Then $x \mapsto x^n$ is odd, so the sign of each entry can be moved to the other side of the equation. Among the three numbers $a^n$, $b^n$ and $-c^n$, whose sum is $0$, the nonzero ones do not all have the same sign. So two of them have the same sign and the third has the other sign, or one of them is the negative of the sum of the other two. Move the terms so that the two terms of the same sign are on one side. For example, if $a > 0$, $b < 0$ and $c > 0$, then $c^n + |b|^n = a^n$. In each case the result is a solution in $\mathbb{N}$ with nonzero entries. $\square$

::: mathlib
`FermatLastTheorem` · `Mathlib.NumberTheory.FLT.Basic`

`FermatLastTheorem` is `∀ n ≥ 3, FermatLastTheoremFor n`, and `FermatLastTheoremFor n` is `FermatLastTheoremWith ℕ n`. It is a `Prop`, not a theorem. The first property is `FermatLastTheoremFor.mono`, and the second is `fermatLastTheoremFor_iff_int`; `fermatLastTheoremWith_nat_int_rat_tfae` adds $\mathbb{Q}$.

<?decl FermatLastTheorem?>
:::

**Definition (Radical and Wronskian).** Let $k$ be a field and $a \in k[X]$ nonzero. The radical $\operatorname{rad}(a)$ is the product of the distinct monic irreducible factors of $a$. If $a = u \prod_i \pi_i^{e_i}$ with distinct monic irreducible $\pi_i$ and $e_i \ge 1$, then $\operatorname{rad}(a) = \prod_i \pi_i$, and $a / \operatorname{rad}(a) = u \prod_i \pi_i^{e_i - 1}$. The Wronskian of $a, b \in k[X]$ is $W(a, b) = a b' - a' b$.

The radical counts roots without multiplicity: if $k$ is algebraically closed, $\deg \operatorname{rad}(a)$ is the number of distinct roots of $a$. The Wronskian measures how far $a$ and $b$ are from being proportional. First properties: $W(a, b) = -W(b, a)$, $W(a, a) = 0$, $W$ is bilinear, and $\operatorname{rad}(ab) = \operatorname{rad}(a)\operatorname{rad}(b)$ if $a$ and $b$ are coprime.

### Theorems and proofs

Fix a field $k$. All polynomials are in $k[X]$.

**Lemma (Degree of the Wronskian).** If $W(a, b) \neq 0$, then $\deg W(a, b) < \deg a + \deg b$.

*Proof.* If $b' \neq 0$, then $\deg b' \le \deg b - 1$, so $\deg(ab') \le \deg a + \deg b - 1$. If $b' = 0$, the term $ab'$ is $0$. The same holds for $a'b$. So each nonzero term of $W(a, b)$ has degree at most $\deg a + \deg b - 1$. $\square$

**Lemma (The Wronskian of a zero sum).** If $a + b + c = 0$, then $W(a, b) = W(b, c) = W(c, a)$.

*Proof.* Put $c = -a - b$. Then $W(b, c) = b(-a' - b') - b'(-a - b) = ab' - a'b = W(a, b)$. The same computation with $(b, c, a)$ in place of $(a, b, c)$ gives $W(c, a) = W(b, c)$. $\square$

**Lemma (Repeated factors divide the derivative).** For nonzero $a$, the polynomial $a / \operatorname{rad}(a)$ divides $a'$. So it divides $W(a, b)$ for each $b$.

*Proof.* Let $\pi^e$ with $e \ge 1$ be the exact power of an irreducible $\pi$ in $a$, and write $a = \pi^e g$. Then $a' = e \pi^{e - 1} \pi' g + \pi^e g'$, so $\pi^{e-1} \mid a'$. The factors $\pi_i^{e_i - 1}$ for distinct $\pi_i$ are pairwise coprime, so their product $a / \operatorname{rad}(a)$ divides $a'$. Then it divides $ab'$ and $a'b$, so it divides $W(a, b)$. $\square$

**Lemma (Zero Wronskian).** If $a$ and $b$ are coprime and $W(a, b) = 0$, then $a' = 0$ and $b' = 0$.

*Proof.* If $a = 0$, then $b$ is a unit, so $b$ is a nonzero constant and $a' = b' = 0$. Let $a \neq 0$. From $ab' = a'b$, the polynomial $a$ divides $a'b$, and $a$ is coprime to $b$, so $a \mid a'$. If $a' \neq 0$, then $\deg a \le \deg a' < \deg a$, which is false. So $a' = 0$. Then $ab' = 0$, and $b' = 0$ since $a \neq 0$. $\square$

**Theorem (Mason and Stothers).** Let $a, b, c$ be nonzero polynomials with $a + b + c = 0$ and $a, b$ coprime. Then either
$$\max(\deg a, \deg b, \deg c) < \deg \operatorname{rad}(abc),$$
or $a' = b' = c' = 0$.

*Proof.* Step 1: coprimality. A common factor of $b$ and $c$ divides $a = -b - c$, so it is a unit. In the same way $c$ and $a$ are coprime. So $a$, $b$, $c$ are pairwise coprime.

Step 2: a divisor of the Wronskian. Put $W = W(a, b)$. By the second lemma $W = W(b, c) = W(c, a)$. By the third lemma, $a/\operatorname{rad}(a)$ and $b / \operatorname{rad}(b)$ divide $W(a, b)$, and $c / \operatorname{rad}(c)$ divides $W(c, a)$ (apply the lemma to $c$). These three polynomials are pairwise coprime by step 1, so their product divides $W$. Since $a, b, c$ are pairwise coprime, $\operatorname{rad}(abc) = \operatorname{rad}(a)\operatorname{rad}(b)\operatorname{rad}(c)$, and the product is $abc / \operatorname{rad}(abc)$.

Step 3: the case $W = 0$. The last lemma gives $a' = b' = 0$, and $c' = -a' - b' = 0$.

Step 4: the case $W \neq 0$. By step 2 and the first lemma,
$$\deg a + \deg b + \deg c - \deg \operatorname{rad}(abc) \le \deg W < \deg a + \deg b.$$
So $\deg c < \deg \operatorname{rad}(abc)$. The same argument with $W = W(b, c)$ gives $\deg a < \deg \operatorname{rad}(abc)$, and with $W = W(c, a)$ it gives $\deg b < \deg \operatorname{rad}(abc)$. $\square$

::: mathlib
`Polynomial.abc` · `Mathlib.NumberTheory.FLT.MasonStothers`

The theorem, with `natDegree a + 1 ≤ (radical (a * b * c)).natDegree` and the same for `b` and `c`, or `derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0`. The radical is `UniqueFactorizationMonoid.radical`, and `a / rad a` is `EuclideanDomain.divRadical a`. The lemmas are `Polynomial.natDegree_wronskian_lt_add`, `Polynomial.wronskian_eq_of_sum_zero`, `divRadical_dvd_wronskian_left` and `IsCoprime.wronskian_eq_zero_iff`.

<?decl Polynomial.abc?>
:::

**Corollary (Fermat's last theorem for polynomials).** Let $n \ge 3$ with $n \neq 0$ in $k$. Let $a, b, c$ be nonzero polynomials with $a, b$ coprime and $a^n + b^n = c^n$. Then $a$, $b$ and $c$ are constant.

*Proof.* Use strong induction on $D = \deg a + \deg b + \deg c$. Apply the theorem to $a^n$, $b^n$ and $-c^n$. They are nonzero, their sum is $0$, and $a^n, b^n$ are coprime. The radical of $a^n b^n c^n$ is the radical of $abc$, and it divides $abc$, so its degree is at most $D$.

In the first case of the theorem, $n \deg a < D$, $n \deg b < D$ and $n \deg c < D$. Add the three inequalities: $nD < 3D$, so $D > 0$ and $n < 3$, against $n \ge 3$.

In the second case, $(a^n)' = n a^{n-1} a' = 0$. Since $n \neq 0$ in $k$ and $a \neq 0$, this gives $a' = 0$, and in the same way $b' = c' = 0$. If $k$ has characteristic $0$, then $a$, $b$, $c$ are constant. Let $k$ have characteristic $p > 0$. A polynomial with derivative $0$ has only exponents divisible by $p$, so $a = a_1(X^p)$, $b = b_1(X^p)$, $c = c_1(X^p)$. The substitution $f(X) \mapsto f(X^p)$ is an injective ring map, so $a_1^n + b_1^n = c_1^n$. A common factor $d$ of $a_1$ and $b_1$ gives the common factor $d(X^p)$ of $a$ and $b$, so $d$ is constant, and $a_1, b_1$ are coprime. The new sum of degrees is $D/p$. If $D = 0$, the polynomials are constant. If $D > 0$, then $D/p < D$, and the induction hypothesis shows that $a_1, b_1, c_1$ are constant. Then $D/p = 0$, so $D = 0$. $\square$

::: mathlib
`Polynomial.flt` · `Mathlib.NumberTheory.FLT.Polynomial`

The corollary, with the conclusion `a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0`. Mathlib proves the general form `Polynomial.flt_catalan` for $u a^p + v b^q + w c^r = 0$ with $qr + rp + pq \le pqr$, and the descent in characteristic $p$ uses `Polynomial.expand` and `Polynomial.contract`.

<?decl Polynomial.flt?>
:::

### Examples

**Example (Small exponents).** For $n = 1$, $1 + 1 = 2$ shows that $\mathrm{FLT}(\mathbb{N}, 1)$ fails. For $n = 2$, $3^2 + 4^2 = 5^2$ shows that $\mathrm{FLT}(\mathbb{N}, 2)$ fails. For $n = 4$ the statement holds by Section 1 of this chapter, and then for $n = 8, 12, 16, \dots$ by the first property.

**Example (Other semirings).** In $\mathbb{R}$ the statement fails for every $n \ge 1$: $1^n + 1^n = (2^{1/n})^n$. So $\mathrm{FLT}(R, n)$ depends on $R$, and the second property is special to $\mathbb{N}$ and $\mathbb{Z}$.

**Example (A sum of three polynomials).** Take $a = X^2$, $b = 2X + 1$, $c = -(X + 1)^2$ over $\mathbb{Q}$. Then $a + b + c = 0$, $a$ and $b$ are coprime, and $\operatorname{rad}(abc) = X(2X + 1)(X + 1)$ has degree $3$. The largest degree is $2 < 3$, as the theorem says. Here $W(a, b) = 2X^2 - 2X(2X + 1) = -2X^2 - 2X$, and $abc / \operatorname{rad}(abc) = -X(X + 1)$ divides it.

**Example (The bound is sharp).** Take $a = X^n$, $b = 1$, $c = -(X^n + 1)$ over $\mathbb{C}$. The radical of $abc$ is $X \cdot (X^n + 1)$, since $X^n + 1$ has $n$ distinct roots. Its degree is $n + 1$, and $\max \deg = n$. So the inequality cannot be improved.

**Counterexample (Characteristic $p$).** Over $\mathbb{F}_p$, take $a = X^p$, $b = 1$, $c = -(X^p + 1) = -(X + 1)^p$. Then $\operatorname{rad}(abc) = X(X + 1)$ has degree $2$, but $\deg a = p$. The first case fails, and indeed $a' = b' = c' = 0$. This is why the theorem has a second case.

**Counterexample (The exponent $2$).** For $n = 2$, the polynomials $a = 1 - X^2$, $b = 2X$ and $c = 1 + X^2$ give $a^2 + b^2 = c^2$, the parametrization of Section 1 of this chapter. So the hypothesis $n \ge 3$ is needed.

**Counterexample ($n = 0$ in $k$).** Over $\mathbb{F}_3$, with $n = 3$, take $a = X$, $b = 1$, $c = X + 1$. Then $a^3 + b^3 = X^3 + 1 = (X + 1)^3 = c^3$. So the hypothesis $n \neq 0$ in $k$ is needed.

### The library around it

The file `Mathlib.RingTheory.Polynomial.Wronskian` defines `Polynomial.wronskian a b` as `a * derivative b - derivative a * b` and proves its basic properties: it is an antisymmetric bilinear map, `Polynomial.natDegree_wronskian_lt_add` bounds its degree, and `IsCoprime.wronskian_eq_zero_iff` describes the coprime pairs with Wronskian $0$. The file `Mathlib.RingTheory.Radical.Basic` defines `UniqueFactorizationMonoid.radical` in each normalization monoid with unique factorization, and `EuclideanDomain.divRadical a` as the quotient of `a` by its radical.

The file `Mathlib.NumberTheory.FLT.Polynomial` also has `fermatLastTheoremWith'_polynomial`. It drops the coprimality hypothesis: each solution of $a^n + b^n = c^n$ in $k[X]$ is a common factor times constants. This is the form `FermatLastTheoremWith' k[X] n`.

Common errors of a learner:

- `Polynomial.abc` uses `natDegree`, so the zero polynomial has degree $0$. The hypotheses `a ≠ 0`, `b ≠ 0`, `c ≠ 0` are needed.
- `Polynomial.flt` needs `(n : k) ≠ 0`, not only `3 ≤ n`. Over `ZMod 3` with `n = 3`, the last counterexample is a solution.

### Exercises

1. (A) Check the theorem of Mason and Stothers for $a = X^3$, $b = -(X - 1)^3$ over $\mathbb{Q}$, after you find $c$.
2. (A) Show that $W(a, b) = 0$ for $a = X^3$ and $b = 5X^3$, and that this does not contradict the lemma on zero Wronskians.
3. (B) Show that for coprime nonconstant $a, b \in \mathbb{C}[X]$, the polynomial $a^3 - b^2$ has degree at least $\frac12 \deg a + 1$. Hint: apply the theorem to $a^3$, $-b^2$ and $b^2 - a^3$.
4. (B) Let $k$ have characteristic $0$. Show that there are no nonconstant coprime $a, b, c \in k[X]$ with $a^2 + b^3 = c^7$.
5. (B) Show that the degree of $\operatorname{rad}(a)$ is the number of distinct roots of $a$ in an algebraic closure of $k$, when $k$ has characteristic $0$.
6. (B) Prove that $\mathrm{FLT}(\mathbb{N}, n)$ for each $n$ in the set $\{4\} \cup \{p : p \text{ an odd prime}\}$ implies Fermat's last theorem, with the first property.
7. (C) Prove the following version over $\mathbb{C}$ without the coprimality hypothesis: if $a^n + b^n = c^n$ with $n \ge 3$ and nonzero $a, b, c \in \mathbb{C}[X]$, then $a$, $b$, $c$ are constant multiples of one polynomial.

### Notes and history

The theorem is an analogue for polynomials of the $abc$ conjecture for integers, which is still open in the form with an explicit constant. The degree of the radical plays the role of the logarithm of the radical of an integer. The proof with the Wronskian is short because $k[X]$ has a derivation, and $\mathbb{Z}$ has none. A standard reference is Lang, *Algebra*, Chapter IV, Section 9.

### Reference

<?reference?>
