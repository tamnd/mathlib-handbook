---
title: Polynomials, evaluation and division over a field
kind: theory
modules:
  - Mathlib.Algebra.Polynomial.Basic
  - Mathlib.Algebra.Polynomial.Eval.Defs
  - Mathlib.Algebra.Polynomial.Div
  - Mathlib.Algebra.Polynomial.FieldDivision
explains:
  E3: [Polynomial, Polynomial.eval, Polynomial.dvd_iff_isRoot, Polynomial.mod_X_sub_C_eq_C_eval, Polynomial.instEuclideanDomain]
  E1: auto
families: []
requires: [V06.C05, V06.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Polynomials, evaluation and division over a field

### Overview

Sections 1 to 9 of this chapter are guides to the library. This section and the next give the full theory behind its central part. This section defines the ring $R[X]$ in the form that Mathlib uses and defines the value $p(a)$ of a polynomial at a point. It then proves the facts that the rest of the chapter uses at each step: division with remainder by a monic polynomial, the remainder theorem, the factor theorem, and the theorem that $K[X]$ is a Euclidean domain for each field $K$. Volume 6, Chapter 5 gave a first view of these results. Here each proof is complete, and each result has its Mathlib name.

### Definitions

Let $R$ be a semiring. Most results need a commutative ring, and the text says so each time.

**Definition (Polynomial).** A polynomial over $R$ in one variable is a function $p : \mathbb{N} \to R$, $n \mapsto p_n$, with $p_n = 0$ for all but finitely many $n$. The element $p_n$ is the coefficient of degree $n$. The sum of two polynomials is the sum of the coefficients, and the product is
$$(pq)_n = \sum_{i + j = n} p_i q_j.$$
The set of polynomials with these operations is the polynomial ring $R[X]$. The polynomial $X$ has the coefficient $1$ in degree $1$ and $0$ elsewhere. The constant polynomial $C(c)$ has the coefficient $c$ in degree $0$ and $0$ elsewhere.

The definition makes precise the idea of a formal expression $a_0 + a_1 X + \cdots + a_d X^d$. Two polynomials are equal exactly when all their coefficients are equal. The letter $X$ is not a number, so a polynomial is not the same thing as a function on $R$.

The first properties are these. The sum in the product formula is finite, since $n$ has only $n + 1$ decompositions $n = i + j$. With these operations $R[X]$ is a semiring, commutative when $R$ is commutative, and a ring when $R$ is a ring: the proof is the same as for the polynomial ring of Volume 6, Chapter 5, Section 1, and only the associativity of the product needs a computation, $((pq)r)_n = \sum_{i + j + k = n} p_i q_j r_k = (p(qr))_n$. The map $C : R \to R[X]$ is an injective ring homomorphism. The power $X^n$ has the coefficient $1$ in degree $n$ and $0$ elsewhere, so each polynomial is in exactly one way a finite sum $p = \sum_n C(p_n) X^n$. The degree $\deg p$ of a nonzero $p$ is the largest $n$ with $p_n \ne 0$, and $\deg 0 = -\infty$.

::: mathlib
`Polynomial` · `Mathlib.Algebra.Polynomial.Basic`

`Polynomial R`, written `R[X]` after `open Polynomial`, is an abbreviation of `AddMonoidAlgebra R ℕ`: the finitely supported functions $\mathbb{N} \to R$ with the product of the definition. It needs only `[Semiring R]`. The constructors are `Polynomial.C`, a ring homomorphism, `Polynomial.X` and `Polynomial.monomial n c` for $c X^n$. Two polynomials with the same coefficients are equal, and `Polynomial.coeff_mul` is the product formula.

<?decl Polynomial?>
:::

**Definition (Evaluation).** Let $R$ be a semiring, $a \in R$ and $p \in R[X]$. The value of $p$ at $a$ is the finite sum
$$p(a) = \sum_n p_n a^n.$$
An element $a$ is a root of $p$ when $p(a) = 0$.

Evaluation turns the formal expression back into a function on $R$, and it links the algebra of $R[X]$ to the equations $p(a) = 0$ in $R$.

The first properties are these. For any semiring $R$, the value is additive, $(p + q)(a) = p(a) + q(a)$, and $C(c)(a) = c$, $X(a) = a$. If $R$ is commutative, the value is also multiplicative, $(pq)(a) = p(a) q(a)$. So $p \mapsto p(a)$ is then a ring homomorphism $R[X] \to R$. The proof of the product rule is one line:
$$(pq)(a) = \sum_n \sum_{i + j = n} p_i q_j a^{i + j} = \sum_{i, j} (p_i a^i)(q_j a^j) = p(a) q(a).$$
The middle step uses $a^{i + j} = a^i a^j$ and moves $q_j$ past $a^i$. This move needs the commutativity, and the examples show that the rule fails without it. The value can be computed by the rule of Horner,
$$p(a) = p_0 + a \bigl( p_1 + a ( p_2 + \cdots + a p_d ) \bigr),$$
with $d$ multiplications in place of the about $d^2 / 2$ of the direct sum.

::: mathlib
`Polynomial.eval` · `Mathlib.Algebra.Polynomial.Eval.Defs`

`Polynomial.eval a p` puts the point first. It is `Polynomial.eval₂` with the identity map of $R$, so it is defined over any semiring. The rules `Polynomial.eval_add`, `Polynomial.eval_C` and `Polynomial.eval_X` hold in this generality, while `Polynomial.eval_mul` and `Polynomial.eval_pow` need `[CommSemiring R]`. The ring homomorphism is `Polynomial.evalRingHom a`. The predicate `Polynomial.IsRoot p a` unfolds to `p.eval a = 0`.

<?decl Polynomial.eval?>
:::

Volume 6, Chapter 6, Section 1 defined a Euclidean domain: an integral domain $R$ with a function $N : R \setminus \{0\} \to \mathbb{N}$ such that for all $a, b$ with $b \ne 0$ there are $q, r$ with $a = qb + r$ and $r = 0$ or $N(r) < N(b)$. This section proves that $K[X]$ is one, with $N = \deg$.

### Theorems and proofs

The first theorem is the division algorithm of school, made precise. It holds over every commutative ring, as long as the divisor is monic.

**Theorem (Division by a monic polynomial).** Let $R$ be a commutative ring, $f \in R[X]$, and $g \in R[X]$ monic of degree $m$. There are unique $q, r \in R[X]$ with $f = qg + r$ and $\deg r < m$.

*Proof.* Existence, by strong induction on $\deg f$. If $\deg f < m$, take $q = 0$ and $r = f$. Let $\deg f = d \ge m$ with leading coefficient $c$. The polynomial $f_1 = f - c X^{d - m} g$ has no term of degree $d$, since $g$ is monic, and no term of degree above $d$. So $\deg f_1 < d$. By the induction hypothesis $f_1 = q_1 g + r$ with $\deg r < m$. Then $f = (q_1 + c X^{d - m}) g + r$.

Uniqueness. Let $qg + r = q' g + r'$ with $\deg r, \deg r' < m$. Then $(q - q') g = r' - r$. If $q \ne q'$, let $e$ be the leading coefficient of $q - q'$. The coefficient of $(q - q') g$ in degree $\deg(q - q') + m$ is $e \cdot 1 = e \ne 0$, since $g$ is monic. So $\deg((q - q') g) \ge m$. But $\deg(r' - r) < m$, a contradiction. So $q = q'$, and then $r = r'$. $\square$

**Theorem (Remainder theorem).** Let $R$ be a commutative ring, $p \in R[X]$ and $a \in R$. Then
$$p = (X - a) q + p(a)$$
for a unique $q \in R[X]$. So the remainder of $p$ on division by $X - a$ is the constant $p(a)$. If $R = K$ is a field, the remainder $p \bmod (X - a)$ in $K[X]$ is $C(p(a))$.

*Proof.* For $i \ge 1$,
$$X^i - a^i = (X - a)(X^{i-1} + a X^{i-2} + \cdots + a^{i-1}),$$
as the product telescopes. Put $s_i$ for the second factor, and $s_0 = 0$. Then
$$p - C(p(a)) = \sum_i p_i (X^i - a^i) = (X - a) \sum_i p_i s_i.$$
So $q = \sum_i p_i s_i$ works. The remainder $C(p(a))$ has degree $< 1 = \deg(X - a)$, and $X - a$ is monic, so the uniqueness part of the division theorem shows that $q$ and the remainder are unique. Over a field the remainder $p \bmod g$ for $g \ne 0$ is the remainder on division by the monic polynomial $c^{-1} g$, with $c$ the leading coefficient of $g$. For $g = X - a$ the polynomial is already monic, so the remainder is $C(p(a))$. $\square$

::: mathlib
`Polynomial.mod_X_sub_C_eq_C_eval` · `Mathlib.Algebra.Polynomial.FieldDivision`

The statement `p % (X - C a) = C (eval a p)` for `[Field R]`. Here `%` is the remainder of the Euclidean structure of $K[X]$. For a commutative ring there is the monic form `Polynomial.modByMonic_X_sub_C_eq_C_eval` with `%ₘ`, and `Polynomial.X_sub_C_dvd_sub_C_eval` is the identity $X - a \mid p - p(a)$ of the proof.

<?decl Polynomial.mod_X_sub_C_eq_C_eval?>
:::

**Corollary (Factor theorem).** Let $R$ be a commutative ring, $p \in R[X]$ and $a \in R$. Then $X - a$ divides $p$ if and only if $p(a) = 0$.

*Proof.* If $p(a) = 0$, the remainder theorem gives $p = (X - a) q$. Conversely, let $p = (X - a) s$. Evaluation at $a$ is multiplicative, since $R$ is commutative, so $p(a) = (a - a) s(a) = 0$. $\square$

::: mathlib
`Polynomial.dvd_iff_isRoot` · `Mathlib.Algebra.Polynomial.Div`

The statement `X - C a ∣ p ↔ p.IsRoot a` over a `CommRing`. The quotient is `p /ₘ (X - C a)`, and `Polynomial.mul_divByMonic_eq_iff_isRoot` gives the factorization $p = (X - a) \cdot (p /ₘ (X - a))$ exactly at a root. The ideal form is `Polynomial.ker_evalRingHom`: the kernel of evaluation at $a$ is the ideal $(X - a)$.

<?decl Polynomial.dvd_iff_isRoot?>
:::

**Theorem ($K[X]$ is a Euclidean domain).** Let $K$ be a field. Then $K[X]$ is a Euclidean domain with the Euclidean function $\deg$. For $f, g \in K[X]$ with $g \ne 0$ there are unique $q, r$ with $f = qg + r$ and $\deg r < \deg g$. Also $\deg f \le \deg(fg)$ for $g \ne 0$.

*Proof.* $K[X]$ is an integral domain. Let $f, g \ne 0$ with leading coefficients $a, b$. The coefficient of $fg$ in degree $\deg f + \deg g$ is $ab$, and all higher coefficients vanish. A field has no zero divisors, so $ab \ne 0$ and
$$\deg(fg) = \deg f + \deg g.$$
In particular $fg \ne 0$, and $\deg f \le \deg(fg)$.

Division. Let $g \ne 0$ with leading coefficient $b$. Since $K$ is a field, $b$ has an inverse, and $g_1 = b^{-1} g$ is monic of degree $\deg g$. By the division theorem, $f = q_1 g_1 + r$ with $\deg r < \deg g$. Then $f = (b^{-1} q_1) g + r$. For uniqueness, a division $f = qg + r$ with $\deg r < \deg g$ is the division $f = (bq) g_1 + r$ by the monic $g_1$, so $bq$ and $r$ are unique, and so is $q$.

The Euclidean condition. The remainder satisfies $r = 0$ or $\deg r < \deg g$, which is the condition of the definition with $N = \deg$ on $K[X] \setminus \{0\}$. $\square$

::: mathlib
`Polynomial.instEuclideanDomain` · `Mathlib.Algebra.Polynomial.FieldDivision`

The instance `EuclideanDomain K[X]` for `[Field K]`. The quotient and the remainder are `Polynomial.div` and `Polynomial.mod`, written `/` and `%`. The class `EuclideanDomain` asks for a well-founded relation `EuclideanDomain.r` in place of a function to $\mathbb{N}$. Here the relation is $\deg p < \deg q$ with $\deg 0 = \bot$, which is well-founded by `Polynomial.degree_lt_wf`. The field `EuclideanDomain.remainder_lt` is the degree bound `Polynomial.degree_mod_lt`, and `EuclideanDomain.mul_left_not_lt` is the inequality $\deg f \le \deg(fg)$, `Polynomial.degree_le_mul_left`. The instance gives `EuclideanDomain.gcd` on $K[X]$ and, through `EuclideanDomain.instIsPrincipalIdealRing`, the fact that $K[X]$ is a principal ideal domain.

<?decl Polynomial.instEuclideanDomain?>
:::

**Corollary (Roots and degree).** Let $K$ be a field and $p \in K[X]$ nonzero of degree $d$. Then $p$ has at most $d$ distinct roots in $K$.

*Proof.* Induction on $d$. For $d = 0$, $p$ is a nonzero constant and has no root. Let $d \ge 1$. If $p$ has no root, there is nothing to prove. If $p(a) = 0$, the factor theorem gives $p = (X - a) q$ with $\deg q = d - 1$ by the degree formula. If $b \ne a$ is a root of $p$, then $0 = p(b) = (b - a) q(b)$ and $b - a \ne 0$, so $q(b) = 0$. So the roots of $p$ are $a$ and the roots of $q$, which number at most $d - 1$ by the induction hypothesis. $\square$

### Examples

**Example (Two polynomials with the same values).** Over the field $\mathbb{F}_2$, the polynomials $X^2$ and $X$ are different elements of $\mathbb{F}_2[X]$: their coefficients in degree $1$ are $0$ and $1$. Their values agree: $0^2 = 0$ and $1^2 = 1$. So the map from $\mathbb{F}_2[X]$ to the functions $\mathbb{F}_2 \to \mathbb{F}_2$ is not injective. This is why the definition of a polynomial uses the coefficients, and not the function.

**Example (Horner and the remainder).** Let $p = X^3 - 2X + 5 \in \mathbb{Q}[X]$ and $a = 2$. The rule of Horner reads the coefficients $1, 0, -2, 5$ from the top: $1$, then $1 \cdot 2 + 0 = 2$, then $2 \cdot 2 - 2 = 2$, then $2 \cdot 2 + 5 = 9$. So $p(2) = 9$. The intermediate numbers $1, 2, 2$ are the coefficients of the quotient: $p = (X - 2)(X^2 + 2X + 2) + 9$. Expand to check: $(X - 2)(X^2 + 2X + 2) = X^3 - 2X - 4$, and $X^3 - 2X - 4 + 9 = p$. So $p \bmod (X - 2) = 9$, as the remainder theorem says.

**Example (A factorization from roots).** Let $p = X^3 - 6X^2 + 11X - 6 \in \mathbb{Z}[X]$. Then $p(1) = 1 - 6 + 11 - 6 = 0$, so $X - 1 \mid p$, and division gives $p = (X - 1)(X^2 - 5X + 6)$. The quotient has the roots $2$ and $3$, so $p = (X - 1)(X - 2)(X - 3)$. Here the factor theorem works over $\mathbb{Z}$, which is not a field, because $X - a$ is monic.

**Example (The Euclidean algorithm in $\mathbb{Q}[X]$).** Let $f = X^4 - 1$ and $g = X^3 - 1$. Division gives $f = X g + (X - 1)$, and then $g = (X^2 + X + 1)(X - 1) + 0$. So the last nonzero remainder is $X - 1$, and $\gcd(f, g) = X - 1$. By the theorem of Volume 6, Chapter 6, Section 1 on the Euclidean algorithm, $(f, g) = (X - 1)$ as ideals. Backward substitution gives the Bézout identity $X - 1 = f - X g$.

**Counterexample (Evaluation in a noncommutative ring).** Let $\mathbb{H}$ be the ring of quaternions, with $ij = k = -ji$. In $\mathbb{H}[X]$ the variable commutes with the constants, so $X \cdot C(j) = C(j) X$, the polynomial with the coefficient $j$ in degree $1$. Its value at $i$ is $j i = -k$. But the product of the values is $X(i) \cdot C(j)(i) = ij = k$. So evaluation is not multiplicative, and the factor theorem fails in this form: this is why `Polynomial.eval_mul` needs a commutative ring.

**Counterexample (Division over $\mathbb{Z}$).** In $\mathbb{Z}[X]$ there is no division of $X$ by $2X$ with $\deg r < 1$. Indeed $X = q \cdot 2X + r$ with $r$ a constant forces $r = 0$ and $2 q_0 = 1$ in $\mathbb{Z}$, which has no solution. So the division theorem needs a monic divisor, or a field. In fact $\mathbb{Z}[X]$ is not a Euclidean domain for any function, since the ideal $(2, X)$ is not principal.

### The library around it

Section 1 of this chapter treats the type and its coefficients, and Section 4 treats evaluation in general: `Polynomial.eval₂` along a ring homomorphism, `Polynomial.aeval` into an algebra, and the maps of coefficients. Section 5 is the guide to division: `Polynomial.modByMonic` and `Polynomial.divByMonic`, written `%ₘ` and `/ₘ`, work over any ring with a monic divisor. The identity of the division theorem is `Polynomial.modByMonic_add_div`, the degree bound is `Polynomial.degree_modByMonic_lt`, and the uniqueness is `Polynomial.div_modByMonic_unique`. Over a field, `Polynomial.mod_def` and `Polynomial.div_def` reduce `%` and `/` to the monic case, exactly as in the proof above.

A trap: the junk values. For $g = 0$ the library sets $p / 0 = 0$ and $p \% 0 = p$, so `Polynomial.degree_mod_lt` needs the hypothesis $q \ne 0$. For $p = 0$ the degree is $\bot$, the bottom of `WithBot ℕ`, while `Polynomial.natDegree` gives $0$. The degree formula of the proof is `Polynomial.degree_mul` under `[NoZeroDivisors R]`.

### Exercises

1. (A) Use the rule of Horner to compute $p(-1)$ and the quotient of $p = 2X^4 - 3X^2 + X - 7$ by $X + 1$ in $\mathbb{Z}[X]$.
2. (A) Show that $X - 1$ divides $X^n - 1$ in $R[X]$ for every commutative ring $R$ and every $n$, and give the quotient.
3. (A) Find the remainder of $X^{100}$ on division by $X^2 - 1$ in $\mathbb{Q}[X]$. Hint: write the remainder as $aX + b$ and evaluate at $1$ and $-1$.
4. (B) Let $R$ be a commutative ring and $a, b \in R$. Show that $a - b$ divides $p(a) - p(b)$ in $R$ for each $p \in R[X]$. Deduce that $p(7) - p(2)$ is a multiple of $5$ for each $p \in \mathbb{Z}[X]$.
5. (B) Over $\mathbb{Z}/8$, find four roots of $X^2 - 1$. Explain why this does not contradict the corollary on roots and degree, and find the step of its proof that fails.
6. (B) Compute $\gcd(X^3 + X + 1, X^2 + 1)$ in $\mathbb{F}_2[X]$ and in $\mathbb{Q}[X]$, with the Euclidean algorithm.
7. (C) Let $K$ be a field and $a_0, \dots, a_d \in K$ distinct, and $b_0, \dots, b_d \in K$. Show that exactly one $p \in K[X]$ of degree at most $d$ has $p(a_i) = b_i$ for all $i$. Hint: for the existence write down the polynomials of Lagrange; for the uniqueness use the corollary on roots and degree.

### Notes and history

The remainder theorem and the factor theorem are in every text on algebra. The rule of Horner carries the name of William George Horner, and the same scheme of computation appears in much older Chinese texts. The construction of $R[X]$ as finitely supported sequences is the one of Bourbaki and of Lang, *Algebra*, Chapter IV.

### Reference

<?reference?>
