---
title: Rational functions and their values
kind: theory
modules:
  - Mathlib.FieldTheory.RatFunc.Defs
  - Mathlib.FieldTheory.RatFunc.AsPolynomial
explains:
  E3: [RatFunc, RatFunc.eval]
  E2: [RatFunc.eval_add, RatFunc.eval_mul, RatFunc.eval_X, RatFunc.eval_C, RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero]
  E1: auto
families: []
requires: [V06.C03, V06.C05, V06.C06, V11.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Rational functions and their values

### Overview

A rational function in one variable is a quotient $p/q$ of two polynomials with $q \neq 0$. Over a field $K$, these quotients form the field $K(X)$, the field of fractions of the polynomial ring $K[X]$. It is the simplest transcendental extension of $K$, and Section 2 describes its library in Mathlib. This section gives the two definitions with full proofs of their first properties: the field `RatFunc K` itself, and the value of a rational function at a point.

The value at a point needs care. The fraction $(X^2 - 1)/(X - 1)$ is the same element of $K(X)$ as $X + 1$, so its value at $1$ must be $2$, although the given numerator and denominator both vanish at $1$. So the definition first reduces the fraction to lowest terms, and then evaluates the numerator and the denominator. At a pole, where the reduced denominator vanishes, Mathlib gives the junk value $0$. So evaluation is additive and multiplicative only away from the poles. The main theorem of the section proves this with an exact hypothesis.

The section uses the field of fractions of a domain (Volume 6, Chapter 3), the polynomial ring and evaluation (Volume 6, Chapter 5), the greatest common divisor in $K[X]$ (Volume 6, Chapter 6), and transcendental elements (Chapter 2, Section 1).

### Definitions

**Definition (Field of rational functions).** Let $K$ be a domain. The field of rational functions $K(X)$ is the field of fractions of $K[X]$. Its elements are the classes $p/q$ of the pairs $(p, q)$ of polynomials with $q \neq 0$, where $p/q = p'/q'$ if and only if $p q' = p' q$. The operations are $p/q + p'/q' = (p q' + p' q)/(q q')$ and $(p/q)(p'/q') = (p p')/(q q')$.

Rational functions are needed because $K[X]$ is not a field: $X$ has no inverse in it. The field $K(X)$ is the smallest field that contains $K[X]$. Its first properties are these.

1. The map $K[X] \to K(X)$, $p \mapsto p/1$, is an injective ring homomorphism, so $K \subseteq K[X] \subseteq K(X)$. This holds for the field of fractions of each domain (Volume 6, Chapter 3).
2. The element $X$ is transcendental over $K$. If $p \in K[X]$ and $p(X) = 0$ in $K(X)$, then $p/1 = 0/1$, so $p = 0$ by property 1. The value $p(X)$ is $p$ itself.
3. Let $K$ be a field. Then each $x \in K(X)$ has exactly one reduced form $x = p/q$ with $\gcd(p, q) = 1$ and $q$ monic. For existence, write $x = p_0/q_0$, let $g = \gcd(p_0, q_0)$, and divide $p_0$ and $q_0$ by $c g$, where $c$ is the leading coefficient of $q_0/g$. For uniqueness, let $p/q = p'/q'$ be two reduced forms. Then $p q' = p' q$, so $q$ divides $p q'$. Since $\gcd(p, q) = 1$, $q$ divides $q'$ (Volume 6, Chapter 6). In the same way $q'$ divides $q$. Both are monic, so $q = q'$, and then $p = p'$.

In property 3, $p$ is the numerator $\operatorname{num}(x)$ and $q$ is the denominator $\operatorname{denom}(x)$ of $x$.

::: mathlib
`RatFunc` · `Mathlib.FieldTheory.RatFunc.Defs`

The type `RatFunc K` is a structure with one field, `RatFunc.toFractionRing`, an element of `FractionRing (Polynomial K)`, and the constructor `RatFunc.ofFractionRing`. Mathlib defines it for each commutative ring `K`, but the field structure `RatFunc.instField` needs `[IsDomain K]`, and `RatFunc.num` and `RatFunc.denom` need `[Field K]`. The wrapper keeps the general instances of `FractionRing` away from `RatFunc K`. The instance `RatFunc.instIsFractionRingPolynomial` gives back the general theory of fraction fields, and `RatFunc.transcendental_X` is property 2.

<?decl RatFunc?>
:::

**Definition (Value of a rational function).** Let $K$ and $L$ be fields, $f \colon K \to L$ a ring homomorphism and $a \in L$. For a polynomial $p = \sum_j c_j X^j \in K[X]$, put $p^f(a) = \sum_j f(c_j) a^j \in L$. For $x \in K(X)$ with reduced form $p/q$, the value of $x$ at $a$ along $f$ is
$$\operatorname{ev}_{f,a}(x) = \frac{p^f(a)}{q^f(a)} \quad \text{if } q^f(a) \neq 0, \qquad \operatorname{ev}_{f,a}(x) = 0 \quad \text{if } q^f(a) = 0.$$

A point $a$ with $q^f(a) = 0$ is a pole of $x$. The definition uses the reduced form, so the value does not depend on a choice of the fraction. The map $f$ lets the coefficients and the point live in different fields, as for the value of a rational function over $\mathbb{Q}$ at a complex number. The first properties are these.

1. $\operatorname{ev}_{f,a}(X) = a$, since the reduced form of $X$ is $X/1$.
2. $\operatorname{ev}_{f,a}(c) = f(c)$ for a constant $c \in K$, since its reduced form is $c/1$.
3. For a polynomial $p$, $\operatorname{ev}_{f,a}(p) = p^f(a)$: the reduced form is $p/1$, and $1^f(a) = 1$. A polynomial has no pole.
4. $\operatorname{ev}_{f,a}(0) = 0$ and $\operatorname{ev}_{f,a}(1) = 1$.

::: mathlib
`RatFunc.eval` · `Mathlib.FieldTheory.RatFunc.AsPolynomial`

The definition `RatFunc.eval f a x = (num x).eval₂ f a / (denom x).eval₂ f a`, where `Polynomial.eval₂ f a p` is $p^f(a)$. There is no case split: in Mathlib $u / 0 = 0$, so the junk value at a pole comes from the division (`RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero`). The fields `K` and `L` must be in the same universe. Properties 1 and 2 are `RatFunc.eval_X` and `RatFunc.eval_C`.

<?decl RatFunc.eval?>
:::

### Theorems and proofs

**Lemma (Any fraction computes the value).** Let $f \colon K \to L$ and $a \in L$ be as in the definition. Let $x = p/q$ with $p, q \in K[X]$ and $q^f(a) \neq 0$, not necessarily in reduced form. Then $a$ is not a pole of $x$, and $\operatorname{ev}_{f,a}(x) = p^f(a)/q^f(a)$.

*Proof.* The map $K[X] \to L$, $r \mapsto r^f(a)$, is a ring homomorphism: it is the composition of the map of coefficients by $f$ and the evaluation at $a$ (Volume 6, Chapter 5). Let $x = n/d$ be the reduced form. From $p/q = n/d$ it follows that $p d = n q$. So $d$ divides $n q$, and since $\gcd(n, d) = 1$, $d$ divides $q$ (Volume 6, Chapter 6). Write $q = d h$. Then $q^f(a) = d^f(a) \, h^f(a) \neq 0$, so $d^f(a) \neq 0$, and $a$ is not a pole. Apply the homomorphism to $p d = n q$:
$$p^f(a) \, d^f(a) = n^f(a) \, q^f(a).$$
Divide by $d^f(a) \, q^f(a) \neq 0$. This gives $n^f(a)/d^f(a) = p^f(a)/q^f(a)$, and the left side is $\operatorname{ev}_{f,a}(x)$ by the definition. $\square$

**Theorem (Values of sums and products).** Let $f \colon K \to L$ be a ring homomorphism of fields, $a \in L$, and $x, y \in K(X)$ such that $a$ is a pole of neither $x$ nor $y$. Then
$$\operatorname{ev}_{f,a}(x + y) = \operatorname{ev}_{f,a}(x) + \operatorname{ev}_{f,a}(y), \qquad \operatorname{ev}_{f,a}(x y) = \operatorname{ev}_{f,a}(x) \, \operatorname{ev}_{f,a}(y).$$

*Proof.* Let $x = n_1/d_1$ and $y = n_2/d_2$ be the reduced forms, with $d_1^f(a) \neq 0$ and $d_2^f(a) \neq 0$. Then
$$x + y = \frac{n_1 d_2 + n_2 d_1}{d_1 d_2}, \qquad x y = \frac{n_1 n_2}{d_1 d_2},$$
and $(d_1 d_2)^f(a) = d_1^f(a) \, d_2^f(a) \neq 0$, since $r \mapsto r^f(a)$ is a ring homomorphism and $L$ is a field. These fractions need not be reduced, but the lemma applies to them. So
$$\operatorname{ev}_{f,a}(x + y) = \frac{n_1^f(a) d_2^f(a) + n_2^f(a) d_1^f(a)}{d_1^f(a) \, d_2^f(a)} = \frac{n_1^f(a)}{d_1^f(a)} + \frac{n_2^f(a)}{d_2^f(a)} = \operatorname{ev}_{f,a}(x) + \operatorname{ev}_{f,a}(y).$$
The computation for $x y$ is the same, with the product $n_1^f(a) n_2^f(a)$ in the numerator. $\square$

The hypothesis is on $x$ and $y$, not on $x + y$. The counterexample below shows that it is needed: a sum of two functions with a pole can have no pole.

::: mathlib
`RatFunc.eval_add` · `Mathlib.FieldTheory.RatFunc.AsPolynomial`

The statement `eval f a (x + y) = eval f a x + eval f a y` under the two hypotheses `Polynomial.eval₂ f a x.denom ≠ 0` and `Polynomial.eval₂ f a y.denom ≠ 0`. The product is `RatFunc.eval_mul`, with the same hypotheses. A rewrite with these lemmas leaves the two hypotheses as side goals.

<?decl RatFunc.eval_add?>
:::

### Examples

**Example (A reduced form).** Over $\mathbb{Q}$, let $x = (X^2 - 1)/(2X^2 - 2X)$. The numerator is $(X - 1)(X + 1)$ and the denominator is $2X(X - 1)$, with greatest common divisor $X - 1$. So $x = (X + 1)/(2X)$. The denominator $2X$ is not monic, so divide both by $2$: the reduced form is $\operatorname{num}(x) = \frac{1}{2} X + \frac{1}{2}$ and $\operatorname{denom}(x) = X$.

**Example (Rational functions over $\mathbb{Z}$).** The ring $\mathbb{Z}$ is a domain but not a field, and $\mathbb{Z}(X)$ is the field of fractions of $\mathbb{Z}[X]$. It contains $X/2$, the class of the pair $(X, 2)$. It is isomorphic to $\mathbb{Q}(X)$: each element of $\mathbb{Q}(X)$ is $p/q$ with $p, q \in \mathbb{Q}[X]$, and multiplication of $p$ and $q$ by a common denominator $N$ of their coefficients gives $p/q = (N p)/(N q)$ with $N p, N q \in \mathbb{Z}[X]$. The reduced form of property 3 needs a field: in $\mathbb{Z}[X]$ the element $2$ is not a unit, so $X/2$ has no form with a monic denominator.

**Example (A removable zero of the denominator).** Let $f = \mathrm{id}_{\mathbb{Q}}$, $a = 1$ and $x = (X^2 - 1)/(X - 1)$. The reduced form is $(X + 1)/1$, so $\operatorname{ev}_{f,1}(x) = 2$. The given fraction would give $0/0$. The lemma does not apply to it, because its denominator vanishes at $1$.

**Example (Coefficients and point in different fields).** Let $f \colon \mathbb{Q} \to \mathbb{R}$ be the inclusion, $a = \sqrt 2$ and $x = (X^2 + 1)/(X - 1)$, a reduced form. Then $\operatorname{ev}_{f,a}(x) = 3/(\sqrt 2 - 1) = 3(\sqrt 2 + 1)$. For $y = 1/(X^2 - 2)$, the point $\sqrt 2$ is a pole, and $\operatorname{ev}_{f,a}(y) = 0$ is the junk value, although $y$ has no pole in $\mathbb{Q}$.

**Counterexample (The hypothesis on the poles).** Let $f = \mathrm{id}_{\mathbb{Q}}$, $a = 0$, $x = 1/X$ and $y = (X - 1)/X$. Both are reduced, and $0$ is a pole of both, so $\operatorname{ev}_{f,0}(x) = \operatorname{ev}_{f,0}(y) = 0$. But $x + y = X/X = 1$, so $\operatorname{ev}_{f,0}(x + y) = 1 \neq 0 + 0$. For the product, $x \cdot X = 1$ gives $\operatorname{ev}_{f,0}(x X) = 1$, while $\operatorname{ev}_{f,0}(x) \operatorname{ev}_{f,0}(X) = 0 \cdot 0 = 0$.

### The library around it

Section 2 describes the rest of the library of `RatFunc`: the universal property, the degree, the valuation at infinity, the substitution $X \mapsto X + r$ and the theorem of Lüroth. The construction from pairs is `RatFunc.mk`, with `RatFunc.mk_eq_div`, and `RatFunc.liftOn` defines a function on `RatFunc K` from a function on pairs. The properties of the reduced form are `RatFunc.num_div_denom`, `RatFunc.isCoprime_num_denom` and `RatFunc.monic_denom`. The reference table lists the declarations of the section.

### Exercises

1. (A) Find the reduced form of $(X^3 - X)/(X^2 + 2X + 1)$ over $\mathbb{Q}$.
2. (A) Compute $\operatorname{ev}_{\mathrm{id}, 2}$ of $(X^3 - 8)/(X^2 - 4)$ over $\mathbb{Q}$. Which given numerator and denominator vanish at $2$?
3. (A) Show that $\operatorname{ev}_{f,a}(x) \neq 0$ implies that $a$ is not a pole of $x$, and give an $x$ with no pole at $a$ and $\operatorname{ev}_{f,a}(x) = 0$.
4. (B) Let $f = \mathrm{id}_K$ and $a \in K$. Show that the rational functions without a pole at $a$ form a subring $R_a$ of $K(X)$, that $\operatorname{ev}_{\mathrm{id},a}$ is a ring homomorphism $R_a \to K$, and that its kernel is the ideal of the $x \in R_a$ whose numerator vanishes at $a$.
5. (B) Let $x \in K(X)$ have no pole at $a$ and $\operatorname{ev}_{f,a}(x) \neq 0$. Show that $\operatorname{ev}_{f,a}(x^{-1}) = \operatorname{ev}_{f,a}(x)^{-1}$.
6. (C) Let $K$ be an infinite field and $x, y \in K(X)$. Suppose that $\operatorname{ev}_{\mathrm{id},a}(x) = \operatorname{ev}_{\mathrm{id},a}(y)$ for all but finitely many $a \in K$. Show that $x = y$. Show by an example over $\mathbb{F}_2$ that the hypothesis "infinite" is needed.

### Notes and history

The field $K(X)$ is the function field of the projective line over $K$. Its elements are the rational functions of the classical theory of equations, and the reduced form $p/q$ is the form in lowest terms of elementary algebra.

### Reference

<?reference?>
