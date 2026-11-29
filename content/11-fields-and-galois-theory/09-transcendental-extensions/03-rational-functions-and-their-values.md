---
title: Rational functions and their values
kind: theory
modules:
  - Mathlib.FieldTheory.RatFunc.Defs
  - Mathlib.FieldTheory.RatFunc.AsPolynomial
  - Mathlib.FieldTheory.RatFunc.Basic
  - Mathlib.FieldTheory.RatFunc.Valuation
explains:
  E3: [RatFunc, RatFunc.eval]
  E2: [RatFunc.eval_add, RatFunc.eval_mul, RatFunc.eval_X, RatFunc.eval_C, RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero, RatFunc.C, RatFunc.X, Polynomial.idealX, RatFunc.num, RatFunc.denom, RatFunc.instField, RatFunc.liftOn, RatFunc.liftOn', RatFunc.induction_on, RatFunc.liftMonoidWithZeroHom, RatFunc.liftRingHom, RatFunc.liftAlgHom, RatFunc.map, RatFunc.mapRingHom, RatFunc.mapAlgHom, RatFunc.CompletionAtInfty]
  E1: auto
lower:
  RatFunc.num: "the numerator of the reduced form, which property 3 of the definition RatFunc proves to exist"
  RatFunc.denom: "the denominator of the reduced form, which property 3 of the definition RatFunc proves to exist"
  RatFunc.instField: "the instance that carries the field structure of the definition RatFunc"
  RatFunc.liftOn: "the passage from a compatible function on pairs to a function on fractions, a quotient construction"
  RatFunc.liftOn': "a variant of RatFunc.liftOn with a weaker hypothesis, which implies the compatibility in one line"
  RatFunc.induction_on: "the fact that each rational function is a quotient of polynomials"
  RatFunc.liftMonoidWithZeroHom: "the multiplicative part of the universal property of RatFunc.liftAlgHom"
  RatFunc.liftRingHom: "the universal property of RatFunc.liftAlgHom for ring maps"
  RatFunc.liftAlgHom: "the universal property of the field of fractions of Volume 6, Chapter 3, for the ring K[X]"
  RatFunc.map: "the multiplicative part of RatFunc.mapRingHom"
  RatFunc.mapRingHom: "a direct consequence of the universal property RatFunc.liftRingHom"
  RatFunc.mapAlgHom: "the version of RatFunc.mapRingHom for algebra maps"
  RatFunc.CompletionAtInfty: "a completion of RatFunc for the valuation at infinity, used in the arithmetic of function fields rather than in field theory"
  RatFunc.C: "the API of the definition RatFunc: the inclusion of the constants, Polynomial.C followed by the map into the field of fractions"
  RatFunc.X: "the API of the definition RatFunc: the image of the variable Polynomial.X"
  Polynomial.idealX: "a tool for the valuation at the point 0 on RatFunc K: the prime ideal (X) of K[X] as a point of the height one spectrum"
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

A rational function in one variable is a quotient $p/q$ of two polynomials with $q \neq 0$. Over a field $K$, these quotients form the field $K(X)$, the field of fractions of the polynomial ring $K[X]$. It is the simplest transcendental extension of $K$, and Section 2 describes its library in Mathlib. This section gives the two main definitions with full proofs of their first properties: the field `RatFunc K` itself, and the value of a rational function at a point. It also proves the universal property of $K(X)$, which gives the maps from $K(X)$ to other fields.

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

**Definition (A function given on fractions).** Let $K$ be a domain and $P$ a set. A function $F$ from the pairs $(p, q)$ of polynomials with $q \neq 0$ to $P$ is compatible if $F(p, q) = F(p', q')$ whenever $p q' = p' q$. A compatible $F$ defines the function $p/q \mapsto F(p, q)$ on $K(X)$.

Compatibility follows from the weaker condition $F(a p, a q) = F(p, q)$ for $a \neq 0$. Indeed, if $p q' = p' q$, then $F(p, q) = F(q' p, q' q) = F(q p', q q') = F(p', q')$. In the same way, a statement holds for each element of $K(X)$ if it holds for each quotient $p/q$ with $q \neq 0$, because each element is such a quotient.

::: mathlib
`RatFunc.liftOn` · `Mathlib.FieldTheory.RatFunc.Defs`

`RatFunc.liftOn x f H` is the value at `x` of the function given by `f : K[X] → K[X] → P`, where `H` is the compatibility for denominators in `K[X]⁰`. The weaker condition is `RatFunc.liftOn'`, under `[IsDomain K]`. The statement for each element is `RatFunc.induction_on`, which asks for `P (algebraMap _ _ p / algebraMap _ _ q)` for all `q ≠ 0`.

<?decl RatFunc.liftOn?>
:::

**Definition (Completion at infinity).** Let $K$ be a field. Section 2 defines the valuation at infinity of $K(X)$, whose value at $x \neq 0$ is, in the multiplicative notation of Section 2, the exponential of $\deg \operatorname{num}(x) - \deg \operatorname{denom}(x)$. The completion of $K(X)$ at infinity is the completion of $K(X)$ for the uniform structure of this valuation.

The element $X^{-1}$ has the exponential of $-1$ as its value, and the completion is a field of Laurent series in $X^{-1}$. In Mathlib it is `RatFunc.CompletionAtInfty K`, defined as `UniformSpace.Completion` of `RatFunc K` for the uniform structure of `RatFunc.inftyValuation`, with a derived `Field` instance.

**Definition (Constants and the variable).** Let $K$ be a domain. The constant map $C \colon K \to K(X)$ sends $c$ to $c/1$, and the variable of $K(X)$ is the element $X/1$.

These two maps let one write the elements of $K(X)$ in the usual way, as $p(X)/q(X)$ with $p$ and $q$ built from constants and the variable. By property 1, $C$ is injective, and the variable is not $0$.

**Definition (The prime $(X)$).** Let $K$ be a field. The ideal $(X)$ of $K[X]$ is a nonzero prime ideal, because $K[X]/(X) \cong K$ is a field.

The ring $K[X]$ is a principal ideal domain, so its nonzero prime ideals are its points of height one. The point $(X)$ gives the valuation of $K(X)$ at the point $0$: the order of vanishing of a rational function at $0$. Section 2 describes this valuation.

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

**Proposition (Universal property).** Let $K$ be a domain, $L$ a field and $\varphi \colon K[X] \to L$ a ring homomorphism with $\varphi(q) \neq 0$ for each $q \neq 0$. Then there is exactly one ring homomorphism $\tilde\varphi \colon K(X) \to L$ with $\tilde\varphi(p/1) = \varphi(p)$, and $\tilde\varphi(p/q) = \varphi(p)/\varphi(q)$. If $\varphi$ is a homomorphism of $S$-algebras for a ring $S$, then so is $\tilde\varphi$.

*Proof.* The function $(p, q) \mapsto \varphi(p)/\varphi(q)$ is compatible: from $p q' = p' q$ follows $\varphi(p)\varphi(q') = \varphi(p')\varphi(q)$. The rules for the sum and the product of fractions show that $\tilde\varphi$ is a ring homomorphism. For uniqueness, a homomorphism $\psi$ with $\psi(p/1) = \varphi(p)$ satisfies $\psi(p/q)\,\varphi(q) = \varphi(p)$. The last statement holds because the scalars of $S$ act through $K[X]$. $\square$

**Corollary (Induced maps).** Let $K$ and $K'$ be domains and $\varphi \colon K[X] \to K'[X]$ a ring homomorphism with $\varphi(q) \neq 0$ for each $q \neq 0$. Then $p/q \mapsto \varphi(p)/\varphi(q)$ is a ring homomorphism $K(X) \to K'(X)$.

*Proof.* Apply the proposition to $\varphi$ followed by the inclusion $K'[X] \to K'(X)$, which is injective. $\square$

The value of a rational function is not of this form when $a$ is algebraic over $f(K)$: then the map $p \mapsto p^f(a)$ sends some nonzero polynomial to $0$. That is why the definition of $\operatorname{ev}_{f,a}$ above needs the reduced form and a junk value.

::: mathlib
`RatFunc.liftAlgHom` · `Mathlib.FieldTheory.RatFunc.Basic`

For `φ : K[X] →ₐ[S] L` into a field and `hφ : K[X]⁰ ≤ L⁰.comap φ`, the map `RatFunc.liftAlgHom φ hφ : K⟮X⟯ →ₐ[S] L`. The hypothesis says that `φ` sends nonzero divisors to nonzero divisors. The formula is `RatFunc.liftAlgHom_apply_div`. The versions for ring maps and for monoid maps with zero are `RatFunc.liftRingHom` and `RatFunc.liftMonoidWithZeroHom`. The corollary is `RatFunc.mapRingHom`.

<?decl RatFunc.liftAlgHom?>
:::

### Examples

**Example (A reduced form).** Over $\mathbb{Q}$, let $x = (X^2 - 1)/(2X^2 - 2X)$. The numerator is $(X - 1)(X + 1)$ and the denominator is $2X(X - 1)$, with greatest common divisor $X - 1$. So $x = (X + 1)/(2X)$. The denominator $2X$ is not monic, so divide both by $2$: the reduced form is $\operatorname{num}(x) = \frac{1}{2} X + \frac{1}{2}$ and $\operatorname{denom}(x) = X$.

**Example (Rational functions over $\mathbb{Z}$).** The ring $\mathbb{Z}$ is a domain but not a field, and $\mathbb{Z}(X)$ is the field of fractions of $\mathbb{Z}[X]$. It contains $X/2$, the class of the pair $(X, 2)$. It is isomorphic to $\mathbb{Q}(X)$: each element of $\mathbb{Q}(X)$ is $p/q$ with $p, q \in \mathbb{Q}[X]$, and multiplication of $p$ and $q$ by a common denominator $N$ of their coefficients gives $p/q = (N p)/(N q)$ with $N p, N q \in \mathbb{Z}[X]$. The reduced form of property 3 needs a field: in $\mathbb{Z}[X]$ the element $2$ is not a unit, so $X/2$ has no form with a monic denominator.

**Example (A removable zero of the denominator).** Let $f = \mathrm{id}_{\mathbb{Q}}$, $a = 1$ and $x = (X^2 - 1)/(X - 1)$. The reduced form is $(X + 1)/1$, so $\operatorname{ev}_{f,1}(x) = 2$. The given fraction would give $0/0$. The lemma does not apply to it, because its denominator vanishes at $1$.

**Example (Coefficients and point in different fields).** Let $f \colon \mathbb{Q} \to \mathbb{R}$ be the inclusion, $a = \sqrt 2$ and $x = (X^2 + 1)/(X - 1)$, a reduced form. Then $\operatorname{ev}_{f,a}(x) = 3/(\sqrt 2 - 1) = 3(\sqrt 2 + 1)$. For $y = 1/(X^2 - 2)$, the point $\sqrt 2$ is a pole, and $\operatorname{ev}_{f,a}(y) = 0$ is the junk value, although $y$ has no pole in $\mathbb{Q}$.

**Counterexample (The hypothesis on the poles).** Let $f = \mathrm{id}_{\mathbb{Q}}$, $a = 0$, $x = 1/X$ and $y = (X - 1)/X$. Both are reduced, and $0$ is a pole of both, so $\operatorname{ev}_{f,0}(x) = \operatorname{ev}_{f,0}(y) = 0$. But $x + y = X/X = 1$, so $\operatorname{ev}_{f,0}(x + y) = 1 \neq 0 + 0$. For the product, $x \cdot X = 1$ gives $\operatorname{ev}_{f,0}(x X) = 1$, while $\operatorname{ev}_{f,0}(x) \operatorname{ev}_{f,0}(X) = 0 \cdot 0 = 0$.

### The library around it

Section 2 describes the rest of the library of `RatFunc`: the universal property, the degree, the valuation at infinity, the substitution $X \mapsto X + r$ and the theorem of Lüroth. The construction from pairs is `RatFunc.mk`, with `RatFunc.mk_eq_div`, and `RatFunc.liftOn` defines a function on `RatFunc K` from a function on pairs. The properties of the reduced form are `RatFunc.num_div_denom`, `RatFunc.isCoprime_num_denom` and `RatFunc.monic_denom`. The reference table lists the declarations of the section.

- `RatFunc.C`: the ring map `K →+* RatFunc K` of the constants; `RatFunc.algebraMap_C` says that it is `Polynomial.C` followed by the map from polynomials, and `RatFunc.C_injective` gives its injectivity.
- `RatFunc.X`: the variable as an element of `RatFunc K`; `RatFunc.algebraMap_X` says that it is the image of `Polynomial.X`, and `RatFunc.X_ne_zero` says that it is not $0$ over a field.
- `RatFunc.instField`: the instance `Field (RatFunc K)` under `[IsDomain K]`, with the operations of the definition.
- `RatFunc.num` and `RatFunc.denom`: for a field `K`, the numerator and the denominator of the reduced form of property 3, with `RatFunc.num_div_denom`.
- `RatFunc.liftMonoidWithZeroHom` and `RatFunc.liftRingHom`: the universal property for a map `K[X] →*₀ G₀` into a group with zero, and for a ring map into a field.
- `RatFunc.map`: the induced map `R⟮X⟯ →* S⟮X⟯` of a multiplicative map `φ : R[X] →* S[X]` with the condition on nonzero divisors; `RatFunc.mapRingHom` and `RatFunc.mapAlgHom` are the versions for ring maps and for algebra maps.
- `Polynomial.idealX`: for a field `K`, the ideal of `K[X]` generated by `X` as an element of `IsDedekindDomain.HeightOneSpectrum (Polynomial K)`; `Polynomial.valuation_X_eq_neg_one` gives the value of `RatFunc.X` for its valuation.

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
