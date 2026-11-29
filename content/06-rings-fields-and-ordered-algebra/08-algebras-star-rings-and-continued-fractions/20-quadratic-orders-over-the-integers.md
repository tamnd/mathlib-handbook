---
title: Quadratic orders over the integers
kind: theory
modules:
  - Mathlib.Algebra.QuadraticAlgebra.Int
  - Mathlib.Algebra.QuadraticAlgebra.BaseChange
explains:
  E3: [QuadraticAlgebra.Int.isIntegralClosure_iff]
  E2: [QuadraticAlgebra.baseChangeEquiv, QuadraticAlgebra.isPushout, QuadraticAlgebra.Int.isDomain_iff, QuadraticAlgebra.Int.exists_im_den_sq_mul, QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul, QuadraticAlgebra.Int.isIntegrallyClosed_iff, QuadraticAlgebra.Int.algEquivIntegralClosure]
  E1: auto
lower:
  QuadraticAlgebra.baseChangeEquiv: "the isomorphism of the tensor product with the quadratic algebra over the new ring, given by the pushout QuadraticAlgebra.isPushout through Algebra.IsPushout.equiv"
  QuadraticAlgebra.isPushout: "the statement that QuadraticAlgebra commutes with extension of scalars, a consequence of the basis QuadraticAlgebra.basis"
  QuadraticAlgebra.Int.isDomain_iff: "the integer form of QuadraticAlgebra.isField_iff_not_isSquare_discr through the fraction ring over the rationals"
  QuadraticAlgebra.Int.exists_im_den_sq_mul: "a technical step of the proof of QuadraticAlgebra.Int.isIntegralClosure_iff, for the direction from a fundamental discriminant"
  QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul: "a technical step of the proof of QuadraticAlgebra.Int.isIntegralClosure_iff, for the direction to a fundamental discriminant"
  QuadraticAlgebra.Int.isIntegrallyClosed_iff: "a restatement of QuadraticAlgebra.Int.isIntegralClosure_iff with the fraction ring in place of the rational algebra"
  QuadraticAlgebra.Int.algEquivIntegralClosure: "the isomorphism with integralClosure given by QuadraticAlgebra.Int.isIntegralClosure_iff through IsIntegralClosure.equiv"
families: []
requires: [V06.C01, V06.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Quadratic orders over the integers

### Overview

Let $a, b \in \mathbb{Z}$. The quadratic algebra $\mathbb{Z}[\omega]$ of Section 4 has the basis $1, \omega$ over $\mathbb{Z}$ and the relation $\omega^2 = a + b\omega$. It sits inside the rational algebra $\mathbb{Q}[\omega]$ with the same relation. The ring $\mathbb{Z}[i]$ of Gaussian integers is the case $a = -1$, $b = 0$. The ring $\mathbb{Z}[(1 + \sqrt 5)/2]$ is the case $a = 1$, $b = 1$.

Number theory needs the ring of integers of $\mathbb{Q}[\omega]$: the set of elements that are roots of a monic polynomial with integer coefficients. This set always contains $\mathbb{Z}[\omega]$. The main theorem of this section says when the two are equal. The answer depends only on the discriminant $D = b^2 + 4a$: the order $\mathbb{Z}[\omega]$ is the full ring of integers if and only if $D$ is a fundamental discriminant. For example $\mathbb{Z}[\sqrt 5]$ has $D = 20$, which is not fundamental, and it misses the integral element $(1 + \sqrt 5)/2$.

The proof has two halves, and each half is a lemma with its own Lean name. One lemma bounds the denominator of an integral element by the square factors of $D$. The other lemma builds an integral element outside $\mathbb{Z}[\omega]$ from each admissible square factor of $D$. The section also proves that $\mathbb{Z}[\omega]$ is a domain if and only if $D$ is not a square, and it shows that $\mathbb{Q}[\omega]$ is the base change of $\mathbb{Z}[\omega]$ from $\mathbb{Z}$ to $\mathbb{Q}$.

The section uses the norm $N$, the trace $T$ and the identity $4N(z) = T(z)^2 - D\,y^2$ for $z = x + y\omega$ from Section 4, and the notion of an integral element, a root of a monic polynomial with integer coefficients. Volume 9 develops integral elements in full. The section also uses one fact from commutative algebra: an element $z = x + y\omega$ of $\mathbb{Q}[\omega]$ is integral over $\mathbb{Z}$ if and only if $T(z) \in \mathbb{Z}$ and $N(z) \in \mathbb{Z}$. Section 4 gives the proof of this criterion as `QuadraticAlgebra.isIntegral_iff`. It rests on the fact that $\mathbb{Z}$ is integrally closed in $\mathbb{Q}$, which is the rational root theorem.

### Definitions

For $z = x + y\omega$ in $\mathbb{Q}[\omega]$, write $x = \operatorname{re} z$ and $y = \operatorname{im} z$, as Mathlib does. Then
$$T(z) = 2x + by, \qquad N(z) = x^2 + bxy - ay^2, \qquad 4N(z) = T(z)^2 - D y^2.$$

**Definition (Fundamental discriminant).** An integer $D$ is a fundamental discriminant if $D \equiv 0$ or $1 \pmod 4$, if $D = 4m$ implies $m \equiv 2$ or $3 \pmod 4$, and if no square of an odd prime divides $D$.

A discriminant $D = b^2 + 4a$ is always $0$ or $1$ modulo $4$, since $b^2 \equiv 0$ or $1 \pmod 4$. The other two conditions say that $D$ is not a square times a smaller discriminant. The examples are $-4$, $-3$, $5$, $8$ and $-7$. The numbers $-16 = 4 \cdot (-4)$, $20 = 4 \cdot 5$ and $-27 = 9 \cdot (-3)$ are discriminants that are not fundamental.

::: mathlib
`Int.IsFundamentalDiscr` · `Mathlib.NumberTheory.FundamentalDiscriminant`

A predicate on `ℤ` with the three conditions of the definition. The criterion `Int.isFundamentalDiscr_iff_forall_prime` is the form that the proofs of this section use.

<?decl Int.IsFundamentalDiscr?>
:::

**Lemma (Prime form).** An integer $D$ is a fundamental discriminant if and only if $D \equiv 0$ or $1 \pmod 4$ and there is no prime $p$ with $D = p^2 e$ and $e \equiv 0$ or $1 \pmod 4$.

*Proof.* Assume that $D$ is fundamental and that $D = p^2 e$ with $e \equiv 0, 1 \pmod 4$. If $p$ is odd, then $p^2 \mid D$, which the definition excludes. If $p = 2$, then $D = 4e$ with $e \equiv 0, 1 \pmod 4$, which the definition also excludes. Conversely, assume the prime condition. If an odd prime $p$ has $p^2 \mid D$, write $D = p^2 e$. Since $p^2 \equiv 1 \pmod 4$, $e \equiv D \pmod 4$, so $e \equiv 0, 1 \pmod 4$, a contradiction. If $D = 4m$ with $m \equiv 0, 1 \pmod 4$, then $p = 2$ and $e = m$ give a contradiction. $\square$

**Definition (Quadratic order).** The ring $\mathbb{Z}[\omega]$ is the integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$ if each element of $\mathbb{Q}[\omega]$ that is integral over $\mathbb{Z}$ lies in $\mathbb{Z}[\omega]$. It is integrally closed if each element of its ring of fractions that is integral over $\mathbb{Z}[\omega]$ lies in $\mathbb{Z}[\omega]$.

The ring $\mathbb{Z}[\omega]$ is integral over $\mathbb{Z}$, because it is a finitely generated $\mathbb{Z}$-module. So the integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$ always contains $\mathbb{Z}[\omega]$, and the question is only whether it is larger. Mathlib makes $\mathbb{Q}[\omega]$ the ring of fractions of $\mathbb{Z}[\omega]$, by the instance `QuadraticAlgebra.Int.instIsFractionRingIntRatCast`. The reason: each $z \in \mathbb{Q}[\omega]$ has the form $w / n$ with $w \in \mathbb{Z}[\omega]$ and $n$ a positive integer.

### Theorems and proofs

**Proposition (Domains).** The ring $\mathbb{Z}[\omega]$ is a domain if and only if $D$ is not a square in $\mathbb{Z}$.

*Proof.* The element $2\omega - b$ satisfies $(2\omega - b)^2 = 4\omega^2 - 4b\omega + b^2 = 4a + b^2 = D$. If $D = s^2$, then $(2\omega - b - s)(2\omega - b + s) = D - s^2 = 0$, and both factors are nonzero because their coefficient of $\omega$ is $2$. So $\mathbb{Z}[\omega]$ is not a domain. Conversely, assume that $D$ is not a square in $\mathbb{Z}$. Then $D$ is not a square in $\mathbb{Q}$, since a rational square root of an integer is an integer. Let $z = x + y\omega \neq 0$ in $\mathbb{Q}[\omega]$. If $y = 0$, then $N(z) = x^2 \neq 0$. If $y \neq 0$ and $N(z) = 0$, then $D = (T(z)/y)^2$, a contradiction. So $N(z) \neq 0$, and $z^{-1} = N(z)^{-1} \bar z$. Thus $\mathbb{Q}[\omega]$ is a field, and its subring $\mathbb{Z}[\omega]$ is a domain. $\square$

::: mathlib
`QuadraticAlgebra.Int.isDomain_iff` · `Mathlib.Algebra.QuadraticAlgebra.Int`

The statement `IsDomain (QuadraticAlgebra ℤ a b) ↔ ¬ IsSquare (discr a b)`. The proof in Mathlib reduces it to `QuadraticAlgebra.isField_iff_not_isSquare_discr` over `ℚ` through the ring of fractions.

<?decl QuadraticAlgebra.Int.isDomain_iff?>
:::

**Lemma (Denominators of integral elements).** Let $z \in \mathbb{Q}[\omega]$ be integral over $\mathbb{Z}$, and let $d \ge 1$ be the denominator of $\operatorname{im} z$ in lowest terms. Then $D = d^2 e$ for an integer $e \equiv 0$ or $1 \pmod 4$. Also, $d z \in \mathbb{Z}[\omega]$, and $z \in \mathbb{Z}[\omega]$ if and only if $d = 1$.

*Proof.* Put $t = T(z)$ and $n = N(z)$. These are integers by the criterion for integrality. Write $\operatorname{im} z = u/d$ with $\gcd(u, d) = 1$. The identity $4N = T^2 - Dy^2$ gives $D u^2 = d^2 (t^2 - 4n)$. Since $d^2$ is prime to $u^2$, $d^2 \mid D$. Write $D = d^2 e$. Then $e u^2 = t^2 - 4n$. If $d$ is odd, then $d^2 \equiv 1 \pmod 8$, so $e \equiv D \pmod 4$, and $D \equiv 0, 1 \pmod 4$. If $d$ is even, then $u$ is odd, so $u^2 \equiv 1 \pmod 4$ and $e \equiv t^2 \equiv 0, 1 \pmod 4$.

For the second claim, first let $w \in \mathbb{Q}[\omega]$ be integral with $\operatorname{im} w \in \mathbb{Z}$. Then $T(w) = 2\operatorname{re} w + b \operatorname{im} w \in \mathbb{Z}$, so $\operatorname{re} w = s/2$ with $s \in \mathbb{Z}$. If $s$ is odd, then $4N(w) = s^2 + 2bs\operatorname{im} w - 4a(\operatorname{im} w)^2 \equiv 1 + 2bs \operatorname{im} w \pmod 4$, which is $1$ or $3$ modulo $4$, and this contradicts $N(w) \in \mathbb{Z}$. So $\operatorname{re} w \in \mathbb{Z}$ and $w \in \mathbb{Z}[\omega]$. Now apply this to $w = dz$, which is integral with $\operatorname{im} w = u$. Finally $z \in \mathbb{Z}[\omega]$ forces $\operatorname{im} z \in \mathbb{Z}$, that is $d = 1$, and $d = 1$ gives $z = dz \in \mathbb{Z}[\omega]$. $\square$

::: mathlib
`QuadraticAlgebra.Int.exists_im_den_sq_mul` · `Mathlib.Algebra.QuadraticAlgebra.Int`

The first claim, with `z.im.den` as $d$ and the condition `e % 4 = 0 ∨ e % 4 = 1`. The second claim is `QuadraticAlgebra.Int.im_den_smul_mem`, with `QuadraticAlgebra.Int.mem_range_iff_im_mem_range` for the step on the real part.

<?decl QuadraticAlgebra.Int.exists_im_den_sq_mul?>
:::

**Lemma (Integral elements outside the order).** Assume that $D = d^2 e$ with $|d| > 1$ and $e \equiv 0$ or $1 \pmod 4$. Then there is $z \in \mathbb{Q}[\omega]$, integral over $\mathbb{Z}$, with $d z \in \mathbb{Z}[\omega]$ and $z \notin \mathbb{Z}[\omega]$.

*Proof.* First, $de - b$ is even: $de \equiv d^2 e = D \pmod 2$ and $D = b^2 + 4a \equiv b \pmod 2$. So there is $t \in \mathbb{Z}$ with $2t + b = de$. Put $w = t + \omega \in \mathbb{Z}[\omega]$ and $z = w/d$. Then $T(w) = 2t + b = de$, and
$$4N(w) = T(w)^2 - D = d^2 e^2 - d^2 e = d^2 (e^2 - e).$$
So $T(z) = e$ and $N(z) = (e^2 - e)/4$. Both are integers, since $e \equiv 0, 1 \pmod 4$ gives $4 \mid e(e - 1)$. By the criterion, $z$ is integral. By construction $dz = w \in \mathbb{Z}[\omega]$. But $\operatorname{im} z = 1/d$ is not an integer, so $z \notin \mathbb{Z}[\omega]$. $\square$

::: mathlib
`QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul` · `Mathlib.Algebra.QuadraticAlgebra.Int`

The hypotheses are `1 < d.natAbs`, `discr a b = d ^ 2 * e` and the condition on `e % 4`. The integrality of $(t + \omega)/d$ is the separate lemma `QuadraticAlgebra.Int.isIntegral_inv_smul_of_dvd`.

<?decl QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul?>
:::

**Theorem (Maximal quadratic orders).** Let $a, b \in \mathbb{Z}$ and $D = b^2 + 4a$. The ring $\mathbb{Z}[\omega]$ is the integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$ if and only if $D$ is a fundamental discriminant.

::: mathlib
`QuadraticAlgebra.Int.isIntegralClosure_iff` · `Mathlib.Algebra.QuadraticAlgebra.Int`

The statement is `IsIntegralClosure (QuadraticAlgebra ℤ a b) ℤ (QuadraticAlgebra ℚ a b) ↔ (discr a b).IsFundamentalDiscr`. The class `IsIntegralClosure A R B` says that the map $A \to B$ is injective and that its image is the set of elements of $B$ integral over $R$.

<?decl QuadraticAlgebra.Int.isIntegralClosure_iff?>
:::

*Proof.* The ring $\mathbb{Z}[\omega]$ is integral over $\mathbb{Z}$, and its map to $\mathbb{Q}[\omega]$ is injective. So the claim is: each integral $z \in \mathbb{Q}[\omega]$ lies in $\mathbb{Z}[\omega]$ if and only if $D$ is fundamental.

Assume that $D$ is fundamental, and let $z$ be integral. Let $d$ be the denominator of $\operatorname{im} z$. By the lemma on denominators, $D = d^2 e$ with $e \equiv 0, 1 \pmod 4$. Assume that $d > 1$, and let $p$ be a prime factor of $d$. Then $D = p^2 e'$ with $e' = (d/p)^2 e$. A square is $0$ or $1$ modulo $4$, so $e' \equiv 0, 1 \pmod 4$. This contradicts the prime form of the definition. So $d = 1$, and $z \in \mathbb{Z}[\omega]$ by the same lemma.

Conversely, assume that each integral element lies in $\mathbb{Z}[\omega]$. The discriminant $D$ is $0$ or $1$ modulo $4$. If $D$ were not fundamental, the prime form would give a prime $p$ with $D = p^2 e$ and $e \equiv 0, 1 \pmod 4$. Since $p > 1$, the lemma on integral elements outside the order gives an integral $z \notin \mathbb{Z}[\omega]$, a contradiction. So $D$ is fundamental. $\square$

**Corollary.** The ring $\mathbb{Z}[\omega]$ is integrally closed if and only if $D$ is a fundamental discriminant.

*Proof.* The ring of fractions of $\mathbb{Z}[\omega]$ is $\mathbb{Q}[\omega]$. An element of $\mathbb{Q}[\omega]$ is integral over $\mathbb{Z}[\omega]$ if and only if it is integral over $\mathbb{Z}$, because $\mathbb{Z}[\omega]$ is integral over $\mathbb{Z}$ and integrality is transitive. The transitivity is a standard fact of commutative algebra, which Volume 9 proves. So the two conditions "integrally closed" and "integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$" are the same, and the theorem applies. $\square$

::: mathlib
`QuadraticAlgebra.Int.isIntegrallyClosed_iff` · `Mathlib.Algebra.QuadraticAlgebra.Int`

The statement `IsIntegrallyClosed (QuadraticAlgebra ℤ a b) ↔ (discr a b).IsFundamentalDiscr`. For a non-square $D$ this is the usual integral closure of a domain in its field of fractions.

<?decl QuadraticAlgebra.Int.isIntegrallyClosed_iff?>
:::

**Definition (The isomorphism with the ring of integers).** For a fundamental discriminant $D$, the map $\mathbb{Z}[\omega] \to \mathbb{Q}[\omega]$ is an isomorphism of $\mathbb{Z}$-algebras from $\mathbb{Z}[\omega]$ onto the integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$.

This isomorphism lets a user move a result about the subalgebra `integralClosure ℤ (QuadraticAlgebra ℚ a b)` to the concrete ring $\mathbb{Z}[\omega]$, where elements have integer coordinates.

::: mathlib
`QuadraticAlgebra.Int.algEquivIntegralClosure` · `Mathlib.Algebra.QuadraticAlgebra.Int`

A noncomputable `AlgEquiv` that takes the proof of `Int.IsFundamentalDiscr` as an argument. The lemma `QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply` says that it is the inclusion map.

<?decl QuadraticAlgebra.Int.algEquivIntegralClosure?>
:::

**Proposition (Base change).** Let $R \to S$ be a homomorphism of commutative semirings, and let $a, b \in R$ with images $a', b' \in S$. The map $s \otimes x \mapsto s \cdot x$ is an isomorphism of $S$-algebras
$$S \otimes_R R[\omega] \cong S[\omega], \qquad \omega^2 = a' + b'\omega \text{ in } S[\omega].$$

*Proof.* The algebra $R[\omega]$ is free over $R$ with basis $1, \omega$. So $S \otimes_R R[\omega]$ is free over $S$ with basis $1 \otimes 1, 1 \otimes \omega$. The map sends this basis to the basis $1, \omega$ of $S[\omega]$, so it is an isomorphism of $S$-modules. It is multiplicative, because the relation $\omega^2 = a + b\omega$ maps to the relation $\omega^2 = a' + b'\omega$. $\square$

::: mathlib
`QuadraticAlgebra.isPushout` · `Mathlib.Algebra.QuadraticAlgebra.BaseChange`

An instance of `Algebra.IsPushout R S (QuadraticAlgebra R a b) (QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b))`. The proof checks the universal property of the base change with the basis `QuadraticAlgebra.basis`.

<?decl QuadraticAlgebra.isPushout?>
:::

::: mathlib
`QuadraticAlgebra.baseChangeEquiv` · `Mathlib.Algebra.QuadraticAlgebra.BaseChange`

The isomorphism `S ⊗[R] QuadraticAlgebra R a b ≃ₐ[S] QuadraticAlgebra S _ _`, built from the pushout by `Algebra.IsPushout.equiv`. The lemma `QuadraticAlgebra.baseChangeEquiv_tmul` gives its value on $s \otimes x$.

<?decl QuadraticAlgebra.baseChangeEquiv?>
:::

For $R = \mathbb{Z}$ and $S = \mathbb{Q}$ this gives $\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{Z}[\omega] \cong \mathbb{Q}[\omega]$. So the rational algebra of this section is the base change of the integer order.

### Examples

**Example (The Gaussian integers).** Take $a = -1$ and $b = 0$, so $\omega^2 = -1$ and $\mathbb{Z}[\omega] = \mathbb{Z}[i]$. The discriminant is $D = -4$. It is $0$ modulo $4$. The only way to write $D = 4m$ is $m = -1 \equiv 3 \pmod 4$, and no odd prime square divides $4$. So $D$ is fundamental, and the theorem says that $\mathbb{Z}[i]$ is the ring of integers of $\mathbb{Q}(i)$. A direct check of one element: $z = (1 + i)/2$ has $T(z) = 1$ and $N(z) = 1/4 + 1/4 = 1/2$, which is not an integer, so $z$ is not integral.

**Example (The order $\mathbb{Z}[\sqrt 5]$ is not maximal).** Take $a = 5$ and $b = 0$. Then $D = 20 = 2^2 \cdot 5$ with $e = 5 \equiv 1 \pmod 4$, so $D$ is not fundamental. The lemma on integral elements outside the order, with $d = 2$, asks for $t$ with $2t + 0 = de = 10$, so $t = 5$. It gives $z = (5 + \sqrt 5)/2$, with $T(z) = 5$ and $N(z) = (25 - 5)/4 = 5$. So $z$ is a root of $X^2 - 5X + 5$, it is integral, and it is not in $\mathbb{Z}[\sqrt 5]$. The element $z - 2 = (1 + \sqrt 5)/2$ is the golden ratio. The order with $a = 1$ and $b = 1$ has $\omega^2 = 1 + \omega$, so $\omega$ is the golden ratio, and its discriminant $D = 1 + 4 = 5$ is fundamental. So $\mathbb{Z}[(1 + \sqrt 5)/2]$ is the ring of integers of $\mathbb{Q}(\sqrt 5)$.

**Example (A non-maximal order with negative discriminant).** Take $a = -3$ and $b = 0$, so $D = -12 = 2^2 \cdot (-3)$ with $e = -3 \equiv 1 \pmod 4$. The lemma with $d = 2$ needs $2t = -6$, so $t = -3$, and gives $z = (-3 + \sqrt{-3})/2$ with $T(z) = -3$ and $N(z) = (9 + 3)/4 = 3$. So $(1 + \sqrt{-3})/2 = z + 2$ is integral and is not in $\mathbb{Z}[\sqrt{-3}]$. It is a primitive sixth root of unity.

**Example (A ring that is not a domain).** Take $a = 1$ and $b = 0$, so $\omega^2 = 1$ and $D = 4 = 2^2$. The proof of the proposition on domains gives $(2\omega - 2)(2\omega + 2) = 0$. Indeed $(\omega - 1)(\omega + 1) = \omega^2 - 1 = 0$, and neither factor is $0$. The ring is isomorphic to $\mathbb{Z}[X]/(X^2 - 1)$.

### The library around it

The module `Mathlib.Algebra.QuadraticAlgebra.Int` puts the instance `QuadraticAlgebra.Int.instIsFractionRingIntRatCast` on the pair $\mathbb{Z}[\omega] \subseteq \mathbb{Q}[\omega]$, and then proves the results of this section in the order of the proofs above.

- `QuadraticAlgebra.Int.isDomain_iff`: the domain criterion.
- `QuadraticAlgebra.Int.mem_range_iff_im_mem_range`: an integral element lies in the order exactly when its imaginary part is an integer.
- `QuadraticAlgebra.Int.im_den_smul_mem`: the denominator of the imaginary part clears the denominators of an integral element.
- `QuadraticAlgebra.Int.exists_mul_im_sq_eq` and `QuadraticAlgebra.Int.exists_sq_mul_of_isCoprime`: the two steps of the lemma on denominators.
- `QuadraticAlgebra.Int.exists_im_den_sq_mul`: the lemma on denominators.
- `QuadraticAlgebra.Int.isIntegral_inv_smul_of_dvd`: the integrality of $(t + \omega)/d$ under two divisibility conditions.
- `QuadraticAlgebra.Int.exists_isIntegral_notMem_of_sq_mul`: the lemma on integral elements outside the order.
- `QuadraticAlgebra.Int.isIntegralClosure_iff` and `QuadraticAlgebra.Int.isIntegrallyClosed_iff`: the main theorem and its corollary.
- `QuadraticAlgebra.Int.algEquivIntegralClosure`: the isomorphism with `integralClosure`.

The module `Mathlib.Algebra.QuadraticAlgebra.BaseChange` has `QuadraticAlgebra.isPushout`, `QuadraticAlgebra.baseChangeEquiv` and `QuadraticAlgebra.baseChangeEquiv_tmul`. The class `Algebra.IsPushout` is the general form of a base change square of commutative algebras.

**Common errors of a learner.**

- Confusing $D = b^2 + 4a$ with the discriminant of the field. For $\mathbb{Z}[\sqrt 5]$ the discriminant is $20$, and the field $\mathbb{Q}(\sqrt 5)$ has the fundamental discriminant $5$.
- Using `isIntegralClosure_iff` without the namespace. Mathlib has a general theorem `isIntegralClosure_iff`, so the result of this section is `QuadraticAlgebra.Int.isIntegralClosure_iff`.
- Forgetting that the proposition on domains is about squares in $\mathbb{Z}$. The integer $8$ is not a square, so $\mathbb{Z}[\sqrt 2]$ with $D = 8$ is a domain.

### Exercises

1. (A) Use the prime form to check that $-3$, $5$, $8$ and $-7$ are fundamental discriminants and that $-16$, $20$ and $-27$ are not.
2. (A) Let $a = -1$ and $b = 0$. Compute $T$ and $N$ of $(1 + 3i)/2$ and decide whether it is integral over $\mathbb{Z}$.
3. (B) Let $a = 2$ and $b = 1$. Show that $D = 9$, find two nonzero elements of $\mathbb{Z}[\omega]$ with product $0$, and check the product with $\omega^2 = 2 + \omega$.
4. (B) Show that $\mathbb{Z}[\sqrt{-5}]$ is the ring of integers of $\mathbb{Q}(\sqrt{-5})$.
5. (B) Let $m$ be a squarefree integer with $m \neq 1$. Show that $\mathbb{Z}[\sqrt m]$ is the ring of integers of $\mathbb{Q}(\sqrt m)$ if and only if $m \equiv 2$ or $3 \pmod 4$. For $m \equiv 1 \pmod 4$, show that $(1 + \sqrt m)/2$ is integral.
6. (B) Use the base change isomorphism for $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ to show that $(\mathbb{Z}/2\mathbb{Z}) \otimes_{\mathbb{Z}} \mathbb{Z}[i]$ has a nonzero element with square $0$.
7. (C) Let $D = f^2 D_0$ with $D_0$ fundamental and $f \ge 1$. Show that the integral closure of $\mathbb{Z}$ in $\mathbb{Q}[\omega]$ contains $\mathbb{Z}[\omega]$ as a subgroup of index $f$. Hint: the lemma on denominators bounds the denominator of the imaginary part by $f$.

### Notes and history

The ring $\mathbb{Z}[\omega]$ is called a quadratic order, and the integer $f$ of Exercise 7 is its conductor. The fundamental discriminants are the discriminants of the quadratic fields, and each discriminant $D$ is uniquely $f^2 D_0$ with $D_0$ fundamental. The rings of integers of quadratic fields are the first examples of Dedekind domains in algebraic number theory. The failure of unique factorization in $\mathbb{Z}[\sqrt{-5}]$, which is a maximal order by Exercise 4, is the standard example for the theory of ideals.

### Reference

<?reference?>
