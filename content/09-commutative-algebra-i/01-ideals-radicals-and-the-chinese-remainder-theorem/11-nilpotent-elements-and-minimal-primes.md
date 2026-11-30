---
title: Nilpotent elements and minimal primes
kind: theory
modules:
  - Mathlib.RingTheory.Nilpotent.Defs
  - Mathlib.RingTheory.Nilpotent.Basic
  - Mathlib.RingTheory.Nilpotent.Exp
  - Mathlib.RingTheory.Nilpotent.GeometricallyReduced
  - Mathlib.RingTheory.Ideal.MinimalPrime.Basic
  - Mathlib.RingTheory.Ideal.MinimalPrime.Localization
explains:
  E3: []
  E2: [nilpotencyClass, IsNilpotent.exp, minimalPrimes, Commute.isNilpotent_mul_left, Commute.isNilpotent_mul_right, isNilpotent_neg_iff, Commute.isNilpotent_add, Commute.isNilpotent_sub, Algebra.isGeometricallyReduced_field_iff, Algebra.IsGeometricallyReduced.of_forall_fg, Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_comap, Ideal.exists_minimalPrimes_comap_eq, IsLocalization.minimalPrimes_comap, IsLocalization.minimalPrimes_map]
  E1: auto
lower:
  nilpotencyClass: "a numerical invariant of a nilpotent element, the least exponent in the definition of IsNilpotent"
  IsNilpotent.exp: "a finite exponential series for nilpotent elements of a Q-algebra, an auxiliary construction and not a notion of the theory of ideals"
  minimalPrimes: "the case I = 0 of Ideal.minimalPrimes, which Section 2 treats"
  Commute.isNilpotent_mul_left: "the one-line rule for a product with a nilpotent factor, a step towards the ideal property of nilradical"
  Commute.isNilpotent_mul_right: "the mirror form of Commute.isNilpotent_mul_left with the nilpotent factor on the left"
  isNilpotent_neg_iff: "a closure rule of the nilpotent elements, a step towards the ideal property of nilradical"
  Commute.isNilpotent_add: "the form for commuting elements of a noncommutative ring of the binomial step in the proof that Ideal.radical is an ideal"
  Commute.isNilpotent_sub: "the form of Commute.isNilpotent_add for a difference, from isNilpotent_neg_iff"
  Algebra.isGeometricallyReduced_field_iff: "the unfolding of the class Algebra.IsGeometricallyReduced over a field, where the only prime is 0"
  Algebra.IsGeometricallyReduced.of_forall_fg: "a reduction step to finitely generated subalgebras, from the flatness of modules over a field"
  Ideal.radical_minimalPrimes: "a direct consequence of the fact that a prime contains I exactly when it contains Ideal.radical I"
  Ideal.minimalPrimes_eq_comap: "the form for minimal primes of the correspondence between the ideals of R / I and the ideals of R over I"
  Ideal.exists_minimalPrimes_comap_eq: "a lifting step for minimal primes along a ring homomorphism, from Ideal.exists_le_prime_disjoint"
  IsLocalization.minimalPrimes_comap: "the form for minimal primes of the correspondence of primes of IsLocalization.orderIsoOfPrime"
  IsLocalization.minimalPrimes_map: "a variant of IsLocalization.minimalPrimes_comap for the extension of an ideal of R"
families: []
requires: [V06.C02, V06.C03, V04, V08.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Nilpotent elements and minimal primes

### Overview

Section 2 proved two facts about a commutative ring $R$. The nilradical is the intersection of the prime ideals, and the radical of an ideal $I$ is the intersection of the minimal primes over $I$. This section collects the supporting results around these two facts. It has three parts.

The first part treats single nilpotent elements. The proof that $\sqrt{0}$ is an ideal used three rules: a multiple of a nilpotent element is nilpotent, the negative of a nilpotent element is nilpotent, and a sum of two nilpotent elements is nilpotent. In a ring that is not commutative the third rule fails, and it holds again when the two elements commute. The part also defines the nilpotency class and the exponential of a nilpotent element.

The second part treats reduced algebras over a field $k$. An algebra $A$ can be reduced while $\bar{k} \otimes_k A$ is not reduced. The algebras that stay reduced after this base change are the geometrically reduced algebras.

The third part moves minimal primes along ring homomorphisms. A minimal prime of a quotient $R / I$ comes from a minimal prime over $I$, a minimal prime of a localization comes from a minimal prime of $R$, and a minimal prime over the contraction $f^{-1}(I)$ comes from a minimal prime over $I$. Chapter 2 uses these rules for the minimal primes of a localization, and Chapter 3 uses them for the minimal primes of a Noetherian ring.

Rings have a $1$. In the first part they need not be commutative. In the third part they are commutative.

### Definitions

**Definition (Nilpotency class).** Let $x$ be a nilpotent element of a ring $R$. The nilpotency class of $x$ is the least $n \ge 0$ with $x^n = 0$.

The class measures how far $x$ is from $0$. In a nonzero ring the class of a nilpotent element is at least $1$, and it is $1$ only for $x = 0$. For $x \ne 0$ with class $n$, the element $x^{n - 1}$ is a nonzero element with $x \cdot x^{n - 1} = 0$, so $x$ is a zero divisor.

::: mathlib
`nilpotencyClass` · `Mathlib.RingTheory.Nilpotent.Defs`

`nilpotencyClass x` is the infimum of `{n | x ^ n = 0}` in `ℕ`. It needs only `[Zero R] [Pow R ℕ]`, and its value is the junk value `0` when `x` is not nilpotent. `pow_nilpotencyClass` gives `x ^ nilpotencyClass x = 0` for a nilpotent `x`, and `nilpotencyClass_eq_succ_iff` characterizes the value `k + 1`.

<?decl nilpotencyClass?>
:::

**Definition (Exponential of a nilpotent element).** Let $A$ be a ring that is an algebra over $\mathbb{Q}$, and let $a \in A$ with $a^n = 0$. The exponential of $a$ is the finite sum
$$\exp(a) = \sum_{i = 0}^{n - 1} \frac{a^i}{i!}.$$

The sum does not depend on the choice of $n$, since the terms with $i \ge n$ are $0$. The division by $i!$ needs the $\mathbb{Q}$-algebra structure. The exponential turns a sum of commuting nilpotent elements into a product, and $\exp(a)$ is a unit with inverse $\exp(-a)$. In Lie theory it moves from a nilpotent Lie algebra of matrices to a unipotent group.

::: mathlib
`IsNilpotent.exp` · `Mathlib.RingTheory.Nilpotent.Exp`

`IsNilpotent.exp a` is defined for each `a` in a `Ring` with `[Module ℚ A]`, as the sum up to `nilpotencyClass a`. It is meaningful only for nilpotent `a`. `IsNilpotent.exp_eq_sum` gives the sum up to any `k` with `a ^ k = 0`, `IsNilpotent.exp_add_of_commute` is the rule for a sum, and `IsNilpotent.isUnit_exp` says that the value is a unit.

<?decl IsNilpotent.exp?>
:::

**Definition (Minimal primes of a ring).** A minimal prime of a commutative ring $R$ is a prime ideal of $R$ that contains no smaller prime ideal. They are the minimal primes over the ideal $0$ in the sense of Section 2.

By the theorem on minimal primes of Section 2, each prime ideal of $R$ contains a minimal prime, and the nilradical of $R$ is the intersection of the minimal primes. A domain has exactly one minimal prime, the ideal $0$.

::: mathlib
`minimalPrimes` · `Mathlib.RingTheory.Ideal.MinimalPrime.Basic`

`minimalPrimes R` is an abbreviation for `Ideal.minimalPrimes (⊥ : Ideal R)`, a `Set (Ideal R)`. So each lemma about `Ideal.minimalPrimes` applies to it.

<?decl minimalPrimes?>
:::

The second part uses one more notion. An algebra $A$ over a field $k$ is geometrically reduced if the ring $\bar{k} \otimes_k A$ is reduced, where $\bar{k}$ is an algebraic closure of $k$ (Volume 11 constructs it). Mathlib defines the class `Algebra.IsGeometricallyReduced R A` over a commutative ring $R$: for each prime $\mathfrak{p}$ of $R$, the base change of $A$ to an algebraic closure of the residue field $\kappa(\mathfrak{p})$ is reduced.

### Theorems and proofs

#### Rules for nilpotent elements

In this part $R$ is a ring with $1$ that need not be commutative. Two elements $x, y$ commute if $x y = y x$.

**Lemma.** Let $x, y \in R$ commute. If $y$ is nilpotent, then $x y$ is nilpotent. If $x$ is nilpotent, then $x y$ is nilpotent.

*Proof.* Since $x$ and $y$ commute, $(x y)^n = x^n y^n$ for each $n$, by induction on $n$. If $y^n = 0$ or $x^n = 0$, then $(x y)^n = 0$. $\square$

::: mathlib
`Commute.isNilpotent_mul_left` · `Mathlib.RingTheory.Nilpotent.Defs`

`Commute.isNilpotent_mul_left` takes `Commute x y` and `IsNilpotent y`, and `Commute.isNilpotent_mul_right` takes `Commute x y` and `IsNilpotent x`. Both give `IsNilpotent (x * y)` in a `Semiring`.

<?decl Commute.isNilpotent_mul_left?>
:::

**Lemma.** For $x \in R$, $-x$ is nilpotent if and only if $x$ is nilpotent.

*Proof.* The element $-1$ commutes with each element, so $(-x)^n = (-1)^n x^n$. Hence $(-x)^n = 0$ exactly when $x^n = 0$. $\square$

This is `isNilpotent_neg_iff`, for a `Ring`, with the one-way form `IsNilpotent.neg`.

**Proposition.** Let $x, y \in R$ commute, with $x^m = 0$ and $y^n = 0$. Then $(x + y)^{m + n - 1} = 0$. So $x + y$ and $x - y$ are nilpotent.

*Proof.* Since $x$ and $y$ commute, the binomial theorem holds: $(x + y)^k = \sum_{i + j = k} \binom{k}{i} x^i y^j$. For $k = m + n - 1$, each term has $i \ge m$ or $j \ge n$, so each term is $0$. For $x - y$, apply this to $x$ and $-y$, which commute and are nilpotent by the previous lemma. $\square$

::: mathlib
`Commute.isNilpotent_add` · `Mathlib.RingTheory.Nilpotent.Basic`

`Commute.isNilpotent_add` is the statement for a `Semiring`, and `Commute.isNilpotent_sub` the statement for a `Ring`. The bound on the exponent is `Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero`. In a commutative ring the hypothesis `Commute x y` holds always, and the proposition gives the ideal property of `nilradical`.

<?decl Commute.isNilpotent_add?>
:::

The proposition is the reason for the hypothesis "commute". The counterexample in the Examples shows two nilpotent $2 \times 2$ matrices whose sum is a unit.

#### Geometrically reduced algebras

**Proposition.** Let $k$ be a field and $A$ a $k$-algebra. Then $A$ is geometrically reduced in the sense of Mathlib if and only if $\bar{k} \otimes_k A$ is reduced.

*Proof.* The only prime ideal of $k$ is $0$, and its residue field $\kappa(0)$ is $k$ itself. An algebraic closure of $\kappa(0)$ is an algebraic closure of $k$, and two algebraic closures of $k$ are isomorphic over $k$ (Volume 11). An isomorphism $\bar{k} \cong \bar{k}'$ over $k$ gives an isomorphism of rings $\bar{k} \otimes_k A \cong \bar{k}' \otimes_k A$. So one ring is reduced exactly when the other is. $\square$

::: mathlib
`Algebra.isGeometricallyReduced_field_iff` · `Mathlib.RingTheory.Nilpotent.GeometricallyReduced`

The statement is `Algebra.IsGeometricallyReduced k A ↔ IsReduced (TensorProduct k (AlgebraicClosure k) A)`. Here `A` is a `Ring`, not necessarily commutative. Then `Algebra.isReduced_of_isGeometricallyReduced` gives that `A` itself is reduced.

<?decl Algebra.isGeometricallyReduced_field_iff?>
:::

**Proposition.** Let $k$ be a field and $A$ a $k$-algebra. If each finitely generated subalgebra of $A$ is geometrically reduced, then $A$ is geometrically reduced.

*Proof.* Let $z \in \bar{k} \otimes_k A$ be nilpotent. It is a finite sum $z = \sum_i c_i \otimes a_i$. Let $B$ be the subalgebra generated by the $a_i$. Then $z$ is the image of $z_B = \sum_i c_i \otimes a_i \in \bar{k} \otimes_k B$. The map $\bar{k} \otimes_k B \to \bar{k} \otimes_k A$ is injective, since $\bar{k}$ is a flat $k$-module (each vector space is free). So $z_B$ is nilpotent, since $z_B^n$ maps to $z^n = 0$. As $\bar{k} \otimes_k B$ is reduced, $z_B = 0$ and $z = 0$. $\square$

::: mathlib
`Algebra.IsGeometricallyReduced.of_forall_fg` · `Mathlib.RingTheory.Nilpotent.GeometricallyReduced`

The hypothesis is `∀ B : Subalgebra k A, B.FG → Algebra.IsGeometricallyReduced k B`. The converse direction is `Algebra.IsGeometricallyReduced.of_injective`, for an injective algebra map into a geometrically reduced algebra.

<?decl Algebra.IsGeometricallyReduced.of_forall_fg?>
:::

#### Minimal primes along maps

In this part rings are commutative. The proofs use the theorem on primes that avoid a multiplicative set and the existence of minimal primes, both from Section 2.

**Lemma.** For each ideal $I$, the minimal primes over $\sqrt{I}$ are the minimal primes over $I$.

*Proof.* A prime $P$ contains $I$ if and only if it contains $\sqrt{I}$, since $P$ is radical and $I \subseteq \sqrt{I}$. So the two sets of primes are equal, and so are their minimal elements. $\square$

This is `Ideal.radical_minimalPrimes : I.radical.minimalPrimes = I.minimalPrimes`.

**Proposition.** Let $I$ be an ideal of $R$ and $\pi : R \to R / I$ the quotient map. Then the minimal primes over $I$ are the ideals $\pi^{-1}(Q)$ for the minimal primes $Q$ of $R / I$.

*Proof.* The map $Q \mapsto \pi^{-1}(Q)$ is a bijection from the ideals of $R / I$ to the ideals of $R$ that contain $I$. It keeps the order in both directions, and it sends primes to primes and back, by the correspondence theorem of Volume 6, Chapter 2. So it sends the minimal elements among the primes of $R / I$ to the minimal elements among the primes over $I$. $\square$

This is `Ideal.minimalPrimes_eq_comap`, with the image of the set `minimalPrimes (R ⧸ I)` under `Ideal.comap (Ideal.Quotient.mk I)`. For any surjective $f$ the same proof gives `Ideal.comap_minimalPrimes_eq_of_surjective`.

**Proposition.** Let $f : R \to S$ be a ring homomorphism, $I$ an ideal of $S$, and $\mathfrak{p}$ a minimal prime over $f^{-1}(I)$. Then $\mathfrak{p} = f^{-1}(\mathfrak{q})$ for a minimal prime $\mathfrak{q}$ over $I$.

*Proof.* The set $T = f(R \setminus \mathfrak{p})$ is multiplicative. It misses $I$: if $f(s) \in I$, then $s \in f^{-1}(I) \subseteq \mathfrak{p}$. By the theorem on multiplicative sets, there is a prime $\mathfrak{q}' \supseteq I$ that misses $T$, so $f^{-1}(\mathfrak{q}') \subseteq \mathfrak{p}$. Take a minimal prime $\mathfrak{q} \subseteq \mathfrak{q}'$ over $I$. Then $f^{-1}(\mathfrak{q})$ is a prime that contains $f^{-1}(I)$ and lies in $\mathfrak{p}$. By the minimality of $\mathfrak{p}$, $f^{-1}(\mathfrak{q}) = \mathfrak{p}$. $\square$

::: mathlib
`Ideal.exists_minimalPrimes_comap_eq` · `Mathlib.RingTheory.Ideal.MinimalPrime.Localization`

The statement is `∀ p ∈ (Ideal.comap f I).minimalPrimes, ∃ p' ∈ I.minimalPrimes, Ideal.comap f p' = p`. The same fact as an inclusion of sets is `Ideal.minimalPrimes_comap_subset`.

<?decl Ideal.exists_minimalPrimes_comap_eq?>
:::

For a localization $A = S^{-1} R$ with the map $f : R \to A$, Chapter 2, Section 2 proves that $\mathfrak{P} \mapsto f^{-1}(\mathfrak{P})$ is an order isomorphism from the primes of $A$ to the primes of $R$ that miss $S$. Each ideal $J$ of $A$ is the extension of $f^{-1}(J)$. The next proposition is the form of this correspondence for minimal primes.

**Proposition.** Let $A$ be a localization of $R$ at a multiplicative set $S$, with the map $f : R \to A$.

1. For an ideal $J$ of $A$, the minimal primes over $f^{-1}(J)$ are the ideals $f^{-1}(\mathfrak{Q})$ for the minimal primes $\mathfrak{Q}$ over $J$.
2. For an ideal $I$ of $R$, a prime $\mathfrak{Q}$ of $A$ is minimal over the extension $I A$ if and only if $f^{-1}(\mathfrak{Q})$ is minimal over $I$.

*Proof idea.* For (1), a minimal prime over $f^{-1}(J)$ is a contraction $f^{-1}(\mathfrak{Q})$ by the previous proposition, so it misses $S$. A prime $\mathfrak{P}$ of $A$ contains $J$ if and only if $f^{-1}(\mathfrak{P})$ contains $f^{-1}(J)$, since $J$ is the extension of $f^{-1}(J)$. So the order isomorphism of Chapter 2 matches the primes over $J$ with the primes over $f^{-1}(J)$ that miss $S$, and it matches their minimal elements. For (2), a prime $\mathfrak{P}$ of $A$ contains $I A$ if and only if $f^{-1}(\mathfrak{P})$ contains $I$. A prime of $R$ that lies in a prime that misses $S$ also misses $S$. So a prime that misses $S$ is minimal over $I$ among all primes exactly when it is minimal among the primes that miss $S$, and the isomorphism gives the claim. $\square$

::: mathlib
`IsLocalization.minimalPrimes_comap` · `Mathlib.RingTheory.Ideal.MinimalPrime.Localization`

Part (1) is `IsLocalization.minimalPrimes_comap`, for `[IsLocalization S A]` and `J : Ideal A`. Part (2) is `IsLocalization.minimalPrimes_map : (Ideal.map (algebraMap R A) J).minimalPrimes = Ideal.under R ⁻¹' J.minimalPrimes`, where `Ideal.under R` is the contraction to `R`.

<?decl IsLocalization.minimalPrimes_comap?>
:::

### Examples

**Counterexample (Nilpotent matrices that do not commute).** Let $k$ be a field and let $E_{12}, E_{21} \in M_2(k)$ be the matrix units, with a $1$ in the place $(1, 2)$ or $(2, 1)$ and $0$ elsewhere. Then $E_{12}^2 = 0$ and $E_{21}^2 = 0$. The sum is
$$E_{12} + E_{21} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \qquad (E_{12} + E_{21})^2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}.$$
So the sum is a unit and not nilpotent. The product $E_{12} E_{21} = E_{11}$ is a nonzero idempotent, so it is not nilpotent either. The two matrices do not commute, since $E_{21} E_{12} = E_{22} \ne E_{11}$. So the rules of the first part need the hypothesis "commute", and the nilpotent elements of $M_2(k)$ do not form an ideal.

**Example (Nilpotency classes in $\mathbb{Z}/72$).** In $\mathbb{Z}/72$, with $72 = 2^3 \cdot 3^2$, the class $[6]$ satisfies $6^2 = 36 \not\equiv 0$ and $6^3 = 216 = 3 \cdot 72 \equiv 0$. So its nilpotency class is $3$. The class $[12]$ satisfies $12^2 = 144 = 2 \cdot 72 \equiv 0$, so its nilpotency class is $2$. The sum $[6] + [12] = [18]$ is nilpotent, as the proposition predicts: $18^2 = 324 = 4 \cdot 72 + 36 \not\equiv 0$ and $18^3 = 5832 = 81 \cdot 72 \equiv 0$. The bound $m + n - 1 = 4$ of the proposition is not sharp here.

**Example (An exponential).** Let $A = \mathbb{Q}[x]/(x^3)$ and $a$ the class of $x$. Then $a^3 = 0$, and
$$\exp(a) = 1 + a + \tfrac{1}{2} a^2, \qquad \exp(-a) = 1 - a + \tfrac{1}{2} a^2.$$
Multiply and drop the terms with $a^3$ and $a^4$: $\exp(a) \exp(-a) = 1 + (a - a) + (\tfrac{1}{2} - 1 + \tfrac{1}{2}) a^2 = 1$. So $\exp(a)$ is a unit with inverse $\exp(-a)$, as `IsNilpotent.isUnit_exp` says.

**Counterexample (A reduced algebra that is not geometrically reduced).** Let $p$ be a prime, $k = \mathbb{F}_p(t)$ and $A = k[x]/(x^p - t)$. The polynomial $x^p - t$ is irreducible over $k$ by the criterion of Eisenstein for the prime $t$ of $\mathbb{F}_p[t]$ and the lemma of Gauss (Chapter 5). So $A$ is a field, and it is reduced. In $\bar{k}$ there is an $s$ with $s^p = t$. In characteristic $p$, $x^p - t = (x - s)^p$. So $\bar{k} \otimes_k A \cong \bar{k}[x]/((x - s)^p)$, and the class of $x - s$ is a nonzero nilpotent element. So $A$ is reduced but not geometrically reduced.

**Example (Minimal primes of a quotient).** Let $k$ be a field and $R = k[x, y]/(x y)$. A prime of $k[x, y]$ over $(x y)$ contains $x$ or $y$, so it contains $(x)$ or $(y)$. Both are prime, since the quotients $k[y]$ and $k[x]$ are domains, and neither contains the other. So the minimal primes over $(x y)$ are $(x)$ and $(y)$, and by the proposition on quotients the minimal primes of $R$ are their images. Now localize $R$ at the powers of $x$. In $A = R[x^{-1}]$ the relation $x y = 0$ gives $y = 0$, so $A \cong k[x, x^{-1}]$, a domain with the one minimal prime $0$. Its contraction to $R$ is the image of $(y)$, the one minimal prime of $R$ that misses the powers of $x$. This agrees with the proposition on localizations.

### The library around it

The lines below list the statements of this section that have no box of their own.

- `Commute.isNilpotent_mul_right`: for commuting `x` and `y` with `IsNilpotent x`, the product `x * y` is nilpotent.
- `isNilpotent_neg_iff`: in a `Ring`, `IsNilpotent (-x) ↔ IsNilpotent x`.
- `Commute.isNilpotent_sub`: for commuting nilpotent `x` and `y` in a `Ring`, `x - y` is nilpotent.
- `Ideal.radical_minimalPrimes`: the minimal primes over `I.radical` are the minimal primes over `I`.
- `Ideal.minimalPrimes_eq_comap`: `I.minimalPrimes` is the image of `minimalPrimes (R ⧸ I)` under the contraction along `Ideal.Quotient.mk I`.
- `IsLocalization.minimalPrimes_map`: the minimal primes over the extension of `J` to a localization are the primes whose contraction is a minimal prime over `J`.

In a commutative ring the finite form of the rule for sums is `isNilpotent_sum`, and `IsNilpotent.isUnit_one_add` says that $1 + r$ is a unit for a nilpotent $r$. For a surjective homomorphism the rule for quotients is `Ideal.comap_minimalPrimes_eq_of_surjective`, and for any homomorphism the inclusion form of the lifting step is `Ideal.minimalPrimes_comap_subset`. The module of localizations also proves that a minimal prime consists of zero divisors, `Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes`. A Noetherian ring has finitely many minimal primes over each ideal, `Ideal.finite_minimalPrimes_of_isNoetherianRing`.

### Exercises

1. (A) Compute the nilpotency classes of the classes of $2$, $4$ and $6$ in $\mathbb{Z}/16$.
2. (A) Let $a$ be an element of a $\mathbb{Q}$-algebra with $a^2 = 0$. Show $\exp(a) = 1 + a$ and $\exp(a) \exp(-a) = 1$.
3. (A) Find the minimal primes of $\mathbb{Z}/n$ for $n \ge 2$.
4. (B) In $R = \mathbb{Q}[x, y]/(x^m, y^n)$, show that $(x + y)^{m + n - 2} \ne 0$. So the bound of the proposition on sums is sharp.
5. (B) Let $k$ be a field and $R = k[x, y]/(x^2, x y)$. Show that $R$ has exactly one minimal prime, but $R$ is not a domain.
6. (B) Let $R$ be a reduced ring with finitely many minimal primes $P_1, \dots, P_n$. Show that the map $R \to R/P_1 \times \cdots \times R/P_n$ is injective.
7. (B) Let $f : R \to S$ be an injective ring homomorphism. Use the proposition on contractions with $I = 0$ to show that each minimal prime of $R$ is the contraction of a minimal prime of $S$.
8. (C) Let $k = \mathbb{F}_2(t)$. Show that $A = k[x]/(x^2 - t)$ is a field, and find a nonzero nilpotent element of $\bar{k} \otimes_k A$.

### Notes and history

The rules for nilpotent elements appear in each first course in ring theory, and Atiyah and Macdonald give the commutative case in Chapter 1. The notion of a geometrically reduced algebra comes from algebraic geometry: a variety over $k$ can be reduced while its base change to $\bar{k}$ is not reduced. The Stacks project treats these algebras in its chapter on varieties. The behaviour of minimal primes under localization is in Chapter 3 of Atiyah and Macdonald.

### Reference

<?reference?>
