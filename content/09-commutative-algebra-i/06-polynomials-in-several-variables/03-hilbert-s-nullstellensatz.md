---
title: Hilbert's Nullstellensatz
kind: theory
modules:
  - Mathlib.RingTheory.Jacobson.Ring
  - Mathlib.RingTheory.Jacobson.Polynomial
  - Mathlib.RingTheory.Nullstellensatz
  - Mathlib.RingTheory.Adjoin.Tower
explains:
  E3: [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus, finite_of_finite_type_of_isJacobsonRing, fg_of_fg_of_fg]
  E2: [MvPolynomial.radical_le_vanishingIdeal_zeroLocus, MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.pointToPoint, MvPolynomial.vanishingIdeal_pointToPoint, MvPolynomial.pointToPoint_zeroLocus_le, IsJacobsonRing, isJacobsonRing_iff, MvPolynomial.isJacobsonRing, Ideal.radical_eq_jacobson, isJacobsonRing_iff_prime_eq, isJacobsonRing_iff_sInf_maximal, isJacobsonRing_of_surjective]
  E1: [MvPolynomial.zeroLocus, MvPolynomial.vanishingIdeal, MvPolynomial.zeroLocus_bot, MvPolynomial.zeroLocus_top, MvPolynomial.vanishingIdeal_empty, MvPolynomial.aeval, MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing, Ideal.radical, Ideal.jacobson, Ideal.IsMaximal, Ideal.exists_le_maximal, Ideal.IsPrime.radical, Ideal.Quotient.field, RingHom.ker_isMaximal_of_surjective, IsAlgClosed, Algebra.FiniteType, Module.Finite]
lower:
  isJacobsonRing_iff_prime_eq: "a criterion that reduces the definition IsJacobsonRing to prime ideals, a technical step for the stability results"
  isJacobsonRing_iff_sInf_maximal: "a variant of isJacobsonRing_iff_prime_eq that writes each prime ideal as an infimum of maximal ideals"
  isJacobsonRing_of_surjective: "a stability result of IsJacobsonRing under quotients, the form of isJacobsonRing_quotient for a surjective homomorphism"
  MvPolynomial.isJacobsonRing: "the general form of the Nullstellensatz for Jacobson rings; this section proves the case of a field in full through finite_of_finite_type_of_isJacobsonRing, and the general case rests on Polynomial.isJacobsonRing_polynomial_iff_isJacobsonRing"
families: []
requires: [V06.C05, V09.C01, V09.C03, V09.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Hilbert's Nullstellensatz

### Overview

Let $k$ be a field and $A = k[x_1, \dots, x_n]$, with the maps $V$ and $I$ of Section 2. The inclusion $\sqrt{J} \subseteq I(V(J))$ holds over every field. Over $\mathbb{R}$ it is strict: the ideal $(x^2 + 1)$ is proper, but $V(x^2 + 1)$ is empty. Hilbert's Nullstellensatz (theorem of zeros) says that over an algebraically closed field this is the only loss. A proper ideal has a common zero, the maximal ideals are the ideals of points, and $I(V(J)) = \sqrt{J}$.

The section proves the key algebraic step for uncountable fields such as $\mathbb{C}$, states it for all fields, and derives the three forms.

### Definitions

**Definition (Ideal of a point).** For $a = (a_1, \dots, a_n) \in k^n$ put $\mathfrak{m}_a = I(\{a\}) = \{ f \in A : f(a) = 0 \}$.

**Definition (Jacobson ring).** A commutative ring $R$ is a Jacobson ring if every radical ideal of $R$ is the intersection of the maximal ideals that contain it.

The Jacobson radical $\operatorname{Jac}(J)$ of Chapter 1, Section 2, is the intersection of the maximal ideals that contain $J$. So $R$ is a Jacobson ring exactly when $\operatorname{Jac}(J) = J$ for every radical ideal $J$. Fields and $\mathbb{Z}$ are Jacobson rings. A local domain that is not a field is not one, since $0$ is radical but is not the maximal ideal.

::: mathlib
`IsJacobsonRing` · `Mathlib.RingTheory.Jacobson.Ring`

The class `IsJacobsonRing R` has the field `I.IsRadical → I.jacobson = I`, and `isJacobsonRing_iff` states it as an equivalence. In a Jacobson ring, `Ideal.radical_eq_jacobson` gives `I.radical = I.jacobson` for every ideal. The instance `MvPolynomial.isJacobsonRing` says that `MvPolynomial σ R` is a Jacobson ring when `R` is one and `σ` is finite.

<?decl IsJacobsonRing?>
:::

### Theorems and proofs

**Lemma (Points give maximal ideals).** For $a \in k^n$, $\mathfrak{m}_a = (x_1 - a_1, \dots, x_n - a_n)$, and $\mathfrak{m}_a$ is a maximal ideal with $A/\mathfrak{m}_a \cong k$. For an ideal $J$, $a \in V(J)$ if and only if $J \subseteq \mathfrak{m}_a$.

*Proof.* The evaluation $\operatorname{ev}_a : A \to k$, $f \mapsto f(a)$, is a surjective ring map, since it sends the constant $c$ to $c$. Its kernel is $\mathfrak{m}_a$, so $A/\mathfrak{m}_a \cong k$ is a field and $\mathfrak{m}_a$ is maximal. Put $\mathfrak{n} = (x_1 - a_1, \dots, x_n - a_n)$. Then $\mathfrak{n} \subseteq \mathfrak{m}_a$. Modulo $\mathfrak{n}$ each $x_i$ is congruent to $a_i$, so each $f$ is congruent to $f(a)$. If $f(a) = 0$, then $f \in \mathfrak{n}$. The last claim is the definition of $V(J)$. $\square$

**Theorem (Zariski's lemma).** Let $k$ be a field and $L$ a field that is a finitely generated $k$-algebra. Then $L$ is a finite extension of $k$.

The proof in the general case uses integral extensions, the subject of Volume 10, Chapter 1. The case used below has a short proof.

**Proposition (Zariski's lemma for uncountable fields).** Let $k$ be an uncountable algebraically closed field and $\mathfrak{m}$ a maximal ideal of $A$. Then the map $k \to A/\mathfrak{m}$ is an isomorphism.

*Proof.* Put $L = A/\mathfrak{m}$, a field that contains $k$. The images of the monomials span $L$ over $k$, and there are countably many monomials. Suppose that $t \in L$ is not in $k$. If $t$ were algebraic over $k$, its minimal polynomial would be irreducible over the algebraically closed field $k$, so of degree $1$, and $t \in k$. So $t$ is transcendental over $k$, and $t - a \ne 0$ in $L$ for every $a \in k$.

The elements $1/(t - a)$, $a \in k$, are linearly independent over $k$. Suppose that $\sum_{i=1}^r c_i/(t - a_i) = 0$ with distinct $a_i$ and $c_i \in k$. Multiply by $\prod_j (t - a_j)$ to get $g(t) = 0$ with $g(T) = \sum_i c_i \prod_{j \ne i}(T - a_j) \in k[T]$. As $t$ is transcendental, $g = 0$ in $k[T]$. Evaluate at $T = a_i$: $c_i \prod_{j \ne i}(a_i - a_j) = 0$, so $c_i = 0$.

In a vector space spanned by a countable set, every linearly independent set is countable: it is no larger than a basis, which can be chosen inside the spanning set. This contradicts the uncountable independent set above. So $L = k$. $\square$

**Theorem (Weak Nullstellensatz).** Let $k$ be algebraically closed.

1. Every maximal ideal of $A$ is $\mathfrak{m}_a$ for exactly one $a \in k^n$.
2. If $J$ is a proper ideal of $A$, then $V(J) \ne \emptyset$.

*Proof.* (1) Let $\mathfrak{m}$ be maximal and $L = A/\mathfrak{m}$. By Zariski's lemma $L$ is finite over $k$, so each element of $L$ is algebraic over $k$ and, as in the proof above, lies in $k$. So $k \to L$ is an isomorphism. Choose $a_i \in k$ with $a_i \equiv x_i \bmod \mathfrak{m}$. Then $x_i - a_i \in \mathfrak{m}$, so $\mathfrak{m}_a \subseteq \mathfrak{m}$ by the lemma. As $\mathfrak{m}_a$ is maximal and $\mathfrak{m} \ne A$, $\mathfrak{m} = \mathfrak{m}_a$. If $\mathfrak{m}_a = \mathfrak{m}_b$, then $x_i - b_i \in \mathfrak{m}_a$, so $a_i - b_i = 0$.

(2) A proper ideal $J$ lies in a maximal ideal (Chapter 1), which is $\mathfrak{m}_a$ by (1). Then $a \in V(J)$ by the lemma. $\square$

**Theorem (Strong Nullstellensatz).** Let $k$ be algebraically closed and $J$ an ideal of $A$. Then $I(V(J)) = \sqrt{J}$.

*Proof.* Section 2 shows that $I(V(J))$ is a radical ideal that contains $J$, so it contains $\sqrt{J}$. Conversely, let $g \in I(V(J))$ with $g \ne 0$. In $B = k[x_1, \dots, x_n, y]$ let $J'$ be the ideal generated by $J$ and $1 - yg$. If $(a, b) \in V(J')$, then $a \in V(J)$, so $g(a) = 0$ and $1 - b\,g(a) = 1 \ne 0$, a contradiction. So $V(J') = \emptyset$, and $J' = B$ by the weak form in $n + 1$ variables. Thus
$$1 = \sum_{i=1}^s h_i f_i + h_0 (1 - yg)$$
with $f_i \in J$ and $h_i \in B$. Apply the $k$-algebra map $\varphi : B \to k(x_1, \dots, x_n)$ with $x_i \mapsto x_i$ and $y \mapsto 1/g$, which exists by the universal property of Section 1. It sends $1 - yg$ to $0$, so $1 = \sum_i h_i(x, 1/g) f_i$. Let $N$ be at least the degree in $y$ of every $h_i$. Then $g^N h_i(x, 1/g)$ lies in $A$, and $g^N = \sum_i g^N h_i(x, 1/g) f_i \in J$. So $g \in \sqrt{J}$. $\square$

**Corollary (Dictionary).** Let $k$ be algebraically closed.

1. $V$ and $I$ are inverse bijections between the radical ideals of $A$ and the algebraic sets in $k^n$, and both reverse inclusion.
2. For a prime ideal $P$, $I(V(P)) = P$.
3. $V(J) = \emptyset$ if and only if $1 \in J$.

*Proof.* (1) For a radical ideal $J$, $I(V(J)) = \sqrt{J} = J$. For an algebraic set $X = V(J)$, $V(I(X)) = X$ by rule 3 of Section 2. (2) A prime ideal is radical. (3) If $V(J) = \emptyset$, then $1 \in I(\emptyset) = \sqrt{J}$, so $1 \in J$. $\square$

::: mathlib
`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` · `Mathlib.RingTheory.Nullstellensatz`

For a field `k`, an algebraically closed extension `K` (`[IsAlgClosed K]`) and finite `σ`, `vanishingIdeal k (zeroLocus K I) = I.radical`. The points lie in `K^σ`, so the statement holds over $\mathbb{R}$ with complex points. The inclusion `radical_le_vanishingIdeal_zeroLocus` needs no hypothesis. `IsPrime.vanishingIdeal_zeroLocus` is part 2 of the corollary.

<?decl MvPolynomial.vanishingIdeal_zeroLocus_eq_radical?>
:::

::: mathlib
`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton` · `Mathlib.RingTheory.Nullstellensatz`

For `I : Ideal (MvPolynomial σ K)` with `K` algebraically closed and `σ` finite, `I.IsMaximal ↔ ∃ x, I = vanishingIdeal K {x}`. This is part 1 of the weak form. The lemma `mem_vanishingIdeal_singleton_iff` says `p ∈ vanishingIdeal k {x} ↔ aeval x p = 0`.

<?decl MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton?>
:::

::: mathlib
`finite_of_finite_type_of_isJacobsonRing` · `Mathlib.RingTheory.Jacobson.Ring`

Zariski's lemma in a general form: for a Jacobson ring `R` and a field `S` that is a finitely generated `R`-algebra (`Algebra.FiniteType R S`), `S` is a finite `R`-module (`Module.Finite R S`). For `R = k` a field this is the theorem above.

<?decl finite_of_finite_type_of_isJacobsonRing?>
:::

The next theorem gives a classical route to Zariski's lemma (Exercise 8).

**Theorem (The lemma of Artin and Tate).** Let $A \subseteq B \subseteq C$ be commutative rings. Assume that $A$ is Noetherian, that $C$ is a finitely generated $A$-algebra, and that $C$ is a finite $B$-module. Then $B$ is a finitely generated $A$-algebra.

::: mathlib
`fg_of_fg_of_fg` · `Mathlib.RingTheory.Adjoin.Tower`

Mathlib states the lemma for a tower `A → B → C` with `IsScalarTower A B C`. The hypotheses are that `⊤` is finitely generated as a subalgebra over `A` and as a submodule over `B`, and that `algebraMap B C` is injective, in place of $B \subseteq C$.

<?decl fg_of_fg_of_fg?>
:::

The idea: a finitely generated part $B_0$ of $B$ carries the structure constants of $C$, and over the Noetherian ring $B_0$ the submodule $B$ of the finite module $C$ is finite.

*Proof.* Let $x_1, \ldots, x_m$ generate $C$ as an $A$-algebra, and let $y_1, \ldots, y_n$ generate $C$ as a $B$-module, with $y_1 = 1$. Write each generator and each product of two module generators in terms of the module generators:
$$x_i = \sum_{j} b_{ij} y_j, \qquad y_i y_j = \sum_{k} b_{ijk} y_k, \qquad b_{ij}, b_{ijk} \in B.$$
Let $B_0 = A[b_{ij}, b_{ijk}] \subseteq B$ be the $A$-subalgebra generated by these finitely many coefficients. Let $N = B_0 y_1 + \cdots + B_0 y_n \subseteq C$. By the second family of equations, $N$ is closed under multiplication, and $N$ contains $1 = y_1$, so $N$ is a subring of $C$. It contains $A$ and every $x_i$, by the first family of equations. So $N = C$, and $C$ is a finite $B_0$-module.

The ring $B_0$ is a quotient of a polynomial ring in finitely many variables over $A$. That polynomial ring is Noetherian by the Hilbert basis theorem (Chapter 3, Section 2), so $B_0$ is Noetherian by Chapter 3, Section 1 (this is `isNoetherianRing_of_fg`). A finite module over a Noetherian ring is a Noetherian module (Chapter 3, Section 1). So $C$ is a Noetherian $B_0$-module, and its $B_0$-submodule $B$ is finitely generated, say by $c_1, \ldots, c_r$. Then $B = B_0[c_1, \ldots, c_r]$, so $B$ is generated as an $A$-algebra by the coefficients $b_{ij}, b_{ijk}$ and the elements $c_1, \ldots, c_r$. $\square$

The finiteness of $C$ over $B$ is necessary: for $B = k[x, xy, xy^2, \ldots] \subseteq k[x, y]$ the conclusion fails (Exercise 9).

The next three results are the basic facts on Jacobson rings behind the library proof of the Nullstellensatz. The first one reduces the definition to prime ideals.

**Proposition.** For a commutative ring $R$ the following are equivalent. (1) $R$ is a Jacobson ring. (2) $\operatorname{Jac}(P) = P$ for every prime ideal $P$. (3) Every prime ideal $P$ is the intersection of a set of ideals, each of which is maximal or equal to $R$.

*Proof.* (1) implies (2), because a prime ideal is radical. (2) implies (3), because $\operatorname{Jac}(P)$ is the intersection of the maximal ideals that contain $P$. Assume (3) and let $J$ be a radical ideal. By (3), each prime $P \supseteq J$ is an intersection of maximal ideals that contain $P$, so $\operatorname{Jac}(P) \subseteq P$. A maximal ideal over $P$ is also over $J$, so $\operatorname{Jac}(J) \subseteq \operatorname{Jac}(P) \subseteq P$. By the theorem on the radical as an intersection of primes (Chapter 1, Section 2), $J = \sqrt{J}$ is the intersection of these $P$. So $\operatorname{Jac}(J) \subseteq J$, and the other inclusion always holds. $\square$

**Proposition.** Let $R$ be a Jacobson ring and $f \colon R \to S$ a surjective ring homomorphism. Then $S$ is a Jacobson ring.

*Proof.* Let $K = \ker f$, so $S \cong R / K$. The ideals of $S$ correspond to the ideals of $R$ that contain $K$, and this correspondence keeps radical ideals and maximal ideals. Let $J \subseteq S$ be radical, with preimage $J'$. Then $J'$ is radical, so $J'$ is the intersection of the maximal ideals over $J'$. Their images are the maximal ideals of $S$ over $J$, and their intersection is $J$. $\square$

**Theorem.** If $R$ is a Jacobson ring and $\sigma$ is finite, then $R[\sigma]$ is a Jacobson ring.

*Proof idea.* The main step is the case of one variable: $R[X]$ is a Jacobson ring when $R$ is one. Its proof reduces to a domain $R[X]/P$ and uses the integrality statement `MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing`; see Eisenbud, *Commutative Algebra*, Theorem 4.19. The theorem on one variable at a time (Section 1) writes $R[x_1, \dots, x_{n+1}]$ as $R[x_1, \dots, x_n][T]$, and induction on $n$ gives the claim. $\square$

### Examples

**Example (A point with a nonreduced ideal).** In $\mathbb{C}[x, y]$ let $J = (x^2, y)$. Then $V(J) = \{(0, 0)\}$ and $I(V(J)) = \mathfrak{m}_{(0,0)} = (x, y)$. So $\sqrt{J} = (x, y)$, as a direct check confirms. Here $J \ne \sqrt{J}$: put $y = 0$ in $x = x^2 p + y q$ to get $x = x^2 p(x, 0)$, which is false by degree.

**Example (Rabinowitsch's trick).** In $\mathbb{C}[x]$ take $J = (x^2)$ and $g = x$, which vanishes on $V(J) = \{0\}$. In $\mathbb{C}[x, y]$, $1 = y^2 \cdot x^2 + (1 + xy)(1 - xy)$. Put $y = 1/x$: $1 = x^{-2} \cdot x^2$. Multiply by $x^2$ to get $x^2 = 1 \cdot x^2 \in J$. 

**Counterexample (The field must be algebraically closed).** In $\mathbb{R}[x]$ the ideal $(x^2 + 1)$ is maximal, as $x^2 + 1$ is irreducible, and $V(x^2 + 1) = \emptyset$. So both parts of the weak form fail. In $\mathbb{R}[x, y]$, $V(x^2 + y^2) = \{(0, 0)\}$, so $I(V(x^2 + y^2)) = (x, y)$. But $x^2 + y^2$ is irreducible: a product of two factors of degree $1$ over $\mathbb{R}$ would vanish on a real line. So $(x^2 + y^2)$ is prime, hence radical, and differs from $(x, y)$. With complex points, as in Mathlib, $V(x^2 + y^2)$ is the lines $y = \pm i x$.

**Counterexample (The number of variables must be finite).** Let $k = \overline{\mathbb{Q}}$, which is countable, and let $B = k[t, x_a : a \in k]$. Let $J$ be the ideal generated by the elements $(t - a) x_a - 1$, $a \in k$. The $k$-algebra map $B \to k(t)$ with $t \mapsto t$ and $x_a \mapsto 1/(t - a)$ kills $J$, so $J$ is proper. A common zero would have $t = b \in k$, and then $(b - b) x_b - 1 = -1 \ne 0$. So $V(J) = \emptyset$.

**Example (A ring of invariants).** Let $C = \mathbb{Q}[x, y]$ and let $B \subseteq C$ be the subring of the polynomials $f$ with $f(-x, -y) = f(x, y)$. A polynomial is in $B$ exactly when each of its monomials $x^a y^b$ has $a + b$ even. A monomial $x^a y^b$ with $a + b$ odd is $x$ or $y$ times a monomial of $B$, so $C = B + Bx + By$ is a finite $B$-module. With $A = \mathbb{Q}$ the lemma of Artin and Tate says that $B$ is a finitely generated $\mathbb{Q}$-algebra. Indeed, each monomial $x^a y^b$ with $a + b$ even is a product of $x^2$, $xy$ and $y^2$, so $B = \mathbb{Q}[x^2, xy, y^2]$.

### The library around it

The proof of `vanishingIdeal_zeroLocus_eq_radical` avoids Rabinowitsch's trick. As `MvPolynomial σ k` is a Jacobson ring, `Ideal.radical_eq_jacobson` writes $\sqrt{J}$ as the intersection of the maximal ideals over $J$, each the ideal of a point of $V(J)$. Behind both steps is the integrality statement `MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing`.

`MvPolynomial.pointToPoint` sends a point to the prime ideal of `PrimeSpectrum (MvPolynomial σ k)` given by its vanishing ideal. With `vanishingIdeal_pointToPoint` and `pointToPoint_zeroLocus_le` it links the sets of this section to the Zariski topology of Chapter 2, Section 3.

The class `IsJacobsonRing` and its stability results are in `Mathlib.RingTheory.Jacobson.Ring`. The criterion `isJacobsonRing_iff_prime_eq` checks only prime ideals. A quotient of a Jacobson ring is Jacobson by `isJacobsonRing_quotient`, an integral extension by `isJacobsonRing_of_isIntegral`, and a localization at one element by `isJacobsonRing_localization`. The main theorem of the module is `Polynomial.isJacobsonRing_polynomial_iff_isJacobsonRing`: $R[X]$ is a Jacobson ring if and only if $R$ is one. By induction on the number of variables it gives `MvPolynomial.isJacobsonRing`, and then `isJacobsonRing_of_finiteType` for each algebra of finite type over a Jacobson ring. Fields, $\mathbb{Z}$ and Artinian rings are Jacobson rings, the last by the instance `instIsJacobsonRingOfIsArtinianRing`. The module `Mathlib.RingTheory.Jacobson.Polynomial` has the step for the radical of the polynomial ring: `Ring.jacobson_polynomial_eq_bot_of_jacobson_eq_bot` says that $J(R[X]) = 0$ when $J(R) = 0$.

- `isJacobsonRing_iff_prime_eq`: `IsJacobsonRing R` holds if and only if `P.jacobson = P` for every prime `P`.
- `isJacobsonRing_iff_sInf_maximal`: `IsJacobsonRing R` holds if and only if every prime `I` is `sInf M` for a set `M` of ideals that are maximal or `⊤`.
- `isJacobsonRing_of_surjective`: a ring that admits a surjective ring homomorphism from a Jacobson ring is a Jacobson ring.
- `MvPolynomial.isJacobsonRing`: the instance `IsJacobsonRing (MvPolynomial ι R)` for `[Finite ι]` and `[IsJacobsonRing R]`.

All the statements of this section about $V$ and $I$ are in `Mathlib.RingTheory.Nullstellensatz`. The module defines `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal`, proves that they form a Galois connection, `MvPolynomial.zeroLocus_vanishingIdeal_galoisConnection`, and that the vanishing ideal of a point is maximal, the instance `MvPolynomial.instIsMaximalVanishingIdealSingletonForallSet`. The main results need an algebraically closed field and a finite type of variables: the strong form `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, its version for primes `MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`, and the description of the maximal ideals `MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`.

The index of this edition has no declaration for the weak form as a separate statement about proper ideals. It follows from `vanishingIdeal_zeroLocus_eq_radical`, `zeroLocus_top` and `vanishingIdeal_empty`, as in part 3 of the corollary.

### Exercises

1. (A) In $\mathbb{C}[x, y]$ let $J = (x^2 y, x y^2)$. Find $V(J)$ and show that $\sqrt{J} = (xy)$. Hint: $(xy)^2 = y \cdot x^2 y$, and the union of the two axes has ideal $(xy)$.
2. (A) Show that $f_1, \dots, f_s \in \mathbb{C}[x_1, \dots, x_n]$ have no common zero if and only if $\sum_i h_i f_i = 1$ for some polynomials $h_i$.
3. (B) Let $k$ be a field that is not algebraically closed. Find a proper ideal of $k[x_1, \dots, x_n]$ with no zero in $k^n$. Hint: an irreducible polynomial in $x_1$ of degree at least $2$.
4. (B) Let $k$ be an uncountable field and $\mathfrak{m}$ a maximal ideal of $k[x_1, \dots, x_n]$. Show that every element of $A/\mathfrak{m}$ is algebraic over $k$. Hint: the independence argument of the proposition does not use that $k$ is algebraically closed.
5. (B) For ideals $J, J'$ of $\mathbb{C}[x_1, \dots, x_n]$ show that $I(V(J) \cap V(J')) = \sqrt{J + J'}$. Give an example where $J + J'$ is not radical. Hint: two curves in the plane that are tangent at a point.
6. (B) Let $X = V(J)$ in $\mathbb{C}^n$. Show that $a \mapsto \mathfrak{m}_a/J$ is a bijection from $X$ to the maximal ideals of $\mathbb{C}[x_1, \dots, x_n]/J$, and that the $\mathbb{C}$-algebra maps $\mathbb{C}[x_1, \dots, x_n]/J \to \mathbb{C}$ correspond to the points of $X$.
7. (C) Show that $\mathbb{C}[x_1, \dots, x_n]$ is a Jacobson ring, and that every prime ideal $P$ of it is the intersection of the ideals $\mathfrak{m}_a$ with $a \in V(P)$. Hint: $P = I(V(P)) = \bigcap_{a \in V(P)} \mathfrak{m}_a$.
8. (C) Prove Zariski's lemma with the lemma of Artin and Tate. Let $L = k[x_1, \ldots, x_n]$ be a field. Assume that $L$ is not algebraic over $k$, choose a maximal algebraically independent subset $x_1, \ldots, x_r$ with $r \ge 1$, and put $F = k(x_1, \ldots, x_r)$. Show that $L$ is a finite $F$-module, and conclude that $F$ is a finitely generated $k$-algebra. Then show that $F$ is not of the form $k[p_1/q_1, \ldots, p_s/q_s]$: take an irreducible polynomial that divides none of the $q_j$.
9. (B) Let $k$ be a field and $B = k[x, xy, xy^2, \ldots] \subseteq k[x, y]$. Show that $B$ is not a finitely generated $k$-algebra. Hint: in $k[f_1, \ldots, f_r]$ the part of $x$-degree $1$ of an element is a linear combination of the parts of $x$-degree $1$ of the $f_i$.

### Notes and history

Hilbert proved the Nullstellensatz in 1893, in his paper on invariant theory. Rabinowitsch published the trick with the extra variable in 1929. Zariski proved his lemma in 1947. Jacobson rings are named after Nathan Jacobson.

The lemma of Artin and Tate is Proposition 7.8 of Atiyah and Macdonald.

### Reference

<?reference?>
