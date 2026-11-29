---
title: Purely inseparable extensions
kind: theory
modules:
  - Mathlib.FieldTheory.PurelyInseparable.Basic
  - Mathlib.FieldTheory.PurelyInseparable.Exponent
  - Mathlib.FieldTheory.PurelyInseparable.Tower
explains:
  E3: [isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C, Field.lift_insepDegree_mul_lift_insepDegree_of_isAlgebraic]
  E2: [isPurelyInseparable_iff_minpoly_eq_X_sub_C_pow, isPurelyInseparable_iff_natSepDegree_eq_one, isPurelyInseparable_iff_finSepDegree_eq_one, IsPurelyInseparable.normal, IsPurelyInseparable.injective_comp_algebraMap, IsPurelyInseparable.of_injective_comp_algebraMap, IsPurelyInseparable.surjective_algebraMap_of_isSeparable, IsPurelyInseparable.bijective_algebraMap_of_isSeparable, Field.finSepDegree_eq, IsPurelyInseparable.HasExponent, IsPurelyInseparable.exponent, IsPurelyInseparable.elemExponent, IsPurelyInseparable.iterateFrobenius, IsPurelyInseparable.iterateFrobeniusₛₗ, Field.lift_sepDegree_mul_lift_sepDegree_of_isAlgebraic, Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic, IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable, IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable', minpoly.map_eq_of_isSeparable_of_isPurelyInseparable, Polynomial.Separable.map_irreducible_of_isPurelyInseparable]
  E1: auto
lower:
  isPurelyInseparable_iff_minpoly_eq_X_sub_C_pow: "part (c) of isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C, the factored form"
  isPurelyInseparable_iff_natSepDegree_eq_one: "part (d) of isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C, in terms of Polynomial.natSepDegree"
  isPurelyInseparable_iff_finSepDegree_eq_one: "the embedding form of isPurelyInseparable_iff_natSepDegree_eq_one, by the extension of embeddings"
  IsPurelyInseparable.normal: "a direct consequence of isPurelyInseparable_iff_minpoly_eq_X_sub_C_pow: the minimal polynomials split"
  IsPurelyInseparable.injective_comp_algebraMap: "the form of isPurelyInseparable_iff_finSepDegree_eq_one for homomorphisms into a reduced ring"
  IsPurelyInseparable.of_injective_comp_algebraMap: "the converse of IsPurelyInseparable.injective_comp_algebraMap, reduced to isPurelyInseparable_iff_finSepDegree_eq_one"
  IsPurelyInseparable.surjective_algebraMap_of_isSeparable: "the remark of Section 2 that a separable and purely inseparable element lies in the base"
  IsPurelyInseparable.bijective_algebraMap_of_isSeparable: "the form of IsPurelyInseparable.surjective_algebraMap_of_isSeparable with an injective structure map"
  Field.finSepDegree_eq: "the link of the two separable degrees, from Field.finSepDegree_mul_finSepDegree_of_isAlgebraic"
  IsPurelyInseparable.HasExponent: "the auxiliary class of IsPurelyInseparable.exponent"
  IsPurelyInseparable.exponent: "a numerical invariant of IsPurelyInseparable, the uniform bound of IsPurelyInseparable.elemExponent"
  IsPurelyInseparable.elemExponent: "the exponent n of one element in isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C"
  IsPurelyInseparable.iterateFrobenius: "the ring homomorphism form of IsPurelyInseparable.exponent_def"
  IsPurelyInseparable.iterateFrobeniusₛₗ: "the semilinear form of IsPurelyInseparable.iterateFrobenius over a smaller field"
  Field.lift_sepDegree_mul_lift_sepDegree_of_isAlgebraic: "the companion of Field.lift_insepDegree_mul_lift_insepDegree_of_isAlgebraic, proved in the same steps"
  Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic: "the natural number form of Field.lift_insepDegree_mul_lift_insepDegree_of_isAlgebraic"
  IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable: "a corollary of Field.lift_sepDegree_mul_lift_sepDegree_of_isAlgebraic for a purely inseparable base change"
  IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable': "the form of IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable for an intermediate field"
  minpoly.map_eq_of_isSeparable_of_isPurelyInseparable: "the case of one element of IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable"
  Polynomial.Separable.map_irreducible_of_isPurelyInseparable: "the polynomial form of minpoly.map_eq_of_isSeparable_of_isPurelyInseparable"
families: []
requires: [V11.C03, V06.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Purely inseparable extensions

### Overview

Section 2 defined a purely inseparable extension $L/K$: a power $\alpha^{p^n}$ of each element lies in $K$. It showed that each finite extension splits into a separable layer $K_s/K$ and a purely inseparable layer $L/K_s$. This section studies the purely inseparable layer by itself.

The first theorem reads the definition on minimal polynomials: each has the form $X^{q^n} - a$, with $q$ the exponential characteristic. From this form come the other characterizations, by roots, by embeddings and by homomorphisms into reduced rings.

The second theorem is the tower law for the inseparable degree, for cardinals. Its proof uses one lemma: a purely inseparable extension and a separable extension are linearly disjoint. The same lemma gives the tower law for the separable degree.

### Definitions

In this section $q$ is the exponential characteristic of $K$: $q = p$ in characteristic $p > 0$ and $q = 1$ in characteristic $0$. In characteristic $0$ a purely inseparable extension is $K$ itself. The proofs assume characteristic $p > 0$, so $q = p$, and they use the Frobenius identity $(x + y)^{q^n} = x^{q^n} + y^{q^n}$.

For any extension $L/K$ with separable closure $S$, the separable degree $[L:K]_s$ is the cardinal $[S:K]$ and the inseparable degree $[L:K]_i$ is the cardinal $[L:S]$. For a finite extension these are the numbers of Section 2.

**Definition (Bounded exponent).** A purely inseparable extension $L/K$ has bounded exponent if there is $e \ge 0$ with $a^{q^e} \in K$ for all $a \in L$.

A finite purely inseparable extension has bounded exponent: take the largest $e$ that a basis needs, since $x \mapsto x^{q^e}$ is additive and $K$-semilinear.

**Definition (Exponent).** The exponent of a purely inseparable extension $L/K$ of bounded exponent is the least $e$ with $a^{q^e} \in K$ for all $a \in L$.

**Definition (Exponent of an element).** Let $L/K$ be purely inseparable and $a \in L$. The exponent of $a$ is the least $e$ with $a^{q^e} \in K$. By the theorem below, it is the number $e$ with minimal polynomial $X^{q^e} - a^{q^e}$, so $[K(a):K] = q^e$.

The exponent of $L/K$ is the largest exponent of an element.

**Definition (Iterated Frobenius into the base).** Let $L/K$ be purely inseparable with exponent $e$, and $n \ge e$. The map $\Phi_n \colon L \to K$, $x \mapsto x^{q^n}$, is a ring homomorphism with values in $K$.

The values lie in $K$ by the definition of $e$, and $\Phi_n$ is additive by the Frobenius identity.

**Definition (Semilinear iterated Frobenius).** Let $F \subseteq K$ be a subfield. The map $\Phi_n$ satisfies $\Phi_n(c x) = c^{q^n} \Phi_n(x)$ for $c \in F$: it is semilinear over $F$ with respect to the map $c \mapsto c^{q^n}$ of $F$.

### Theorems and proofs

**Theorem (Minimal polynomials of purely inseparable elements).** Let $L/K$ be an extension. The following are equivalent.

(a) $L/K$ is purely inseparable.

(b) For each $\alpha \in L$ there are $n \ge 0$ and $a \in K$ with minimal polynomial $X^{q^n} - a$ over $K$.

(c) For each $\alpha \in L$ there is $n \ge 0$ such that the minimal polynomial of $\alpha$ over $K$ is $(X - \alpha)^{q^n}$ in $L[X]$.

(d) For each $\alpha \in L$ the minimal polynomial of $\alpha$ over $K$ has exactly one root in an algebraic closure of $L$.

*Proof.* Each of (b), (c) and (d) gives a nonzero polynomial with root $\alpha$, so each implies that $L/K$ is algebraic. Let $\alpha \in L$ be algebraic with minimal polynomial $f$. By Section 1, $f = g(X^{q^e})$ for some $e \ge 0$ and some irreducible separable $g$. The roots of $g$ in an algebraic closure $\Omega$ of $L$ are the $q^e$th powers of the roots of $f$. Conversely each root $\gamma$ of $f$ gives the root $\gamma^{q^e}$ of $g$, and the map $\gamma \mapsto \gamma^{q^e}$ is injective on $\Omega$.

(a) implies (b). Let $\alpha^{q^m} = c \in K$. Then $\alpha$ is a root of $X^{q^m} - c = (X - \alpha)^{q^m}$, and $f$ divides this polynomial. So $\alpha$ is the only root of $f$, and $\beta = \alpha^{q^e}$ is the only root of $g$. Since $g$ is separable and irreducible, $g = X - \beta$ with $\beta \in K$. So $f = X^{q^e} - \beta$.

(b) implies (c). The element $\alpha$ is a root of $X^{q^n} - a$, so $a = \alpha^{q^n}$. By the Frobenius identity in $L[X]$, $X^{q^n} - \alpha^{q^n} = (X - \alpha)^{q^n}$.

(c) implies (d). The polynomial $(X - \alpha)^{q^n}$ has the single root $\alpha$.

(d) implies (a). The roots of $g$ are the $q^e$th powers of the roots of $f$, so $g$ has exactly one root. Since $g$ is separable, it has degree $1$, so its root $\alpha^{q^e}$ lies in $K$. $\square$

So $[K(\alpha):K] = q^n$, and the degree of a finite purely inseparable extension is a power of $q$.

::: mathlib
`isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C` · `Mathlib.FieldTheory.PurelyInseparable.Basic`

The equivalence of (a) and (b), for a field `F` with `[ExpChar F q]`. Part (c) is `isPurelyInseparable_iff_minpoly_eq_X_sub_C_pow`, and part (d) is `isPurelyInseparable_iff_natSepDegree_eq_one`, where `Polynomial.natSepDegree` counts the distinct roots. Mathlib defines `IsPurelyInseparable` by integrality and the condition that separable elements lie in the base, so the class needs no characteristic.

<?decl isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C?>
:::

**Proposition.** A purely inseparable extension $L/K$ is normal.

*Proof.* By part (c), the minimal polynomial of each $\alpha \in L$ is $(X - \alpha)^{q^n}$, and it splits in $L$. $\square$

**Proposition.** Let $L/K$ be purely inseparable and $R$ a reduced commutative ring. Two ring homomorphisms $\varphi, \psi \colon L \to R$ that agree on $K$ are equal.

*Proof.* If $R = 0$ there is nothing to prove. Otherwise $\varphi$ is injective, so $R$ has characteristic $p$. Let $\alpha \in L$ with $\alpha^{q^n} \in K$. Then $(\varphi(\alpha) - \psi(\alpha))^{q^n} = \varphi(\alpha^{q^n}) - \psi(\alpha^{q^n}) = 0$. Since $R$ is reduced, $\varphi(\alpha) = \psi(\alpha)$. $\square$

**Corollary.** An extension $L/K$ is purely inseparable if and only if it has exactly one $K$-embedding into an algebraic closure $\Omega$ of $L$.

*Proof.* If $L/K$ is purely inseparable, the proposition with $R = \Omega$ applies. Conversely, assume there is exactly one embedding. A transcendental element gives infinitely many embeddings, so $L/K$ is algebraic. Let $\alpha \in L$. Each root $\beta \in \Omega$ of its minimal polynomial gives an embedding $K(\alpha) \to \Omega$ with $\alpha \mapsto \beta$, and it extends to $L$ by Chapter 3. So the minimal polynomial has exactly one root, and part (d) applies. $\square$

**Proposition.** Let $\Omega$ be an algebraically closed field, and let $L/K$ be an extension that has an embedding into $\Omega$. If two homomorphisms $L \to \Omega$ that agree on $K$ are always equal, then $L/K$ is purely inseparable.

*Proof.* Fix an embedding $L \to \Omega$, and let $\bar L$ be an algebraic closure of $L$. It extends to an embedding $j \colon \bar L \to \Omega$ by Chapter 3. Two $K$-embeddings $\sigma, \tau \colon L \to \bar L$ give $j \circ \sigma = j \circ \tau$ by the hypothesis, so $\sigma = \tau$ since $j$ is injective. The corollary applies. $\square$

**Proposition.** Let $L$ be a $K$-algebra that is both purely inseparable and separable over $K$. Then the map $K \to L$ is surjective. If also $K$ is a domain and $L$ is a nontrivial torsion free $K$-module, then the map is bijective.

*Proof.* Mathlib defines purely inseparable by the condition that each separable element lies in the image of $K$. For the injectivity, a nonzero $c \in K$ acts injectively on $L$, so $c \cdot 1 \neq 0$. $\square$

**Proposition.** Let $L/K$ be algebraic. The number of $K$-embeddings of $L$ into an algebraic closure is $[K_s:K]$, where both sides count as $0$ when they are infinite.

*Proof.* By the tower law of Section 2 in the form of Mathlib, the number for $L$ is the product of the number for $K_s/K$ and the number for $L/K_s$. The second factor is $1$ by the corollary, since $L/K_s$ is purely inseparable. For the separable extension $K_s/K$ the number is the degree $[K_s:K]$: Section 2 proves this in the finite case, and `Field.finSepDegree_eq_finrank_of_isSeparable` gives it in general, with the value $0$ on both sides for an infinite extension. $\square$

**Lemma (Powers of a separable basis).** Let $T/K$ be a finite separable extension of characteristic $p$, and $b_1, \dots, b_d$ a basis of $T$ over $K$. Then $b_1^p, \dots, b_d^p$ is also a basis.

*Proof.* Let $V$ be the $K$-span of the $b_j^p$. Each $t = \sum_j c_j b_j$ gives $t^p = \sum_j c_j^p b_j^p \in V$. A product of two $p$th powers is a $p$th power, so $V$ is the subring $K[T^p]$, a field since it has finite dimension. Each $t \in T$ has $t^p \in V$, so $T/V$ is purely inseparable. It is also separable, since $T/K$ is separable. So $T = V$ by the remark of Section 2, and the $d$ elements $b_j^p$ span the $d$-dimensional space $T$. $\square$

**Lemma (Linear disjointness).** Let $K \subseteq M$ and $K \subseteq S$ be subfields of a field $L$, with $M/K$ purely inseparable and $S/K$ separable. Then elements of $S$ that are linearly independent over $K$ stay linearly independent over $M$, and elements of $M$ that are linearly independent over $K$ stay linearly independent over $S$.

*Proof.* Let $s_1, \dots, s_r \in S$ be independent over $K$. Assume $\sum_i m_i s_i = 0$ with $m_i \in M$ not all $0$. Choose $n$ with $m_i^{q^n} \in K$ for all $i$. Then $\sum_i m_i^{q^n} s_i^{q^n} = 0$ is a nontrivial relation over $K$. Extend the $s_i$ to a basis of the finite separable extension $K(s_1, \dots, s_r)$. By the first lemma, applied $n$ times, the $s_i^{q^n}$ are independent over $K$, a contradiction.

For the second claim, let $m_1, \dots, m_r \in M$ be independent over $K$, and $\sum_i t_i m_i = 0$ with $t_i = \sum_j c_{ij} s_j$, where $c_{ij} \in K$ and the $s_j \in S$ are independent over $K$. Then $\sum_j \bigl(\sum_i c_{ij} m_i\bigr) s_j = 0$, so by the first claim all $c_{ij}$ are $0$. $\square$

**Theorem (Tower law for the inseparable degree).** Let $K \subseteq M \subseteq L$ be fields with $M/K$ algebraic. Then $[M:K]_i \, [L:M]_i = [L:K]_i$ as cardinals.

*Proof.* Let $S$ be the separable closure of $K$ in $L$. The proof has three steps.

Step 1: $M/K$ separable. Then the separable closure of $M$ in $L$ is $S$. An element of $S$ is separable over $K$, so over $M$. An element separable over $M$ is separable over $K$ by the transitivity of separability (Section 8). So $[L:K]_i = [L:S] = [L:M]_i$, and $[M:K]_i = 1$.

Step 2: $M/K$ purely inseparable. Let $M(S)$ be the field generated by $M$ and $S$. It is separable over $M$, because it is generated by separable elements (Section 2). Conversely, let $x \in L$ be separable over $M$. Then $x$ is algebraic over $K$, so by the theorem of the two layers for $K(x)/K$, some $x^{q^n}$ is separable over $K$ and lies in $S$. So $x$ is purely inseparable and separable over $M(S)$, and $x \in M(S)$. So $M(S)$ is the separable closure of $M$ in $L$, and $[L:M]_i = [L:M(S)]$. The elements of $M$ are algebraic over $S$, so $M(S)$ is spanned over $S$ by a basis of $M$ over $K$. By the lemma this basis stays independent over $S$, so $[M(S):S] = [M:K]$. The tower law for degrees gives
$$[L:K]_i = [L:S] = [L:M(S)] \, [M(S):S] = [L:M]_i \, [M:K].$$
Here $[M:K]_i = [M:K]$, since $K$ is the separable closure of $K$ in $M$.

Step 3: the general case. Let $M_s$ be the separable closure of $K$ in $M$. Then $M_s/K$ is separable and $M/M_s$ is purely inseparable (Section 2). Step 1 for $K \subseteq M_s \subseteq L$ and Step 2 for $M_s \subseteq M \subseteq L$ give
$$[L:K]_i = [L:M_s]_i = [M:M_s] \, [L:M]_i = [M:K]_i \, [L:M]_i. \quad \square$$

::: mathlib
`Field.lift_insepDegree_mul_lift_insepDegree_of_isAlgebraic` · `Mathlib.FieldTheory.PurelyInseparable.Tower`

The cardinal equality, with `Cardinal.lift` for fields in different universes. Steps 1 and 2 are `Field.insepDegree_eq_of_isSeparable` and `Field.lift_rank_mul_lift_insepDegree_of_isPurelyInseparable`, and the lemma is `LinearIndependent.map_of_isPurelyInseparable_of_isSeparable`. The top step $L/M$ need not be algebraic.

<?decl Field.lift_insepDegree_mul_lift_insepDegree_of_isAlgebraic?>
:::

**Corollary.** For $K \subseteq M \subseteq L$ with $M/K$ algebraic, $[M:K]_s \, [L:M]_s = [L:K]_s$ as cardinals.

*Proof.* Run Steps 1 to 3 again. In Step 1 the separable closure of $M$ in $L$ is $S$, so $[L:K]_s = [S:K] = [S:M] \, [M:K] = [L:M]_s \, [M:K]_s$. In Step 2, $[L:M]_s = [M(S):M]$, and the first claim of the lemma shows that a basis of $S$ over $K$ stays a basis of $M(S)$ over $M$, so $[L:M]_s = [S:K] = [L:K]_s$. $\square$

**Corollary.** For $K \subseteq M \subseteq L$ with $M/K$ algebraic, $[M:K]_i \, [L:M]_i = [L:K]_i$ as natural numbers, where an infinite inseparable degree counts as $0$.

*Proof.* Apply the map from cardinals to natural numbers that sends each infinite cardinal to $0$. It is multiplicative. $\square$

**Corollary.** Let $K \subseteq M \subseteq L$ with $M/K$ purely inseparable, and $A \subseteq L$ a subset with $K(A)/K$ algebraic. Then $[M(A):M]_s = [K(A):K]_s$. In particular this holds for an intermediate field $A$ of $L/K$ that is algebraic over $K$.

*Proof.* The field $M(A)$ is generated over $K(A)$ by $M$, whose elements have a power $x^{q^n}$ in $K$. So $M(A)/K(A)$ is purely inseparable, and the separable degrees $[M:K]_s$ and $[M(A):K(A)]_s$ are $1$. The tower law for the separable degree, applied twice, gives $[M(A):M]_s = [M:K]_s \, [M(A):M]_s = [M(A):K]_s = [K(A):K]_s \, [M(A):K(A)]_s = [K(A):K]_s$. $\square$

**Corollary.** Let $M/K$ be purely inseparable inside $L$, and $x \in L$ separable over $K$. Then $x$ has the same minimal polynomial over $M$ as over $K$. So a separable irreducible polynomial over $K$ stays irreducible over $M$.

*Proof.* Let $f$ and $g$ be the minimal polynomials of $x$ over $K$ and over $M$, so $g$ divides $f$. Both are separable, so their degrees are the separable degrees $[K(x):K]_s$ and $[M(x):M]_s$. These are equal by the previous corollary with $A = \{x\}$, so $g = f$. For a separable irreducible $f$, apply this to a root $x$ of $f$ in an extension of $M$. $\square$

### Examples

**Example (Exponent two).** Let $K = \mathbb{F}_p(t)$ and $L = K(u)$ with $u^{p^2} = t$. The polynomial $X^{p^2} - t$ is Eisenstein at $t$, so $[L:K] = p^2$. Each element of $L$ is $x = \sum_j c_j u^j$ with $c_j \in K$, and $x^{p^2} = \sum_j c_j^{p^2} t^j \in K$. So $L/K$ is purely inseparable with exponent at most $2$. The element $u$ has exponent $2$, since $[K(u^p):K] = p$ shows $u^p \notin K$. So the exponent of $L/K$ is $2$, while $u^p$ has exponent $1$. The map $\Phi_2 \colon L \to K$, $x \mapsto x^{p^2}$, sends $u$ to $t$. Since $L = \mathbb{F}_p(u)$, its image is $\mathbb{F}_p(u^{p^2}) = \mathbb{F}_p(t) = K$. So $\Phi_2$ is an isomorphism of $L$ onto $K$.

**Example (No bounded exponent).** Let $K = \mathbb{F}_p(t)$ and $K^{\mathrm{perf}}$ its perfect closure (Section 2). It is purely inseparable, and $t^{1/p^n}$ has minimal polynomial $X^{p^n} - t$, so exponent $n$. So $K^{\mathrm{perf}}/K$ has no bounded exponent.

**Counterexample (A ring that is not reduced).** Let $K = \mathbb{F}_p(t)$, $L = K(u)$ with $u^p = t$, and $R = L[Y]/(Y^p)$. Since $(u + Y)^p = u^p + Y^p = t$ in $R$, there is a $K$-homomorphism $\psi \colon L \to R$ with $\psi(u) = u + Y$. It differs from the inclusion $L \to R$, but the two agree on $K$. So the hypothesis "reduced" in the proposition on homomorphisms is needed.

**Example (The tower law).** Let $p$ be odd, $K = \mathbb{F}_p(t)$, $L = K(u)$ with $u^{2p} = t$, and $M = K(u^2)$, as in the example of Section 2. The element $u^2$ is a root of the Eisenstein polynomial $X^p - t$, so $M/K$ is purely inseparable of degree $p$, and $[M:K]_i = p$. The element $u$ is a root of $X^2 - u^2$, which is separable since $p \ne 2$, and $[L:M] = 2p/p = 2$. So $L/M$ is separable and $[L:M]_i = 1$. The theorem gives $[L:K]_i = p \cdot 1 = p$, as Section 2 found. In the proof, $S = K(u^p)$, $M(S) = L$ and $[M(S):S] = p = [M:K]$. By the last corollary, $X^2 - t$ stays irreducible over $M$.

### The library around it

- `isPurelyInseparable_iff_minpoly_eq_X_sub_C_pow`: part (c) of the theorem, the minimal polynomial is `(X - C x) ^ q ^ n` after the map to `E[X]`.
- `isPurelyInseparable_iff_natSepDegree_eq_one`: part (d), each `minpoly F x` has `Polynomial.natSepDegree` equal to `1`.
- `isPurelyInseparable_iff_finSepDegree_eq_one`: an extension is purely inseparable if and only if `Field.finSepDegree F E = 1`.
- `IsPurelyInseparable.normal`: the instance that a purely inseparable extension is `Normal`.
- `IsPurelyInseparable.injective_comp_algebraMap`: for a reduced commutative ring `L`, restriction of ring homomorphisms `E →+* L` to `F` is injective.
- `IsPurelyInseparable.of_injective_comp_algebraMap`: the converse, for an algebraically closed field `L` that receives a homomorphism from `E`.
- `IsPurelyInseparable.surjective_algebraMap_of_isSeparable`: a separable and purely inseparable algebra has a surjective structure map.
- `IsPurelyInseparable.bijective_algebraMap_of_isSeparable`: the structure map is bijective when the algebra is also nontrivial and torsion free over a domain.
- `Field.finSepDegree_eq`: for an algebraic extension, `Field.finSepDegree F E` is `Cardinal.toNat (Field.sepDegree F E)`.

The module `Mathlib.FieldTheory.PurelyInseparable.Exponent` uses `ringExpChar K` in place of $q$.

- `IsPurelyInseparable.HasExponent`: the class of the algebras with a uniform $e$; the instance `IsPurelyInseparable.hasExponent_of_finiteDimensional` covers finite extensions.
- `IsPurelyInseparable.exponent`: the least such $e$, with `IsPurelyInseparable.exponent_def` and `IsPurelyInseparable.exponent_min`.
- `IsPurelyInseparable.elemExponent`: the exponent of one element, with `IsPurelyInseparable.minpoly_eq` for its minimal polynomial and `IsPurelyInseparable.elemExponent_le_exponent`.
- `IsPurelyInseparable.iterateFrobenius`: the ring homomorphism `L →+* K` that acts as `x ↦ x ^ p ^ n`, for `exponent K L ≤ n`.
- `IsPurelyInseparable.iterateFrobeniusₛₗ`: the same map, semilinear over a subfield `F` of `K` along the map `iterateFrobenius F p n` of `F`.

- `Field.lift_sepDegree_mul_lift_sepDegree_of_isAlgebraic`: the tower law for `Field.sepDegree`, with `Cardinal.lift`.
- `Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic`: the tower law for `Field.finInsepDegree`, as natural numbers.
- `IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable`: for a set `S`, the separable degree of `adjoin E S` over `E` equals that of `adjoin F S` over `F`.
- `IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable'`: the same for an intermediate field `S`.
- `minpoly.map_eq_of_isSeparable_of_isPurelyInseparable`: a separable element has the same minimal polynomial over `E` as over `F`.
- `Polynomial.Separable.map_irreducible_of_isPurelyInseparable`: a separable irreducible polynomial stays irreducible over `E`.

### Exercises

1. (A) Let $L/K$ be purely inseparable and $M$ an intermediate field. Show that $M/K$ and $L/M$ are purely inseparable.
2. (A) Show that the only $K$-automorphism of a purely inseparable extension $L/K$ is the identity.
3. (A) Let $K = \mathbb{F}_p(t)$ and $L = K(t^{1/p^3})$. Find the exponent of $L/K$ and the exponent of the element $t^{1/p}$.
4. (B) Let $K = \mathbb{F}_p(s, t)$ and $L = K(s^{1/p}, t^{1/p})$. Show that $L/K$ has exponent $1$ and degree $p^2$. Deduce from the theorem on minimal polynomials that $L/K$ is not simple.
5. (B) Let $L/K$ be finite and purely inseparable with exponent $e$. Show that $q^e \le [L:K]$. Give an example with $q^e < [L:K]$.
6. (B) Let $p \ne 3$, $K = \mathbb{F}_p(t)$ and $L = K(v)$ with $v^{3p} = t$. Use the tower law with $M = K(v^3)$ to compute $[L:K]_i$ and $[L:K]_s$.
7. (C) Let $K$ have characteristic $p$ with $[K:K^p] = p$. Show that each finite purely inseparable extension of $K$ is simple. Hint: find the intermediate fields of $K(\beta)$ for $\beta^{p^e} \in K$.

### Notes and history

Purely inseparable extensions and the inseparable degree are standard material, for example in Lang, Algebra, Chapter V. The Stacks project states the two tower laws in Tag 09HK. The proposition with an algebraically closed field says that the epimorphisms in the category of fields are the purely inseparable extensions.

### Reference

<?reference?>
