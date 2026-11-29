---
title: Roots of unity, cyclotomic and Kummer extensions
kind: theory
modules:
  - Mathlib.RingTheory.RootsOfUnity.Basic
  - Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
  - Mathlib.RingTheory.RootsOfUnity.Minpoly
  - Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
  - Mathlib.FieldTheory.KummerPolynomial
  - Mathlib.FieldTheory.KummerExtension
  - Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
  - Mathlib.RingTheory.RootsOfUnity.Complex
  - Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
  - Mathlib.RingTheory.RootsOfUnity.Lemmas
explains:
  E3: [rootsOfUnity, IsPrimitiveRoot, IsPrimitiveRoot.autToPow, IsPrimitiveRoot.totient_le_degree_minpoly, irreducible_X_pow_sub_C_of_prime, autEquivRootsOfUnity, exists_root_adjoin_eq_top_of_isCyclic]
  E2: [rootsOfUnity.isCyclic, card_rootsOfUnity, IsPrimitiveRoot.card_rootsOfUnity, primitiveRoots, IsPrimitiveRoot.card_primitiveRoots, IsPrimitiveRoot.pow_of_coprime, IsPrimitiveRoot.isPrimitiveRoot_iff, IsPrimitiveRoot.zmodEquivZPowers, HasEnoughRootsOfUnity, isCyclic_of_isSplittingField_X_pow_sub_C, finrank_of_isSplittingField_X_pow_sub_C, isGalois_of_isSplittingField_X_pow_sub_C, irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two, autEquivZmod, isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top, isCyclic_tfae, IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime, IsPrimitiveRoot.associated_pow_sub_one_pow_of_coprime, IsPrimitiveRoot.associated_pow_add_sub_sub_one]
  E1: auto
lower:
  IsPrimitiveRoot.card_primitiveRoots: "the count of the generators in the theorem Roots of unity, for a domain with one primitive root"
  IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime: "part (a) of the lemma on cyclotomic units, a tool for the arithmetic of cyclotomic fields rather than for their Galois theory"
  IsPrimitiveRoot.associated_pow_sub_one_pow_of_coprime: "part (b) of the lemma on cyclotomic units, from IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime by symmetry and transitivity"
  IsPrimitiveRoot.associated_pow_add_sub_sub_one: "part (c) of the lemma on cyclotomic units, IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime times a power of the root, which is a unit"
  autEquivZmod: "the form of autEquivRootsOfUnity with a chosen primitive root, so that the target is ZMod n"
  isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top: "a step of isCyclic_tfae: a generator with a power in K gives a splitting field of the binomial"
  isCyclic_tfae: "the summary of the Kummer theory of this section: it collects autEquivRootsOfUnity and exists_root_adjoin_eq_top_of_isCyclic in one list of equivalent conditions"
  IsPrimitiveRoot.zmodEquivZPowers: "an explicit form of rootsOfUnity.isCyclic"
families: []
requires: [V11.C05, V11.C06, V11.C07, V06.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Roots of unity, cyclotomic and Kummer extensions

### Overview

The $n$th roots of unity in a field form a finite cyclic group. Adjoining a primitive $n$th root of unity to $K$ gives a Galois extension whose group embeds into $(\mathbb{Z}/n\mathbb{Z})^\times$, so it is abelian. Over $\mathbb{Q}$ the embedding is an isomorphism, because the cyclotomic polynomial $\Phi_n$ is irreducible. When $K$ already contains the $n$th roots of unity, the extensions $K(\sqrt[n]{a})$ are exactly the cyclic extensions of degree dividing $n$. This is Kummer theory. The two kinds of extensions are the steps of a solution by radicals (Section 2).

The section uses the theorem that a finite subgroup of the units of a domain is cyclic (Volume 6, Chapter 5), the fundamental theorem (Chapter 5), the theorem of Dedekind on the independence of characters (Chapter 5, Section 2) and finite fields (Chapter 7).

### Definitions

**Definition (Roots of unity).** Let $K$ be a field and $n \geq 1$. The group of $n$th roots of unity is $\mu_n(K) = \{\zeta \in K^\times : \zeta^n = 1\}$. An element $\zeta$ is a primitive $n$th root of unity if $\zeta^n = 1$ and $\zeta^m \neq 1$ for $0 < m < n$, that is, if $\zeta$ has order exactly $n$ in $K^\times$.

::: mathlib
`rootsOfUnity` · `Mathlib.RingTheory.RootsOfUnity.Basic`

`rootsOfUnity n M` is the subgroup of the units `Mˣ` of a commutative monoid with `m ^ n = 1`. Its elements are units, so a coercion is needed. For a domain `R`, `card_rootsOfUnity` gives at most `n` elements, and the instance `rootsOfUnity.isCyclic` says that the group is cyclic. For `n = 0`, the junk value is the trivial group.

<?decl rootsOfUnity?>
:::

::: mathlib
`IsPrimitiveRoot` · `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`

`IsPrimitiveRoot ζ k` is a structure on an element of a commutative monoid: `ζ ^ k = 1`, and `ζ ^ l = 1` implies `k ∣ l`. The finset of them in a domain is `primitiveRoots k R`. `IsPrimitiveRoot.card_rootsOfUnity` says that one primitive root makes the group of order exactly `n`, `IsPrimitiveRoot.card_primitiveRoots` counts `φ(k)` primitive roots, and `IsPrimitiveRoot.isPrimitiveRoot_iff` and `IsPrimitiveRoot.pow_of_coprime` describe them as the powers `ζ ^ i` with `i` coprime to `k`. The class `HasEnoughRootsOfUnity M n` packs the hypothesis that `M` has a primitive `n`th root of unity.

<?decl IsPrimitiveRoot?>
:::

**Definition (Cyclotomic polynomial and extension).** The $n$th cyclotomic polynomial is $\Phi_n = \prod (X - \zeta)$, the product over the primitive $n$th roots of unity $\zeta \in \mathbb{C}$. A cyclotomic extension of $K$ of level $n$ is a splitting field of $X^n - 1$ over $K$.

From $X^n - 1 = \prod_{d \mid n} \Phi_d$ and induction on $n$, the division algorithm for monic polynomials shows that $\Phi_n$ has integer coefficients. Its degree is $\varphi(n)$, the Euler function.

::: mathlib
`Polynomial.cyclotomic` · `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

`Polynomial.cyclotomic n R` is defined over each ring by mapping the integer polynomial. The product formula is `Polynomial.prod_cyclotomic_eq_X_pow_sub_one`. The class `IsCyclotomicExtension S A B` in `Mathlib.NumberTheory.Cyclotomic.Basic` says that `B` is generated over `A` by primitive `n`th roots of unity for `n ∈ S`.

<?decl Polynomial.cyclotomic?>
<?decl IsCyclotomicExtension?>
:::

### Theorems and proofs

**Theorem (Roots of unity).** Let $K$ be a field and $n \geq 1$. Then $\mu_n(K)$ is cyclic of order dividing $n$. If $\operatorname{char} K \nmid n$, then $X^n - 1$ is separable, and in a splitting field of $X^n - 1$ the group $\mu_n$ has order $n$, with $\varphi(n)$ generators, the primitive $n$th roots of unity.

*Proof.* $\mu_n(K)$ is a finite subgroup of $K^\times$, so it is cyclic (Volume 6, Chapter 5), and its generator has order dividing $n$. If $\operatorname{char} K \nmid n$, then the derivative $nX^{n-1}$ is coprime to $X^n - 1$, so $X^n - 1$ has $n$ distinct roots in a splitting field. A cyclic group of order $n$ has $\varphi(n)$ generators. $\square$

**Theorem (The Galois group of a cyclotomic extension).** Let $\zeta$ be a primitive $n$th root of unity in an extension of $K$. Then $K(\zeta)/K$ is Galois, and the map $\chi : \operatorname{Gal}(K(\zeta)/K) \to (\mathbb{Z}/n\mathbb{Z})^\times$, with $\sigma(\zeta) = \zeta^{\chi(\sigma)}$, is an injective group homomorphism. In particular $\operatorname{Gal}(K(\zeta)/K)$ is abelian and $[K(\zeta):K]$ divides $\varphi(n)$.

*Proof.* The powers $\zeta^i$, $0 \leq i < n$, are $n$ distinct roots of $X^n - 1$, so they are all its roots, it splits in $K(\zeta)$ and it is separable. So $K(\zeta)$ is the splitting field of a separable polynomial, and it is Galois (Chapter 5, Section 2). An automorphism $\sigma$ maps $\zeta$ to an element of the same order $n$, so $\sigma(\zeta) = \zeta^a$ with $a$ coprime to $n$, and $a$ is unique modulo $n$. Then $\sigma\tau(\zeta) = \sigma(\zeta^b) = \zeta^{ab}$, so $\chi$ is a homomorphism. It is injective since $\sigma$ is determined by $\sigma(\zeta)$. $\square$

::: mathlib
`IsPrimitiveRoot.autToPow` · `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`

For `hμ : IsPrimitiveRoot μ n` in a domain `S` over `R`, the monoid homomorphism `hμ.autToPow R : (S ≃ₐ[R] S) →* (ZMod n)ˣ`. It does not depend on the choice of `μ`. The isomorphism `IsPrimitiveRoot.zmodEquivZPowers` identifies the powers of `μ` with `ZMod n`. The injectivity over a cyclotomic extension, and the isomorphism `IsCyclotomicExtension.autEquivPow` over $\mathbb{Q}$, are in `Mathlib.NumberTheory.Cyclotomic.Gal`.

<?decl IsPrimitiveRoot.autToPow?>
<?decl IsCyclotomicExtension.autEquivPow?>
:::

**Theorem (Irreducibility of $\Phi_n$ over $\mathbb{Q}$).** For each $n \geq 1$, $\Phi_n$ is irreducible in $\mathbb{Q}[X]$. So $[\mathbb{Q}(\zeta_n) : \mathbb{Q}] = \varphi(n)$ and $\operatorname{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q}) \cong (\mathbb{Z}/n\mathbb{Z})^\times$.

*Proof.* Let $\zeta$ be a primitive $n$th root of unity in $\mathbb{C}$ and $f$ its minimal polynomial over $\mathbb{Q}$. Then $f$ divides $\Phi_n$, and by the lemma of Gauss $f \in \mathbb{Z}[X]$ and $\Phi_n = fg$ with $g \in \mathbb{Z}[X]$ monic. The main step: for each prime $p \nmid n$ and each root $\xi$ of $f$, $\xi^p$ is a root of $f$.

Suppose not. Then $\xi^p$ is a primitive $n$th root of unity, so a root of $g$, and $\xi$ is a root of $g(X^p)$. Since $f$ is the minimal polynomial of $\xi$, $f \mid g(X^p)$ in $\mathbb{Q}[X]$, and by Gauss in $\mathbb{Z}[X]$. Reduce modulo $p$, with bars. In $\mathbb{F}_p[X]$, $\bar g(X^p) = \bar g(X)^p$, because the Frobenius fixes the coefficients (Chapter 7). So $\bar f \mid \bar g^p$, and an irreducible factor $h$ of $\bar f$ divides $\bar g$. Then $h^2$ divides $\bar f \bar g = \bar\Phi_n$, which divides $X^n - 1$. But $X^n - 1$ is separable over $\mathbb{F}_p$ since $p \nmid n$, a contradiction.

Each primitive $n$th root of unity is $\zeta^a$ with $a$ coprime to $n$, and $a$ is a product of primes not dividing $n$. Applying the main step once for each prime factor shows that $\zeta^a$ is a root of $f$. So $f$ has all the $\varphi(n)$ roots of $\Phi_n$, and $f = \Phi_n$. The degree is $\varphi(n)$, and the injective map $\chi$ of the previous theorem is between groups of order $\varphi(n)$. $\square$

::: mathlib
`IsPrimitiveRoot.totient_le_degree_minpoly` · `Mathlib.RingTheory.RootsOfUnity.Minpoly`

For `h : IsPrimitiveRoot μ n` in a domain of characteristic zero, `n.totient ≤ (minpoly ℤ μ).natDegree`. This is the main step of the proof above, done over `ℤ`. The file `Mathlib.RingTheory.Polynomial.Cyclotomic.Roots` deduces `Polynomial.cyclotomic.irreducible_rat` and `Polynomial.cyclotomic_eq_minpoly_rat`.

<?decl IsPrimitiveRoot.totient_le_degree_minpoly?>
<?decl Polynomial.cyclotomic.irreducible_rat?>
:::

**Theorem (Irreducibility of $X^p - a$).** Let $p$ be a prime, $K$ a field and $a \in K$ not a $p$th power in $K$. Then $X^p - a$ is irreducible over $K$.

*Proof.* Let $\alpha$ be a root in a splitting field. Then $\alpha^p = a$ and $X^p - a = \prod_{i} (X - \omega_i \alpha)$ with $\omega_i^p = 1$. Suppose $X^p - a = gh$ with $g$ monic of degree $d$, $0 < d < p$. Here $a \neq 0$, since $0$ is a $p$th power. The constant term of $g$ is $c = (-1)^d \omega \alpha^d$ for a product $\omega$ of some $\omega_i$, so $c \neq 0$ and $c^p = (-1)^{dp} a^d$. Since $\gcd(d, p) = 1$, $ud + vp = 1$ for some integers $u, v$. Then $a = a^{ud} a^{vp} = ((-1)^{du} c^u a^v)^p$, and $a$ is a $p$th power in $K$, a contradiction. $\square$

::: mathlib
`irreducible_X_pow_sub_C_of_prime` · `Mathlib.FieldTheory.KummerPolynomial`

For `Nat.Prime p` and `∀ b, b ^ p ≠ a`, the statement `Irreducible (X ^ p - C a)`. For prime powers the test is `irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two`, which needs `p ≠ 2`; the example below shows why.

<?decl irreducible_X_pow_sub_C_of_prime?>
:::

**Theorem (Kummer).** Let $K$ contain a primitive $n$th root of unity $\zeta$.

1. If $X^n - a$ is irreducible over $K$ and $L = K(\alpha)$ with $\alpha^n = a$, then $L/K$ is Galois and $\sigma \mapsto \sigma(\alpha)/\alpha$ is an isomorphism $\operatorname{Gal}(L/K) \cong \mu_n(K)$. In particular $\operatorname{Gal}(L/K)$ is cyclic of order $n$.
2. Conversely, if $L/K$ is Galois with cyclic group of order $n$, then $L = K(\beta)$ for some $\beta$ with $\beta^n \in K$.

*Proof.* (1) The $n$ distinct roots $\zeta^i \alpha$ of $X^n - a$ lie in $L$, so $L/K$ is Galois of degree $n$, and $\sigma(\alpha)/\alpha \in \mu_n(K)$. Since $\tau(\alpha)/\alpha \in K$ is fixed by $\sigma$, $\sigma\tau(\alpha)/\alpha = (\tau(\alpha)/\alpha)(\sigma(\alpha)/\alpha)$, so the map is a homomorphism. It is injective, and both groups have order $n$.

(2) Let $\sigma$ generate $\operatorname{Gal}(L/K)$. For $x \in L$, form the Lagrange resolvent $b(x) = \sum_{i=0}^{n-1} \zeta^{-i} \sigma^i(x)$. By Dedekind, $1, \sigma, \dots, \sigma^{n-1}$ are linearly independent over $L$, so $\beta = b(x) \neq 0$ for some $x$. Since $\sigma(\zeta) = \zeta$, $\sigma(\beta) = \sum \zeta^{-i} \sigma^{i+1}(x) = \zeta \beta$. So $\sigma(\beta^n) = \beta^n$ and $\beta^n \in K$ by the fundamental theorem. The elements $\sigma^i(\beta) = \zeta^i \beta$ are $n$ distinct conjugates of $\beta$, so $[K(\beta):K] \geq n = [L:K]$, and $L = K(\beta)$. $\square$

::: mathlib
`autEquivRootsOfUnity` · `Mathlib.FieldTheory.KummerExtension`

For `(primitiveRoots n K).Nonempty`, `Irreducible (X ^ n - C a)` and a splitting field `L`, the isomorphism `Gal(L/K) ≃* rootsOfUnity n K`. It does not depend on a choice of the root. The related results are `isGalois_of_isSplittingField_X_pow_sub_C`, `finrank_of_isSplittingField_X_pow_sub_C` and `isCyclic_of_isSplittingField_X_pow_sub_C`.

<?decl autEquivRootsOfUnity?>
:::

::: mathlib
`exists_root_adjoin_eq_top_of_isCyclic` · `Mathlib.FieldTheory.KummerExtension`

For a finite Galois `L/K` with cyclic group and `(primitiveRoots (finrank K L) K).Nonempty`, there is `α : L` with `α ^ finrank K L ∈ range (algebraMap K L)` and `K⟮α⟯ = ⊤`. The proof uses the linear independence of characters `linearIndependent_monoidHom`.

<?decl exists_root_adjoin_eq_top_of_isCyclic?>
<?decl linearIndependent_monoidHom?>
:::

**Corollary.** In Part 1, the choice of $\zeta$ gives an isomorphism $\operatorname{Gal}(L/K) \cong \mathbb{Z}/n$, whose inverse sends $i$ to the automorphism with $\alpha \mapsto \zeta^i \alpha$.

*Proof.* The group $\mu_n(K)$ is cyclic of order $n$, generated by $\zeta$, so $\zeta^i \mapsto i \bmod n$ is an isomorphism $\mu_n(K) \to \mathbb{Z}/n$. Compose it with the isomorphism of Part 1. The automorphism that goes to $i$ satisfies $\sigma(\alpha)/\alpha = \zeta^i$. $\square$

::: mathlib
`autEquivZmod` · `Mathlib.FieldTheory.KummerExtension`

For `hζ : IsPrimitiveRoot ζ n` and the hypotheses of `autEquivRootsOfUnity`, the isomorphism `Gal(L/K) ≃* Multiplicative (ZMod n)`, with the additive group $\mathbb{Z}/n$ written multiplicatively. The formula for the inverse is `autEquivZmod_symm_apply_intCast`.

<?decl autEquivZmod?>
:::

**Lemma.** Let $L/K$ be finite of degree $n$, let $K$ contain a primitive $n$th root of unity $\zeta$, and let $\alpha \in L$ with $\alpha^n = a \in K$ and $K(\alpha) = L$. Then $X^n - a$ is irreducible over $K$, and $L$ is a splitting field of it.

*Proof.* The minimal polynomial of $\alpha$ divides $X^n - a$ and has degree $[K(\alpha) : K] = n$, so it is $X^n - a$, which is then irreducible. If $n = 1$, the rest is clear. Otherwise $L \neq K$, so $\alpha \neq 0$, and the $n$ distinct elements $\zeta^i \alpha$ of $L$ are roots of $X^n - a$. So the polynomial splits in $L$, and its roots generate $L$, since $\alpha$ is one of them. $\square$

::: mathlib
`isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top` · `Mathlib.FieldTheory.KummerExtension`

From `α ^ finrank K L = algebraMap K L a` and `K⟮α⟯ = ⊤`, under `(primitiveRoots (finrank K L) K).Nonempty`, the statement `IsSplittingField K L (X ^ finrank K L - C a)`. The irreducibility is `irreducible_X_pow_sub_C_of_root_adjoin_eq_top`.

<?decl isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top?>
:::

**Corollary (Cyclic extensions).** Let $L/K$ be finite of degree $n$, and let $K$ contain a primitive $n$th root of unity. These are equivalent: (i) $L/K$ is Galois with a cyclic group; (ii) $L$ is a splitting field over $K$ of an irreducible polynomial $X^n - a$; (iii) $L = K(\alpha)$ for some $\alpha \in L$ with $\alpha^n \in K$.

*Proof.* Part 2 of the theorem of Kummer gives (i) $\Rightarrow$ (iii), and the lemma gives (iii) $\Rightarrow$ (ii). For (ii) $\Rightarrow$ (i), let $\alpha \in L$ be a root of $X^n - a$. The other roots are the $\zeta^i \alpha$, so $L = K(\alpha)$, and Part 1 applies. $\square$

::: mathlib
`isCyclic_tfae` · `Mathlib.FieldTheory.KummerExtension`

The statement `List.TFAE [...]` of the three conditions, under `[FiniteDimensional K L]` and `(primitiveRoots (finrank K L) K).Nonempty`, with $n$ = `finrank K L`. The proof combines `exists_root_adjoin_eq_top_of_isCyclic`, the lemma and `isCyclic_of_isSplittingField_X_pow_sub_C`.

<?decl isCyclic_tfae?>
:::

The last lemma of this part concerns the arithmetic of $\mathbb{Z}[\zeta]$, not the Galois group. Two elements $a, b$ of a domain are associated if $a = ub$ for a unit $u$.

**Lemma (Cyclotomic units).** Let $A$ be a domain, $n \geq 1$, and $\zeta \in A$ a primitive $n$th root of unity. Let $i, j \geq 1$ be prime to $n$.

(a) The elements $\zeta^j - 1$ and $\zeta - 1$ are associated.

(b) The elements $\zeta^j - 1$ and $\zeta^i - 1$ are associated.

(c) If $n \geq 2$, then $\zeta^{m+j} - \zeta^m$ and $\zeta - 1$ are associated for each $m \geq 0$.

*Proof.* If $n = 1$, then $\zeta = 1$, and all the elements are $0$. Let $n \geq 2$. Then $\zeta \neq 1$ and $\zeta^j \neq 1$, so the quotients below make sense in the field of fractions of $A$. For (a), the quotient $(\zeta^j - 1)/(\zeta - 1) = 1 + \zeta + \dots + \zeta^{j-1}$ is a polynomial in $\zeta$. Choose $k \geq 1$ with $jk \equiv 1 \pmod n$. Then $\zeta = (\zeta^j)^k$, and $(\zeta - 1)/(\zeta^j - 1) = 1 + \zeta^j + \dots + \zeta^{j(k-1)}$ is also a polynomial in $\zeta$. So both quotients lie in $A$, and their product is $1$. For (b), apply (a) to $i$ and to $j$, since association is an equivalence relation. For (c), $\zeta^{m+j} - \zeta^m = \zeta^m(\zeta^j - 1)$, and $\zeta^m$ is a unit with the inverse $\zeta^{(n-1)m}$. Then apply (a). $\square$

### Examples

**Example (The eighth roots of unity).** Let $\zeta = e^{2\pi i/8} = (1+i)/\sqrt{2}$. Then $\Phi_8 = X^4 + 1$, and $\mathbb{Q}(\zeta) = \mathbb{Q}(i, \sqrt{2})$, since $\zeta^2 = i$ and $\zeta + \zeta^{-1} = \sqrt{2}$. The group $(\mathbb{Z}/8\mathbb{Z})^\times = \{1, 3, 5, 7\}$ has each element of order $2$, so it is the Klein four group, not cyclic. The automorphism $\zeta \mapsto \zeta^7 = \bar\zeta$ is complex conjugation, which fixes $\sqrt{2}$; $\zeta \mapsto \zeta^5 = -\zeta$ fixes $i$; $\zeta \mapsto \zeta^3$ fixes $i\sqrt{2} = \zeta + \zeta^3$.

**Example (Irreducibility needs the right base field).** Modulo each prime $p$, $X^4 + 1$ is reducible. For $p = 2$, $X^4 + 1 = (X + 1)^4$. For $p$ odd, the group of units of $\mathbb{F}_{p^2}$ has $p^2 - 1 \equiv 0 \pmod 8$ elements, so it contains a primitive eighth root of unity, whose minimal polynomial over $\mathbb{F}_p$ has degree at most $2$. So the irreducibility of $\Phi_n$ is a fact about $\mathbb{Q}$.

**Example (The hypotheses of the prime power test).** The number $-4$ is not a square in $\mathbb{Q}$, but $X^4 + 4 = (X^2 + 2X + 2)(X^2 - 2X + 2)$. So for $p = 2$ the condition that $a$ is not a $p$th power does not give the irreducibility of $X^{p^n} - a$; the full test also excludes $a = -4b^4$. And without the roots of unity in $K$, Kummer's theorem fails: the splitting field of $X^3 - 2$ over $\mathbb{Q}$ has the group $S_3$, which is not cyclic, and $\mathbb{Q}(\sqrt[3]{2})/\mathbb{Q}$ is not even normal.

### The library around it

The folder `Mathlib.RingTheory.RootsOfUnity` holds the general theory, with the explicit complex roots in `Complex`. The cyclotomic polynomials are in `Mathlib.RingTheory.Polynomial.Cyclotomic`, and the cyclotomic fields and their rings of integers in `Mathlib.NumberTheory.Cyclotomic`. The reference table lists the declarations of the section.

The module `Mathlib.RingTheory.RootsOfUnity.Complex` describes the complex roots of unity, and Section 3 proves its main results in full. `Complex.isPrimitiveRoot_exp` says that $e^{2\pi i/n}$ is a primitive $n$th root of unity for $n \neq 0$, and `Complex.isPrimitiveRoot_iff` says that the primitive $n$th roots are exactly the numbers $e^{2\pi i k/n}$ with $0 \le k < n$ and $\gcd(k, n) = 1$. Then `Complex.card_rootsOfUnity` and `Complex.card_primitiveRoots` count $n$ and $\varphi(n)$ of them. A root of unity has absolute value $1$ (`Complex.norm_eq_one_of_mem_rootsOfUnity`), so its conjugate is its inverse (`Complex.conj_rootsOfUnity`). The lemmas `IsPrimitiveRoot.arg` and `IsPrimitiveRoot.arg_ext` describe the argument of a primitive root and show that the argument determines the root.

The module `Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed` gives the instances of `HasEnoughRootsOfUnity` for a separably closed field, the separable closure and the algebraic closure, for each $n$ that is nonzero in the field.

The module `Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits` compares the elements $\zeta^j - 1$ for a primitive $n$th root of unity $\zeta$ in a domain. The lemma on cyclotomic units in the part Theorems and proofs gives its main results. The sum $1 + \zeta + \dots + \zeta^{j-1}$ is thus a unit, which is `IsPrimitiveRoot.geom_sum_isUnit`; units of this form are the cyclotomic units. The same module proves `IsPrimitiveRoot.sub_one_dvd_natCast`: $\zeta - 1$ divides $n$ for $n > 1$.

- `IsPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime`: for a primitive `n`th root `ζ` in a domain and `j` coprime to `n`, it states `Associated (ζ - 1) (ζ ^ j - 1)`.
- `IsPrimitiveRoot.associated_pow_sub_one_pow_of_coprime`: for `i` and `j` coprime to `n`, it states `Associated (ζ ^ j - 1) (ζ ^ i - 1)`.
- `IsPrimitiveRoot.associated_pow_add_sub_sub_one`: for `2 ≤ n`, each `i` and `j` coprime to `n`, it states `Associated (ζ - 1) (ζ ^ (i + j) - ζ ^ i)`.

The module `Mathlib.RingTheory.RootsOfUnity.Lemmas` gives the exact product. For a primitive $n$th root $\mu$ in a domain, `IsPrimitiveRoot.prod_one_sub_pow_eq_order` states
$$\prod_{k=1}^{n-1} (1 - \mu^k) = n.$$
It follows from the factorization $1 + X + \dots + X^{n-1} = \prod_{k=1}^{n-1}(X - \mu^k)$ at $X = 1$. Then `IsPrimitiveRoot.self_sub_one_pow_dvd_order` says that $(\mu - 1)^k$ divides $n$ in $\mathbb{Z}[\mu]$ for $k < n$, since each factor $1 - \mu^k$ is a multiple of $\mu - 1$.

### Exercises

1. (A) Compute $\Phi_n$ for $n \leq 12$ from $X^n - 1 = \prod_{d \mid n} \Phi_d$, and check that $\Phi_p = X^{p-1} + \dots + X + 1$ for $p$ prime.
2. (A) Show that the group of roots of unity of $\mathbb{Q}(i)$ has order $4$, and that $\mathbb{Q}(\zeta_3)$ has six roots of unity.
3. (A) List the subfields of $\mathbb{Q}(\zeta_5)$, and show that $\mathbb{Q}(\sqrt 5)$ is one of them. *Hint:* $(\mathbb{Z}/5\mathbb{Z})^\times$ is cyclic of order $4$; compute $(\zeta + \zeta^4)^2$.
4. (B) Let $p$ be an odd prime. Show that $\mathbb{Q}(\zeta_p)$ contains exactly one quadratic field, and that it is $\mathbb{Q}(\sqrt{\pm p})$ with the sign $(-1)^{(p-1)/2}$. *Hint:* the discriminant of $\Phi_p$.
5. (B) Show that $\operatorname{Gal}(\mathbb{F}_q(\zeta_n)/\mathbb{F}_q)$, for $\gcd(q, n) = 1$, is the cyclic subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ generated by $q$. Deduce that $\Phi_n$ is irreducible over $\mathbb{F}_p$ if and only if $p$ generates $(\mathbb{Z}/n\mathbb{Z})^\times$.
6. (C) Show that each finite abelian group is the Galois group of some extension of $\mathbb{Q}$. *Hint:* use primes $p \equiv 1 \pmod m$, the existence of which is a special case of the theorem of Dirichlet that has an elementary proof with $\Phi_m$.

### Notes and history

Gauss proved the irreducibility of $\Phi_p$ in the Disquisitiones Arithmeticae (1801) and deduced the construction of the regular $17$-gon. The irreducibility of $\Phi_n$ for all $n$ was proved by Kronecker in 1854; the proof by reduction modulo $p$ is due to Dedekind (1857). Kummer used the extensions $\mathbb{Q}(\zeta_p, \sqrt[p]{a})$ in his work on Fermat's last theorem, and Hilbert set out Kummer theory in his Zahlbericht of 1897.

### Reference

<?reference?>
