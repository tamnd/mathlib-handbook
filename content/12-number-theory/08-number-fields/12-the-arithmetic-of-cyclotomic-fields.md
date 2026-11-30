---
title: The arithmetic of cyclotomic fields
kind: theory
modules:
  - Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
  - Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
explains:
  E3: [IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton, IsCyclotomicExtension.Rat.ramificationIdxIn_eq, IsCyclotomicExtension.Rat.inertiaDegIn_eq]
  E2: [IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure, IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow, IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow, IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd, IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd]
  E1: auto
lower:
  IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure: "the form of isIntegralClosure_adjoin_singleton for the concrete ring CyclotomicRing n ℤ ℚ inside CyclotomicField n ℚ"
  IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow: "the special case m = 1 of ramificationIdxIn_eq, for the field of the p^(k+1)-th roots of unity"
  IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow: "the special case m = 1 of inertiaDegIn_eq, stated for one prime P over p"
  IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow: "the special case m = 1 of the count of primes that follows from ramificationIdxIn_eq and inertiaDegIn_eq"
  IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd: "the case of ramificationIdxIn_eq for a prime p that does not divide n, where p is unramified"
  IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd: "the case of inertiaDegIn_eq for a prime p that does not divide n"
families: []
requires: [V11.C08, V12.C06, V07.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The arithmetic of cyclotomic fields

### Overview

Section 5 described the library on the cyclotomic fields $K = \mathbb{Q}(\zeta_n)$ and stated their main invariants. This section proves the two theorems on which the arithmetic of these fields rests. The first theorem says that the ring of integers is as small as possible: $\mathcal{O}_K = \mathbb{Z}[\zeta_n]$. The second theorem is the decomposition law. Write $n = p^am$ with $p \nmid m$. Then
$$p\mathcal{O}_K = (\mathfrak{P}_1\cdots\mathfrak{P}_g)^{\varphi(p^a)},$$
where the $\mathfrak{P}_i$ are distinct primes with residue degree $f$, the order of $p$ modulo $m$, and $g = \varphi(m)/f$. So the factorization of $p$ depends only on the power of $p$ in $n$ and on the class of $p$ modulo $m$.

The two theorems fit together. The first theorem makes $\mathbb{Z}[\zeta_n]$ equal to $\mathcal{O}_K$, so the theorem of Kummer and Dedekind of Section 1 applies to every prime $p$ with $\alpha = \zeta_n$. Then the decomposition law is a statement about the factorization of the cyclotomic polynomial $\Phi_n$ modulo $p$, and this is a question about finite fields.

The proof of the first theorem has two steps. For $n = p^a$, the element $\zeta - 1$ is a root of an Eisenstein polynomial, and the discriminant of $\mathbb{Z}[\zeta]$ is a power of $p$. Together these facts give $\mathcal{O}_K = \mathbb{Z}[\zeta]$. For general $n$, the field $K$ is a compositum of prime power cyclotomic fields, and their discriminants are coprime.

### Definitions

The objects are those of Section 5. Let $n \ge 1$, let $K$ be a field with `[IsCyclotomicExtension {n} ℚ K]`, and let $\zeta \in K$ be a primitive $n$-th root of unity. Then $K = \mathbb{Q}(\zeta)$ and $[K : \mathbb{Q}] = \varphi(n)$, because the cyclotomic polynomial $\Phi_n$ is irreducible over $\mathbb{Q}$ (`Polynomial.cyclotomic.irreducible_rat`). The subring $\mathbb{Z}[\zeta]$ is written `ℤ[ζ]` in Lean, and it is contained in $\mathcal{O}_K$, since $\zeta$ is a root of the monic polynomial $X^n - 1$.

For a prime $p$, Mathlib measures the factorization of $p\mathcal{O}_K$ by two numbers. The extension $K/\mathbb{Q}$ is Galois, so the Galois group permutes the primes over $p$ transitively, and all these primes have the same ramification index $e$ and the same inertia degree $f$ (Section 7). These common values are `Ideal.ramificationIdxIn` and `Ideal.inertiaDegIn` of the ideal `Ideal.span {(p : ℤ)}`. The set of the primes over $p$ is `Ideal.primesOver`, and its number $g$ satisfies $gef = [K : \mathbb{Q}]$ (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`).

The order of $p$ modulo $m$, for $p \nmid m$, is the smallest $f \ge 1$ with $p^f \equiv 1 \pmod m$. In Lean it is `orderOf (p : ZMod m)`.

### Theorems and proofs

#### The ring of integers

Two lemmas prepare the proof. The first lemma bounds the denominators of an integer of $K$ in the basis of powers of $\zeta$.

**Lemma (Discriminant and denominators).** Let $L$ be a number field of degree $d$, let $\alpha \in \mathcal{O}_L$ with $L = \mathbb{Q}(\alpha)$, and let $\Delta = \operatorname{disc}(1, \alpha, \dots, \alpha^{d-1}) \in \mathbb{Z}$. Then $\Delta\,\mathcal{O}_L \subseteq \mathbb{Z}[\alpha]$.

*Proof.* Let $x \in \mathcal{O}_L$, and write $x = \sum_jc_j\alpha^j$ with $c_j \in \mathbb{Q}$. For $0 \le i \le d - 1$, apply the trace to $x\alpha^i$: $\operatorname{Tr}(x\alpha^i) = \sum_jc_j\operatorname{Tr}(\alpha^{i+j})$. The left sides and the matrix $M = (\operatorname{Tr}(\alpha^{i+j}))$ have integer entries, because the trace of an algebraic integer is an integer. By definition $\det M = \Delta$, and $\Delta \ne 0$ since $L/\mathbb{Q}$ is separable. By Cramer's rule, each $c_j$ is an integer divided by $\Delta$. So $\Delta x \in \mathbb{Z}[\alpha]$. $\square$

The second lemma is the reason that Eisenstein polynomials are useful for rings of integers.

**Lemma (Eisenstein).** Let $\pi \in \mathcal{O}_L$ be a root of a monic polynomial $h = X^d + c_{d-1}X^{d-1} + \dots + c_0 \in \mathbb{Z}[X]$ that is Eisenstein at $p$: $p \mid c_i$ for each $i$ and $p^2 \nmid c_0$. Let $d = [L : \mathbb{Q}]$. If $x \in \mathcal{O}_L$ and $px \in \mathbb{Z}[\pi]$, then $x \in \mathbb{Z}[\pi]$.

*Proof.* Write $px = \sum_{i=0}^{d-1}a_i\pi^i$ with $a_i \in \mathbb{Z}$. Assume that some $a_i$ is not divisible by $p$, and let $i_0$ be the smallest such index. The terms with $i < i_0$ are in $p\mathbb{Z}[\pi]$, so $y = \frac1p\sum_{i \ge i_0}a_i\pi^i$ is in $\mathcal{O}_L$. From $h(\pi) = 0$, $\pi^d = -\sum_ic_i\pi^i \in p\,\mathcal{O}_L$, so $\pi^j/p \in \mathcal{O}_L$ for each $j \ge d$. Multiply $y$ by $\pi^{d-1-i_0}$. All terms with $i > i_0$ then have a power $\pi^j$ with $j \ge d$, so $a_{i_0}\pi^{d-1}/p \in \mathcal{O}_L$. Since $h$ is irreducible, its roots are the conjugates of $\pi$, so $N(\pi) = \pm c_0$, and
$$N\Big(\frac{a_{i_0}\pi^{d-1}}{p}\Big) = \pm\frac{a_{i_0}^d\,c_0^{d-1}}{p^d}.$$
The power of $p$ in the numerator is $p^{d-1}$, so this rational number is not an integer. This contradicts the integrality of $a_{i_0}\pi^{d-1}/p$. So $p$ divides every $a_i$, and $x = \sum_i(a_i/p)\pi^i \in \mathbb{Z}[\pi]$. $\square$

**Theorem (The ring of integers of a cyclotomic field).** Let $K = \mathbb{Q}(\zeta)$ with $\zeta$ a primitive $n$-th root of unity. Then $\mathcal{O}_K = \mathbb{Z}[\zeta]$.

::: mathlib
`IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton` · `Mathlib.NumberTheory.NumberField.Cyclotomic.Basic`

Mathlib states the theorem as `IsIntegralClosure ℤ[ζ] ℤ K`: the subring `ℤ[ζ]` is the integral closure of `ℤ` in `K`. The equivalent form inside `𝓞 K` is `IsCyclotomicExtension.Rat.adjoin_singleton_eq_top`. The proof is an induction on $n$ by `Nat.recOnPrimeCoprime`. The prime power case is `IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow`, and the coprime case uses `NumberField.linearDisjoint_of_isGalois_isCoprime_discr` and `IsDedekindDomain.adjoin_union_eq_top_of_isCoprime_differentialIdeal`.

<?decl IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton?>
:::

*Proof.* Step 1: $n = p^a$ with $a \ge 1$. Let $d = \varphi(n)$ and $\pi = \zeta - 1$, so $\mathbb{Z}[\zeta] = \mathbb{Z}[\pi]$. Here
$$\Phi_n(X) = \frac{X^{p^a} - 1}{X^{p^{a-1}} - 1} = \sum_{j=0}^{p-1}X^{jp^{a-1}}.$$
So $\Phi_n(1) = p$, and modulo $p$, $\Phi_n(X) \equiv (X - 1)^{p^a}/(X - 1)^{p^{a-1}} = (X - 1)^d$. The polynomial $h(Y) = \Phi_n(Y + 1)$ is monic of degree $d$, it is $Y^d$ modulo $p$, and $h(0) = p$. So $h$ is Eisenstein at $p$, and $h(\pi) = 0$.

Next, the discriminant $\Delta$ of $1, \zeta, \dots, \zeta^{d-1}$ is $\pm N(\Phi_n'(\zeta))$. Differentiate $\Phi_n(X)(X^{p^{a-1}} - 1) = X^{p^a} - 1$ and put $X = \zeta$: $\Phi_n'(\zeta)(\omega - 1) = p^a\zeta^{p^a - 1}$, where $\omega = \zeta^{p^{a-1}}$ is a primitive $p$-th root of unity. Take norms. The norm of $\zeta$ is $\pm1$, and $N(\omega - 1)$ is $\pm p^{d/(p-1)}$, because $N_{\mathbb{Q}(\omega)/\mathbb{Q}}(\omega - 1) = \pm\Phi_p(1) = \pm p$ and $[K : \mathbb{Q}(\omega)] = d/(p - 1)$. So $\Delta = \pm p^{ad - d/(p-1)}$ is $\pm$ a power of $p$.

By the first lemma, the finite abelian group $\mathcal{O}_K/\mathbb{Z}[\zeta]$ is killed by $\Delta$, so its order is a power of $p$. If the group is not trivial, it has an element of order $p$: an $x \in \mathcal{O}_K$ with $x \notin \mathbb{Z}[\pi]$ and $px \in \mathbb{Z}[\pi]$. This contradicts the Eisenstein lemma. So $\mathcal{O}_K = \mathbb{Z}[\zeta]$.

Step 2: the discriminant for any $n$. Let $\mathcal{O}_K = \mathbb{Z}[\zeta]$ for some $n$. Then $d_K = \pm N(\Phi_n'(\zeta))$. Write $X^n - 1 = \Phi_n(X)u(X)$, differentiate and put $X = \zeta$: $\Phi_n'(\zeta)u(\zeta) = n\zeta^{n-1}$. So $\Phi_n'(\zeta)$ divides $n$ in $\mathcal{O}_K$, its norm divides $n^{\varphi(n)}$, and only the primes that divide $n$ divide $d_K$.

Step 3: $n = n_1n_2$ with $n_1, n_2 > 1$ coprime. Assume the theorem for $n_1$ and $n_2$, by induction on the number of prime factors of $n$. The elements $\zeta_1 = \zeta^{n_2}$ and $\zeta_2 = \zeta^{n_1}$ are primitive roots of order $n_1$ and $n_2$. Let $K_1 = \mathbb{Q}(\zeta_1)$ and $K_2 = \mathbb{Q}(\zeta_2)$, with degrees $r = \varphi(n_1)$ and $s = \varphi(n_2)$. With $un_2 + vn_1 = 1$, $\zeta = \zeta_1^u\zeta_2^v$. So $K = K_1K_2$, and $[K : \mathbb{Q}] = \varphi(n) = rs$. By Step 2, $d_1 = d_{K_1}$ and $d_2 = d_{K_2}$ are coprime.

Let $\alpha_1, \dots, \alpha_r$ and $\beta_1, \dots, \beta_s$ be integral bases of $\mathcal{O}_{K_1}$ and $\mathcal{O}_{K_2}$. The $rs$ products $\alpha_i\beta_j$ span $K$ over $\mathbb{Q}$, so they are a basis. Let $x \in \mathcal{O}_K$, and write $x = \sum_{i,j}(m_{ij}/m)\alpha_i\beta_j$ with integers $m_{ij}$ and $m \ge 1$. The field $K$ has $[K : K_2] = r$ embeddings into $\mathbb{C}$ that are the identity on $K_2$. They are determined by their values on $\zeta_1$, so they restrict to the $r$ distinct embeddings $\sigma_1, \dots, \sigma_r$ of $K_1$. Apply them to $x$:
$$\sigma_k(x) = \sum_i\sigma_k(\alpha_i)x_i, \qquad x_i = \sum_j\frac{m_{ij}}{m}\beta_j \in K_2.$$
Let $\delta = \det(\sigma_k(\alpha_i))$, so $\delta^2 = d_1$. By Cramer's rule, $x_i = \gamma_i/\delta$, where $\gamma_i$ is a determinant of algebraic integers. So $d_1x_i = \delta\gamma_i$ is an algebraic integer in $K_2$, so it is in $\mathcal{O}_{K_2}$, and $m \mid d_1m_{ij}$ for all $i, j$. By symmetry, $m \mid d_2m_{ij}$. Since $\gcd(d_1, d_2) = 1$, $m \mid m_{ij}$. So $x \in \mathcal{O}_{K_1}\mathcal{O}_{K_2} = \mathbb{Z}[\zeta_1, \zeta_2] = \mathbb{Z}[\zeta]$. $\square$

**Corollary.** The concrete ring `CyclotomicRing n ℤ ℚ` is the integral closure of $\mathbb{Z}$ in `CyclotomicField n ℚ`.

*Proof.* `CyclotomicRing n ℤ ℚ` is the subring of `CyclotomicField n ℚ` generated by the $n$-th roots of unity. Each of them is a power of one primitive root $\zeta$, so this subring is $\mathbb{Z}[\zeta]$, and the theorem applies. $\square$

::: mathlib
`IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure` · `Mathlib.NumberTheory.NumberField.Cyclotomic.Basic`

The statement is `IsIntegralClosure (CyclotomicRing n ℤ ℚ) ℤ (CyclotomicField n ℚ)`, with `n` explicit.

<?decl IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure?>
:::

#### The decomposition law

The proof of the decomposition law needs two facts on cyclotomic polynomials modulo $p$.

**Lemma (Reduction of the power of p).** Let $n = p^am$ with $p \nmid m$ and $a \ge 1$. Then $\Phi_n \equiv \Phi_m^{\varphi(p^a)} \pmod p$.

*Proof.* Compare the roots in $\mathbb{C}$. If $p \nmid m$, a root of $\Phi_m(X^p)$ is an $x$ such that $x^p$ has order $m$, so $x$ has order $m$ or $pm$. Both sides of $\Phi_m(X^p) = \Phi_{pm}(X)\Phi_m(X)$ are monic, they have simple roots, and they have the same roots, so they are equal. In the same way, $\Phi_{pk}(X) = \Phi_k(X^p)$ when $p \mid k$. Modulo $p$, $g(X^p) \equiv g(X)^p$ for each $g \in \mathbb{Z}[X]$. So $\Phi_{pm} \equiv \Phi_m^{p-1}$, and $\Phi_{p^{j+1}m} \equiv \Phi_{p^jm}^p$ for $j \ge 1$. By induction, $\Phi_{p^am} \equiv \Phi_m^{(p-1)p^{a-1}}$. $\square$

In Mathlib this is `Polynomial.cyclotomic_mul_prime_pow_eq`, for a ring of characteristic $p$.

**Lemma (The unramified part).** Let $p \nmid m$, and let $f$ be the order of $p$ modulo $m$. Then $\Phi_m$ modulo $p$ is a product of $\varphi(m)/f$ distinct monic irreducible polynomials of degree $f$.

*Proof.* The derivative of $X^m - 1$ is $mX^{m-1}$, and $m \ne 0$ in $\mathbb{F}_p$. So $X^m - 1 = \prod_{d \mid m}\Phi_d$ has simple roots in an algebraic closure of $\mathbb{F}_p$. Let $\xi$ be a root of $\Phi_m$ modulo $p$. If $\xi^d = 1$ for a $d \mid m$ with $d < m$, then $\xi$ is a root of some $\Phi_e$ with $e \mid d$, and so a double root of $X^m - 1$. So $\xi$ has order exactly $m$. Now $\xi \in \mathbb{F}_{p^r}$ if and only if $\xi^{p^r - 1} = 1$, that is, $m \mid p^r - 1$. So $\xi$ has degree $f$ over $\mathbb{F}_p$, and so does each irreducible factor of $\Phi_m$. The factors are distinct because the roots are simple, and their number is $\varphi(m)/f$. $\square$

**Theorem (The decomposition law).** Let $K = \mathbb{Q}(\zeta_n)$, let $p$ be prime, and write $n = p^am$ with $p \nmid m$ and $a \ge 0$. Let $f$ be the order of $p$ modulo $m$. Then
$$p\mathcal{O}_K = (\mathfrak{P}_1\cdots\mathfrak{P}_g)^{\varphi(p^a)}$$
with distinct primes $\mathfrak{P}_i$, each with residue field $\mathbb{F}_{p^f}$, and $g = \varphi(m)/f$. So $e = \varphi(p^a)$, which is $p^{a-1}(p - 1)$ for $a \ge 1$.

::: mathlib
`IsCyclotomicExtension.Rat.ramificationIdxIn_eq`, `IsCyclotomicExtension.Rat.inertiaDegIn_eq` · `Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal`

The two statements are for $a = k + 1 \ge 1$, with the hypotheses `n = p ^ (k + 1) * m` and `¬p ∣ m`. They give `ramificationIdxIn = p ^ k * (p - 1)` and `inertiaDegIn = orderOf (p : ZMod m)`. Mathlib does not use the lemma on $\Phi_n$ modulo $p$ for $a \ge 1$. It puts the field $\mathbb{Q}(\zeta_m)$ between $\mathbb{Q}$ and $K$, uses the two corollaries below in the two steps of the tower, and multiplies.

<?decl IsCyclotomicExtension.Rat.ramificationIdxIn_eq?>
<?decl IsCyclotomicExtension.Rat.inertiaDegIn_eq?>
:::

*Proof.* By the theorem on the ring of integers, $\mathcal{O}_K = \mathbb{Z}[\zeta]$. So the conductor of $\mathbb{Z}[\zeta]$ is $\mathcal{O}_K$, and the theorem of Kummer and Dedekind of Section 1 applies to every prime $p$, with $\alpha = \zeta$ and the minimal polynomial $\Phi_n$. By the first lemma (or trivially, if $a = 0$), $\Phi_n \equiv \Phi_m^{\varphi(p^a)} \pmod p$. By the second lemma, $\Phi_m \equiv \bar g_1\cdots\bar g_g$ with distinct monic irreducible $\bar g_i$ of degree $f$, and $g = \varphi(m)/f$. So $\Phi_n \equiv \prod_i\bar g_i^{\varphi(p^a)}$. The theorem of Kummer and Dedekind now gives $p\mathcal{O}_K = \prod_i\mathfrak{P}_i^{\varphi(p^a)}$ with $\mathfrak{P}_i = (p, g_i(\zeta))$ and $\mathcal{O}_K/\mathfrak{P}_i \cong \mathbb{F}_p[X]/(\bar g_i)$, a field with $p^f$ elements. As a check, $gef = \varphi(m)\varphi(p^a) = \varphi(n)$. $\square$

The two extreme cases have their own names in Mathlib.

**Corollary (Primes that do not divide n).** If $p \nmid n$, then $p$ is unramified in $\mathbb{Q}(\zeta_n)$, and its inertia degree is the order of $p$ modulo $n$.

*Proof.* This is the case $a = 0$, $m = n$ of the theorem, with $\varphi(1) = 1$. $\square$

::: mathlib
`IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd`, `IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd` · `Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal`

The field is a cyclotomic extension for `{m}`, and the hypothesis is `¬p ∣ m`. Mathlib proves them with the Kummer-Dedekind theorem for number fields of Section 7.

<?decl IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd?>
<?decl IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd?>
:::

**Corollary (Prime powers).** Let $n = p^{k+1}$. Then $p\mathcal{O}_K = (\zeta - 1)^{\varphi(n)}$. So $p$ is totally ramified: there is one prime over $p$, with $e = p^k(p - 1)$ and $f = 1$.

*Proof.* This is the case $m = 1$ of the theorem: $f = 1$ and $g = \varphi(1) = 1$. The prime is $(p, \zeta - 1) = (\zeta - 1)$, since $\Phi_n(1) = p$ is a multiple of $\zeta - 1$. $\square$

::: mathlib
`IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow`, `IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow` · `Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal`

The second statement is for one prime `P` with the instances `[P.IsPrime]` and `[P.LiesOver (span {(p : ℤ)})]`. The count of the primes is `IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow`.

<?decl IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow?>
<?decl IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow?>
:::

### Examples

**Example (The field of the twelfth roots of unity).** Let $n = 12$, so $[K : \mathbb{Q}] = 4$. For $p = 2$: $n = 2^2 \cdot 3$, $e = \varphi(4) = 2$, and $2$ has order $2$ modulo $3$, so $f = 2$ and $g = 1$. For $p = 3$: $n = 3 \cdot 4$, $e = 2$, and $3$ has order $2$ modulo $4$, so $f = 2$ and $g = 1$. For $p = 5$: $5^2 = 25 \equiv 1 \pmod{12}$, so $e = 1$, $f = 2$ and $g = 2$. For $p = 13 \equiv 1 \pmod{12}$: $e = f = 1$ and $g = 4$. In each case $gef = 4$.

**Example (The eighth roots of unity modulo 3).** Here $\Phi_8 = X^4 + 1$, and modulo $3$,
$$X^4 + 1 \equiv (X^2 + X + 2)(X^2 + 2X + 2).$$
Both factors are irreducible, since they have no root in $\mathbb{F}_3$. So $3\mathcal{O}_K = (3, \zeta^2 + \zeta + 2)(3, \zeta^2 + 2\zeta + 2)$, with $f = 2$. This agrees with the theorem: $3^2 = 9 \equiv 1 \pmod 8$.

**Example (An index prime to p).** For $K = \mathbb{Q}(\sqrt5)$, the polynomial $X^2 - 5$ is Eisenstein at $5$. By the Eisenstein lemma, the index $[\mathcal{O}_K : \mathbb{Z}[\sqrt5]]$ is prime to $5$. It is $2$, by Section 1.

**Counterexample (The condition p squared does not divide c zero).** Let $\pi = 2i$, a root of $X^2 + 4$. All coefficients except the leading one are divisible by $2$, but $4$ is divisible by $2^2$. The element $x = i$ is in $\mathbb{Z}[i] = \mathcal{O}_{\mathbb{Q}(i)}$, and $2x = \pi \in \mathbb{Z}[\pi]$, but $x \notin \mathbb{Z}[\pi] = \mathbb{Z} + 2i\mathbb{Z}$. So the Eisenstein lemma fails without the condition $p^2 \nmid c_0$.

### The library around it

- `IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow`: for $n = p^{k+1}$, the set `primesOver` of the primes over $p$ has exactly one element.
- `IsCyclotomicExtension.Rat.ramificationIdx_eq` and `IsCyclotomicExtension.Rat.inertiaDeg_eq` are the forms of the decomposition law for one prime `P` over $p$.
- `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt` says that $\Phi_{p^{k+1}}(X + 1)$ is Eisenstein at $p$, as in Step 1.
- `mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt` is the Eisenstein lemma, and `Algebra.discr_mul_isIntegral_mem_adjoin` is the lemma on the discriminant and the denominators.
- `Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd` and `Polynomial.cyclotomic_mul_prime_dvd_eq_pow` are the two steps of the induction in the first lemma of the decomposition law.
- `IsPrimitiveRoot.adjoinEquivRingOfIntegers` is the isomorphism `ℤ[ζ] ≃ₐ[ℤ] 𝓞 K` that comes from the theorem on the ring of integers.

The closed formula for the discriminant of $\mathbb{Q}(\zeta_n)$, `IsCyclotomicExtension.Rat.discr`, is in Section 5.

### Exercises

1. (A) For $n = 15$, find $e$, $f$ and $g$ for the primes $2$, $3$, $5$, $7$, $11$ and $31$, and check $gef = 8$ in each case.
2. (A) Factor $X^4 + 1$ modulo $5$ and modulo $7$. Deduce the factorization of $5$ and $7$ in $\mathbb{Z}[\zeta_8]$.
3. (A) Let $\alpha = \sqrt[3]{2}$. Show that $X^3 - 2$ is Eisenstein at $2$ and that $(X - 1)^3 - 2$, the polynomial of $\alpha + 1$, is Eisenstein at $3$. The discriminant of $1, \alpha, \alpha^2$ is $-108$. Deduce that $\mathcal{O}_K = \mathbb{Z}[\alpha]$ for $K = \mathbb{Q}(\alpha)$.
4. (B) Show that a prime $p$ ramifies in $\mathbb{Q}(\zeta_n)$ if and only if $p \mid n$, except when $p = 2$ and $n \equiv 2 \pmod 4$.
5. (B) For $p$ prime, compute the discriminant of $1, \zeta_p, \dots, \zeta_p^{p-2}$ by Step 1 of the proof, and compare with `IsCyclotomicExtension.Rat.discr_prime`.
6. (B) Prove the identities $\Phi_m(X^p) = \Phi_{pm}(X)\Phi_m(X)$ for $p \nmid m$ and $\Phi_{pk}(X) = \Phi_k(X^p)$ for $p \mid k$ in full, with the degrees of both sides.
7. (C) Let $p$ be an odd prime and $F$ the quadratic subfield of $\mathbb{Q}(\zeta_p)$. Let $q \ne p$ be prime. Use the decomposition law and the Galois group $(\mathbb{Z}/p\mathbb{Z})^\times$ of Section 5 to show that $q$ splits in $F$ if and only if $q$ is a square modulo $p$.
8. (C) Let $K_1$ and $K_2$ be number fields in $\mathbb{C}$ with $[K_1K_2 : \mathbb{Q}] = [K_1 : \mathbb{Q}][K_2 : \mathbb{Q}]$ and coprime discriminants. Show that $\mathcal{O}_{K_1K_2} = \mathcal{O}_{K_1}\mathcal{O}_{K_2}$, as in Step 3.

### Notes and history

Kummer studied the arithmetic of $\mathbb{Z}[\zeta_p]$ in his work on Fermat's equation, and he found the factorization of the primes in it. Dedekind proved the general theorem on the factorization of a prime by the factors of a polynomial modulo $p$, and Hilbert gave a full account of cyclotomic fields in his report on algebraic number fields. The decomposition law is the first case of class field theory: the splitting of $p$ in $\mathbb{Q}(\zeta_n)$ depends only on $p$ modulo $n$, and the Galois group is $(\mathbb{Z}/n\mathbb{Z})^\times$. Washington, *Introduction to Cyclotomic Fields*, Chapter 2, and Marcus, *Number Fields*, Chapter 3, give the proofs of this section. Exercise 7 leads to a proof of quadratic reciprocity.

### Reference

<?reference?>
