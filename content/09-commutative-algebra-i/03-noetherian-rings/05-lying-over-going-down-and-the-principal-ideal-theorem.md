---
title: Lying over, going down and the principal ideal theorem
kind: theory
modules:
  - Mathlib.RingTheory.Ideal.GoingUp
  - Mathlib.RingTheory.Ideal.GoingDown
  - Mathlib.RingTheory.Ideal.KrullsHeightTheorem
explains:
  E3: [Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain, Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime, Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap, Algebra.HasGoingDown.of_comap_localRingHom_surjective, Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes]
  E2: []
  E1: auto
families: []
requires: [V06.C02, V09.C01, V09.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Lying over, going down and the principal ideal theorem

### Overview

Section 4 lists the library results on primes in an algebra $R \to S$ and on the height of a prime. This section proves five of them in full: lying over for an integral algebra in two forms, two criteria for going down, and Krull's principal ideal theorem. The last says that in a Noetherian ring, a prime that is minimal over a principal ideal has height at most $1$.

The proofs use only Chapter 1, Chapter 2 and Section 1. Nakayama's lemma and a chain condition of Chapter 4 appear here in special forms, with short proofs. Rings are commutative with $1$. For an algebra $R \to S$ and an ideal $Q$ of $S$, write $Q \cap R$ for the contraction of $Q$ to $R$.

### Definitions

**Definition (Integral algebra).** Let $S$ be an $R$-algebra. An element $s \in S$ is integral over $R$ if $s^n + a_1 s^{n-1} + \dots + a_n = 0$ for some $n \ge 1$ and some $a_i$ in the image of $R$. The algebra is integral if each element of $S$ is integral over $R$.

**Definition (Going down).** An $R$-algebra $S$ has going down if for each prime $Q$ of $S$ and each prime $\mathfrak{p} \subsetneq Q \cap R$ of $R$ there is a prime $P \subseteq Q$ of $S$ with $P \cap R = \mathfrak{p}$.

In $\operatorname{Spec} R$, a point $\mathfrak{q}$ is a specialization of $\mathfrak{p}$ if $\mathfrak{q}$ lies in the closure of $\{\mathfrak{p}\}$. By Chapter 2, Section 3, this holds exactly when $\mathfrak{p} \subseteq \mathfrak{q}$. A map $f : X \to Y$ of spaces is generalizing if for each $x' \in X$ and each $y \in Y$ with $f(x')$ a specialization of $y$ there is $x \in X$ with $x'$ a specialization of $x$ and $f(x) = y$.

::: mathlib
`Algebra.HasGoingDown` · `Mathlib.RingTheory.Ideal.GoingDown`

A class with one field: for `p` prime and `Q` prime with `p < Q.under R`, there is `P ≤ Q` with `P.IsPrime` and `P.LiesOver p`. Integrality is the class `Algebra.IsIntegral R S`, and `GeneralizingMap` is the property of maps of spaces. The map of spectra is `PrimeSpectrum.comap (algebraMap R S)`.

<?decl Algebra.HasGoingDown?>
:::

### Theorems and proofs

#### Lying over

Lying over needs three lemmas on integral algebras.

**Lemma (Quotients and localizations).** Let $S$ be integral over $R$.

1. For an ideal $Q$ of $S$, the ring $S/Q$ is integral over $R/(Q \cap R)$, and the map $R/(Q \cap R) \to S/Q$ is injective.
2. For a multiplicative set $T \subseteq R$, with image $T'$ in $S$, the ring $T'^{-1} S$ is integral over $T^{-1} R$.

*Proof.* (1) Reduce an equation of $s$ modulo $Q$. The kernel of $R \to S/Q$ is $Q \cap R$, so the induced map is injective. (2) Let $s/t \in T'^{-1} S$ with $s^n + a_1 s^{n-1} + \dots + a_n = 0$. Divide by $t^n$:
$$\Big(\frac{s}{t}\Big)^n + \frac{a_1}{t} \Big(\frac{s}{t}\Big)^{n-1} + \dots + \frac{a_n}{t^n} = 0,$$
and the coefficients $a_i / t^i$ come from $T^{-1} R$. $\square$

**Lemma (Fields in an integral extension).** Let $A \subseteq K$ be rings with $K$ a field and $K$ integral over $A$. Then $A$ is a field.

*Proof.* Let $a \in A$ be nonzero. Then $a^{-1} \in K$ is integral over $A$: $a^{-n} + c_1 a^{-(n-1)} + \dots + c_n = 0$ with $c_i \in A$. Multiply by $a^{n-1}$:
$$a^{-1} = -(c_1 + c_2 a + \dots + c_n a^{n-1}) \in A. \qquad \square$$

**Lemma (Maximal ideals contract to maximal ideals).** Let $S$ be integral over $R$ and $Q$ a maximal ideal of $S$. Then $Q \cap R$ is a maximal ideal of $R$.

*Proof.* By Lemma (Quotients and localizations), $R/(Q \cap R)$ is a subring of the field $S/Q$, and $S/Q$ is integral over it. By the previous lemma, $R/(Q \cap R)$ is a field. So $Q \cap R$ is maximal by Chapter 1, Section 10. $\square$

**Theorem (Lying over for a domain).** Let $S$ be a domain that is integral over $R$, and let $\mathfrak{p}$ be a prime of $R$ that contains $\ker(R \to S)$. Then there is a prime $Q$ of $S$ with $Q \cap R = \mathfrak{p}$.

*Proof.* The idea: localize at $\mathfrak{p}$, take a maximal ideal, and contract.

Let $T = R \setminus \mathfrak{p}$, let $T'$ be its image in $S$, and put $S' = T'^{-1} S$. There is a commutative square of ring maps
$$R \to R_{\mathfrak{p}} \to S', \qquad R \to S \to S'.$$
First, $S' \ne 0$. By the kernel theorem of Chapter 2, Section 1, $S' = 0$ only if $0 \in T'$, that is, only if some $t \in R \setminus \mathfrak{p}$ maps to $0$ in $S$. Such a $t$ lies in $\ker(R \to S) \subseteq \mathfrak{p}$, which is impossible. So $S'$ has a maximal ideal $\mathfrak{n}$ (Chapter 1, Section 10).

By Lemma (Quotients and localizations), $S'$ is integral over $R_{\mathfrak{p}}$. By the previous lemma, $\mathfrak{n} \cap R_{\mathfrak{p}}$ is a maximal ideal of $R_{\mathfrak{p}}$. The local ring $R_{\mathfrak{p}}$ has only the maximal ideal $\mathfrak{p} R_{\mathfrak{p}}$ (Chapter 2, Section 2), so $\mathfrak{n} \cap R_{\mathfrak{p}} = \mathfrak{p} R_{\mathfrak{p}}$. Let $Q$ be the contraction of $\mathfrak{n}$ to $S$. It is prime. By the commutative square, $Q \cap R$ is the contraction of $\mathfrak{p} R_{\mathfrak{p}}$ to $R$, which is $\mathfrak{p}$ by the theorem on prime ideals of $S^{-1} R$ in Chapter 2, Section 2. $\square$

The proof does not use that $S$ is a domain, but the next theorem uses the theorem in this form.

::: mathlib
`Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain` · `Mathlib.RingTheory.Ideal.GoingUp`

For `[IsDomain S] [Algebra.IsIntegral R S]`, a prime `P` of `R` and `RingHom.ker (algebraMap R S) ≤ P`, it gives `Q` with `Q.IsPrime` and `Ideal.under R Q = P`. The contraction `Ideal.under R Q` is the ideal $Q \cap R$.

<?decl Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain?>
:::

**Theorem (Lying over above a given prime).** Let $S$ be integral over $R$. Let $I$ be a prime of $S$ and $\mathfrak{p}$ a prime of $R$ with $I \cap R \subseteq \mathfrak{p}$. Then there is a prime $Q \supseteq I$ of $S$ with $Q \cap R = \mathfrak{p}$.

*Proof.* Put $\bar R = R/(I \cap R)$ and $\bar S = S/I$. By Lemma (Quotients and localizations), $\bar S$ is integral over $\bar R$ and the map $\bar R \to \bar S$ is injective. The ring $\bar S$ is a domain since $I$ is prime. The ideal $\bar{\mathfrak{p}} = \mathfrak{p}/(I \cap R)$ is a prime of $\bar R$, and it contains the kernel $0$. By the previous theorem there is a prime $\bar Q$ of $\bar S$ with $\bar Q \cap \bar R = \bar{\mathfrak{p}}$. Let $Q$ be the preimage of $\bar Q$ in $S$. Then $Q$ is prime and contains $I$. An element $r \in R$ lies in $Q$ exactly when its class lies in $\bar Q \cap \bar R = \bar{\mathfrak{p}}$, that is, when $r \in \mathfrak{p}$. So $Q \cap R = \mathfrak{p}$. $\square$

::: mathlib
`Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime` · `Mathlib.RingTheory.Ideal.GoingUp`

The hypotheses are `[Algebra.IsIntegral R S]`, primes `P` of `R` and `I` of `S`, and `Ideal.under R I ≤ P`. The result is `∃ Q ≥ I, Q.IsPrime ∧ Ideal.under R Q = P`. The version without the hypothesis that `I` is prime is `Ideal.exists_ideal_over_prime_of_isIntegral` of Section 4.

<?decl Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime?>
:::

#### Going down

**Theorem (Going down and generalizing maps).** An $R$-algebra $S$ has going down if and only if the map $\varphi^* : \operatorname{Spec} S \to \operatorname{Spec} R$, $Q \mapsto Q \cap R$, is generalizing.

*Proof.* By the theorem on points and closures, $Q'$ is a specialization of $Q$ in $\operatorname{Spec} S$ exactly when $Q \subseteq Q'$, and the same holds in $\operatorname{Spec} R$. So $\varphi^*$ is generalizing if and only if: for each prime $Q$ of $S$ and each prime $\mathfrak{p} \subseteq Q \cap R$, there is a prime $P \subseteq Q$ with $P \cap R = \mathfrak{p}$.

Assume going down. Let $\mathfrak{p} \subseteq Q \cap R$. If $\mathfrak{p} = Q \cap R$, take $P = Q$. Otherwise $\mathfrak{p} \subsetneq Q \cap R$, and going down gives $P$. Conversely, if $\varphi^*$ is generalizing and $\mathfrak{p} \subsetneq Q \cap R$, then the condition above gives $P \subseteq Q$ with $P \cap R = \mathfrak{p}$. $\square$

::: mathlib
`Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap` · `Mathlib.RingTheory.Ideal.GoingDown`

The statement is `Algebra.HasGoingDown R S ↔ GeneralizingMap (PrimeSpectrum.comap (algebraMap R S))`. The order and the specialization on `PrimeSpectrum R` agree by `PrimeSpectrum.le_iff_specializes`.

<?decl Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap?>
:::

For a prime $P$ of $S$ with $\mathfrak{q} = P \cap R$, the map $R \to S$ sends $R \setminus \mathfrak{q}$ into $S \setminus P$. By the universal property of Chapter 2, Section 1, it induces a local homomorphism $R_{\mathfrak{q}} \to S_P$, $a/t \mapsto a/t$. The square
$$R \to S \to S_P, \qquad R \to R_{\mathfrak{q}} \to S_P$$
commutes.

**Theorem (A local criterion for going down).** Assume that for each prime $P$ of $S$, with $\mathfrak{q} = P \cap R$, each prime of $R_{\mathfrak{q}}$ is the contraction of a prime of $S_P$. Then $S$ has going down over $R$.

*Proof.* Let $Q$ be a prime of $S$, put $\mathfrak{q} = Q \cap R$, and let $\mathfrak{p} \subsetneq \mathfrak{q}$ be prime. Since $\mathfrak{p} \cap (R \setminus \mathfrak{q}) = \emptyset$, the ideal $\mathfrak{p} R_{\mathfrak{q}}$ is a prime of $R_{\mathfrak{q}}$ whose contraction to $R$ is $\mathfrak{p}$ (Chapter 2, Section 2). By the hypothesis for $P = Q$, there is a prime $P'$ of $S_Q$ with $P' \cap R_{\mathfrak{q}} = \mathfrak{p} R_{\mathfrak{q}}$. Let $P$ be the contraction of $P'$ to $S$. It is prime, and $P \cap (S \setminus Q) = \emptyset$ by the same theorem of Chapter 2, so $P \subseteq Q$. By the commutative square, $P \cap R$ is the contraction of $P'$ along $R \to R_{\mathfrak{q}} \to S_Q$, that is, the contraction of $\mathfrak{p} R_{\mathfrak{q}}$ to $R$. This is $\mathfrak{p}$. $\square$

::: mathlib
`Algebra.HasGoingDown.of_comap_localRingHom_surjective` · `Mathlib.RingTheory.Ideal.GoingDown`

The hypothesis says that for each prime `P` of `S` the map `PrimeSpectrum.comap (Localization.localRingHom (Ideal.under R P) P (algebraMap R S) _)` is surjective. Here `Localization.localRingHom` is the map $R_{\mathfrak{q}} \to S_P$ of the text, between the models `Localization.AtPrime`.

<?decl Algebra.HasGoingDown.of_comap_localRingHom_surjective?>
:::

#### The principal ideal theorem

Recall from Section 4 that the height $\operatorname{ht} \mathfrak{p}$ of a prime is the supremum of the lengths $n$ of chains $\mathfrak{p}_0 \subsetneq \dots \subsetneq \mathfrak{p}_n = \mathfrak{p}$ of primes. So $\operatorname{ht} \mathfrak{p} \le 1$ means: each prime $\mathfrak{q} \subsetneq \mathfrak{p}$ is a minimal prime of $R$. The proof needs two tools of Chapter 4 in special forms.

**Lemma (Nakayama, local form).** Let $(A, \mathfrak{m})$ be a local ring and $M$ a finitely generated $A$-module with $M = \mathfrak{m} M$. Then $M = 0$.

*Proof.* Assume $M \ne 0$ and let $m_1, \dots, m_k$ be generators with $k \ge 1$ least. Since $m_k \in \mathfrak{m} M$, write $m_k = \sum_{i = 1}^k a_i m_i$ with $a_i \in \mathfrak{m}$. Then $(1 - a_k) m_k = \sum_{i < k} a_i m_i$. The element $1 - a_k$ is not in $\mathfrak{m}$, so it is a unit (Chapter 2, Section 2). So $m_k$ lies in the span of $m_1, \dots, m_{k-1}$, and $k$ is not least. $\square$

**Lemma (Chains in a local ring with nilpotent maximal ideal).** Let $(A, \mathfrak{m})$ be a Noetherian local ring with $\mathfrak{m}^N = 0$ for some $N$. Then each descending chain of ideals $J_1 \supseteq J_2 \supseteq \cdots$ of $A$ is eventually constant.

*Proof.* Put $k = A/\mathfrak{m}$. For an ideal $J$ and $0 \le i < N$, the quotient $(J \cap \mathfrak{m}^i)/(J \cap \mathfrak{m}^{i+1})$ is killed by $\mathfrak{m}$, so it is a $k$-vector space. It embeds into $\mathfrak{m}^i/\mathfrak{m}^{i+1}$. This space is finite dimensional, since the ideal $\mathfrak{m}^i$ is finitely generated (Section 1). Let $d(J)$ be the sum over $i$ of the dimensions of these quotients.

Let $J' \subseteq J$ with $d(J') = d(J)$. Each summand of $d(J')$ is at most the one of $d(J)$, since $(J' \cap \mathfrak{m}^i)/(J' \cap \mathfrak{m}^{i+1})$ maps injectively into $(J \cap \mathfrak{m}^i)/(J \cap \mathfrak{m}^{i+1})$. So the summands agree. Show $J' \cap \mathfrak{m}^i = J \cap \mathfrak{m}^i$ by descending induction on $i$. For $i = N$ both are $0$. If it holds for $i + 1$, then $J' \cap \mathfrak{m}^i \subseteq J \cap \mathfrak{m}^i$ have the same subspace $J \cap \mathfrak{m}^{i+1}$ and quotients of the same finite dimension, so they are equal. For $i = 0$ this gives $J' = J$.

So $d$ strictly decreases along a strict inclusion. It is a natural number, so a descending chain has only finitely many strict steps. $\square$

**Theorem (Krull's principal ideal theorem).** Let $R$ be a Noetherian ring, $x \in R$, and $\mathfrak{p}$ a minimal prime over $(x)$. Then $\operatorname{ht} \mathfrak{p} \le 1$.

*Proof.* The idea: for a prime $\mathfrak{q} \subsetneq \mathfrak{p}$, the chain of symbolic powers of $\mathfrak{q}$ stops modulo $x$. Nakayama's lemma then makes a power of $\mathfrak{q} R_{\mathfrak{q}}$ zero, so $\mathfrak{q}$ is minimal.

Step 1: reduce to a local ring. The primes of $R_{\mathfrak{p}}$ correspond to the primes of $R$ inside $\mathfrak{p}$, by an inclusion preserving bijection (Chapter 2, Section 2). So chains of primes that end at $\mathfrak{p}$ correspond to chains that end at $\mathfrak{p} R_{\mathfrak{p}}$, and $\operatorname{ht} \mathfrak{p} = \operatorname{ht} \mathfrak{p} R_{\mathfrak{p}}$. A prime of $R_{\mathfrak{p}}$ that contains $x/1$ contracts to a prime inside $\mathfrak{p}$ that contains $x$, so it contracts to $\mathfrak{p}$ by minimality. The ring $R_{\mathfrak{p}}$ is Noetherian (Section 1). So replace $R$ by $R_{\mathfrak{p}}$. Now $R$ is a Noetherian local ring with maximal ideal $\mathfrak{p}$, and $\mathfrak{p}$ is the only prime that contains $x$.

Step 2: the ring $A = R/(x)$. It is Noetherian and local, and its only prime is $\mathfrak{m} = \mathfrak{p}/(x)$. By Chapter 1, Section 2, the nilradical of $A$ is the intersection of its primes, so it is $\mathfrak{m}$. Let $y_1, \dots, y_k$ generate $\mathfrak{m}$, with $y_i^e = 0$ for all $i$. A product of $k e$ elements of $\mathfrak{m}$ is a sum of multiples of monomials $y_1^{c_1} \cdots y_k^{c_k}$ with $\sum c_i = k e$, so some $c_i \ge e$ and the monomial is $0$. So $\mathfrak{m}^{k e} = 0$, and the previous lemma applies to $A$.

Step 3: symbolic powers. Let $\mathfrak{q} \subsetneq \mathfrak{p}$ be prime. For $n \ge 1$ put
$$\mathfrak{q}^{(n)} = \{ r \in R : s r \in \mathfrak{q}^n \text{ for some } s \notin \mathfrak{q} \}.$$
By the theorem on extended ideals of Chapter 2, Section 2, $\mathfrak{q}^{(n)}$ is the contraction of $\mathfrak{q}^n R_{\mathfrak{q}}$, so it is an ideal. It contains $\mathfrak{q}^n$, and $\mathfrak{q}^{(n+1)} \subseteq \mathfrak{q}^{(n)}$. The images of $\mathfrak{q}^{(n)} + (x)$ form a descending chain of ideals of $A$. By Step 2 there is $n$ with $\mathfrak{q}^{(n)} + (x) = \mathfrak{q}^{(n+1)} + (x)$.

Step 4: $\mathfrak{q}^{(n)} = \mathfrak{q}^{(n+1)} + x \mathfrak{q}^{(n)}$. Let $r \in \mathfrak{q}^{(n)}$. Write $r = y + a x$ with $y \in \mathfrak{q}^{(n+1)}$ and $a \in R$. Then $a x = r - y \in \mathfrak{q}^{(n)}$, so $s a x \in \mathfrak{q}^n$ for some $s \notin \mathfrak{q}$. Here $x \notin \mathfrak{q}$, since $\mathfrak{p}$ is the only prime that contains $x$. So $s x \notin \mathfrak{q}$, and $a \in \mathfrak{q}^{(n)}$. This proves the inclusion $\subseteq$. The other inclusion is clear.

Step 5: $\mathfrak{q}^{(n)} = \mathfrak{q}^{(n+1)}$. The module $M = \mathfrak{q}^{(n)}/\mathfrak{q}^{(n+1)}$ is finitely generated, since $R$ is Noetherian. By Step 4, $M = x M \subseteq \mathfrak{p} M$. Nakayama's lemma gives $M = 0$.

Step 6: $\mathfrak{q}$ is a minimal prime. Extend Step 5 to $R_{\mathfrak{q}}$. Since $\mathfrak{q}^n \subseteq \mathfrak{q}^{(n)}$ and each $r \in \mathfrak{q}^{(n)}$ satisfies $r/1 = (s r)/s \in \mathfrak{q}^n R_{\mathfrak{q}}$, the extension of $\mathfrak{q}^{(n)}$ is $\mathfrak{q}^n R_{\mathfrak{q}} = (\mathfrak{q} R_{\mathfrak{q}})^n$. So $(\mathfrak{q} R_{\mathfrak{q}})^n = (\mathfrak{q} R_{\mathfrak{q}})^{n+1}$. The ring $R_{\mathfrak{q}}$ is local with maximal ideal $\mathfrak{q} R_{\mathfrak{q}}$, and $(\mathfrak{q} R_{\mathfrak{q}})^n$ is finitely generated. Nakayama's lemma gives $(\mathfrak{q} R_{\mathfrak{q}})^n = 0$. Each prime of $R_{\mathfrak{q}}$ contains $0 = (\mathfrak{q} R_{\mathfrak{q}})^n$, so it contains $\mathfrak{q} R_{\mathfrak{q}}$, and it is equal to it. By the correspondence of Chapter 2, Section 2, no prime of $R$ lies strictly inside $\mathfrak{q}$.

Step 7: conclusion. Let $\mathfrak{p}_0 \subsetneq \dots \subsetneq \mathfrak{p}_m = \mathfrak{p}$ be a chain of primes. If $m \ge 2$, then $\mathfrak{p}_1 \subsetneq \mathfrak{p}$ and $\mathfrak{p}_0 \subsetneq \mathfrak{p}_1$, which contradicts Step 6 for $\mathfrak{q} = \mathfrak{p}_1$. So $m \le 1$ and $\operatorname{ht} \mathfrak{p} \le 1$. $\square$

::: mathlib
`Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes` · `Mathlib.RingTheory.Ideal.KrullsHeightTheorem`

For `[IsNoetherianRing R]` and an ideal `I` with `[Submodule.IsPrincipal I]`, each `p ∈ I.minimalPrimes` has `p.height ≤ 1`, in `ℕ∞`. The library proof also reduces to the local case and uses that `R ⧸ I` is Artinian. Krull's height theorem, the bound by the number of generators, is `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`.

<?decl Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes?>
:::

### Examples

**Example (Primes of $\mathbb{Z}[i]$ over $5$).** The ring $\mathbb{Z}[i]$ is integral over $\mathbb{Z}$: the element $a + b i$ is a root of $X^2 - 2 a X + a^2 + b^2$. It is a domain, and $\mathbb{Z} \to \mathbb{Z}[i]$ is injective. So lying over gives a prime $Q$ with $Q \cap \mathbb{Z} = (5)$. Since $5 = (2 + i)(2 - i)$, the ideal $Q = (2 + i)$ contains $5$. The quotient $\mathbb{Z}[i]/(2 + i)$ has $5$ elements, since $i \equiv -2$ and $5 \equiv 0$. So it is the field $\mathbb{Z}/5$ and $Q$ is prime. Its contraction is a prime of $\mathbb{Z}$ that contains $5$, so it is $(5)$.

**Counterexample (The kernel condition).** Let $S = \mathbb{Z}/2$ as a $\mathbb{Z}$-algebra. It is integral over $\mathbb{Z}$, since $\mathbb{Z} \to S$ is surjective. The only prime of $S$ is $0$, and it contracts to $(2)$. So no prime of $S$ lies over $(3)$. Here $\ker(\mathbb{Z} \to S) = (2) \not\subseteq (3)$.

**Example (Localizations have going down).** Let $T \subseteq R$ be multiplicative and $S = T^{-1} R$. Let $Q$ be a prime of $S$ and $\mathfrak{p} \subsetneq Q \cap R$. Then $\mathfrak{p} \cap T \subseteq Q \cap R \cap T = \emptyset$, so $P = T^{-1} \mathfrak{p}$ is a prime of $S$ with $P \cap R = \mathfrak{p}$ (Chapter 2, Section 2), and $P \subseteq Q$ since $\mathfrak{p} \subseteq Q \cap R$. So $S$ has going down over $R$, and $\operatorname{Spec} S \to \operatorname{Spec} R$ is generalizing.

**Counterexample (An integral algebra without going down).** Let $k$ be a field, $R = k[X]$ and $S = k[X] \times k$, with $f \mapsto (f, f(0))$. Each element $(g, c)$ of $S$ is integral over $R$: it is a root of $(T - g)(T - c)$, where the polynomial $g$ and the constant $c$ act on $S$ through the map $R \to S$. The primes of a product $A \times B$ are $P \times B$ and $A \times P'$ for primes $P$ of $A$ and $P'$ of $B$. Take $Q = k[X] \times 0$. Then $Q \cap R = \{ f : f(0) = 0 \} = (X)$. The prime $0 \subsetneq (X)$ needs a prime $P \subseteq Q$ over it. But $P \times k \not\subseteq Q$, so the only prime inside $Q$ is $Q$, and going down fails. In the language of the theorem on generalizing maps, the point $Q$ of $\operatorname{Spec} S$ has no generalization over the point $0$ of $\operatorname{Spec} R$.

**Example (Height one in $k[X, Y]$).** In $R = k[X, Y]$, the minimal primes over $(X Y)$ are $(X)$ and $(Y)$. Both are prime, since $R/(X) \cong k[Y]$ is a domain. The principal ideal theorem gives $\operatorname{ht}(X) \le 1$, and the chain $0 \subsetneq (X)$ gives $\operatorname{ht}(X) = 1$. The prime $(X, Y)$ also contains $(X Y)$, but it is not minimal over it. Its height is at least $2$, by the chain $0 \subsetneq (X) \subsetneq (X, Y)$. So the theorem needs minimality.

### The library around it

The theorems of lying over sit in `Mathlib.RingTheory.Ideal.GoingUp`, with the table of Section 4. Exercise 3 derives going up, the instance `Algebra.HasGoingUp.of_isIntegral` of Section 4. The instance `Algebra.HasGoingDown.of_flat` gives going down for a flat algebra. Its proof uses the local criterion of this section and the fact that a faithfully flat local map is surjective on spectra, which a later volume proves.

### Exercises

1. (A) Let $R \subseteq S$ be an integral extension of domains. Show that $S$ is a field if and only if $R$ is a field. Hint: for the converse of the lemma on fields, take $s \ne 0$ and an equation of least degree.
2. (A) Let $S = \mathbb{Z}[\sqrt{2}]$. Check the hypotheses of lying over for a domain over $\mathbb{Z}$ and $\mathfrak{p} = (7)$, and find a prime of $S$ over $(7)$. Hint: $7 = (3 + \sqrt{2})(3 - \sqrt{2})$.
3. (A) Use the theorem on lying over above a given prime to prove going up: for primes $\mathfrak{p} \subseteq \mathfrak{q}$ of $R$ and a prime $P$ of $S$ over $\mathfrak{p}$, there is a prime $Q \supseteq P$ over $\mathfrak{q}$, when $S$ is integral over $R$.
4. (B) Use the theorem on going down and generalizing maps to show that $\operatorname{Spec} \mathbb{Z}[X] \to \operatorname{Spec} \mathbb{Z}$ is generalizing. Hint: the only primes inside $(p)$ are $0$ and $(p)$, and the prime $0$ of $\mathbb{Z}[X]$ lies over $0$.
5. (B) Let $S = T^{-1} R$ and $P$ a prime of $S$ with $\mathfrak{q} = P \cap R$. Show that $R_{\mathfrak{q}} \to S_P$ is an isomorphism, and deduce going down for $S$ from the local criterion.
6. (B) Let $R$ be a Noetherian domain and $x$ a nonzero nonunit. Show that each minimal prime over $(x)$ has height exactly $1$.
7. (C) Let $R$ be a Noetherian domain in which each prime of height $1$ is principal. Show that each nonzero nonunit $x$ lies in a principal prime ideal. Hint: take a minimal prime over $(x)$ and use the principal ideal theorem.

### Notes and history

The theorems of lying over, going up and going down are the theorems of Cohen and Seidenberg. The principal ideal theorem is due to Krull. The proof with symbolic powers is the one in Atiyah and Macdonald, Chapter 11, and in Matsumura, Commutative Ring Theory, Theorem 13.5.

### Reference

<?reference?>
