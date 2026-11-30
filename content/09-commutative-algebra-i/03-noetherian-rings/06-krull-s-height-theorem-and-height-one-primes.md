---
title: Krull's height theorem and height one primes
kind: theory
modules:
  - Mathlib.RingTheory.Ideal.Over
  - Mathlib.RingTheory.Ideal.HasGoingUp
  - Mathlib.RingTheory.Ideal.GoingDown
  - Mathlib.RingTheory.Ideal.KrullsHeightTheorem
  - Mathlib.RingTheory.Ideal.UFD
explains:
  E3: [Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes, UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
  E2: [Ideal.LiesOver, Algebra.HasGoingUp.of_isIntegral, Algebra.HasGoingUp.iff_specializingMap_primeSpectrumComap, Algebra.HasGoingDown.of_flat, Ideal.height_le_spanRank_toENat, Ideal.height_le_iff_exists_minimalPrimes, UniqueFactorizationMonoid.iff_localizationAway_of_prime]
  E1: auto
lower:
  Ideal.LiesOver: "the language of the theorems of lying over: a class that records the equation Ideal.under R P = p, used by Ideal.exists_ideal_ge_liesOver_of_le"
  Algebra.HasGoingUp.of_isIntegral: "a direct consequence of the E3 theorem Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime of Section 5"
  Algebra.HasGoingUp.iff_specializingMap_primeSpectrumComap: "the mirror image for going up of the E3 theorem Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap of Section 5"
  Algebra.HasGoingDown.of_flat: "its proof needs that a faithfully flat local map is surjective on spectra, which belongs to the flatness theory of a later volume; the local criterion Algebra.HasGoingDown.of_comap_localRingHom_surjective is treated in Section 5"
  Ideal.height_le_spanRank_toENat: "the form of the E3 theorem Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes for the height of an ideal"
  Ideal.height_le_iff_exists_minimalPrimes: "the converse of Krull's height theorem Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes, proved by prime avoidance"
  UniqueFactorizationMonoid.iff_localizationAway_of_prime: "a reduction step that follows from the E3 criterion UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one"
families: []
requires: [V06.C02, V06.C06, V09.C01, V09.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Krull's height theorem and height one primes

### Overview

Section 5 proves Krull's principal ideal theorem: in a Noetherian ring, a prime that is minimal over a principal ideal has height at most $1$. This section proves the general form, Krull's height theorem: a prime that is minimal over an ideal with $n$ generators has height at most $n$. So each prime of a Noetherian ring has finite height. The proof is an induction on $n$, and the principal ideal theorem is the step.

The second main result uses the principal ideal theorem in a different way. A Noetherian domain is a unique factorization domain if and only if each prime of height $1$ is principal. In this form unique factorization becomes a property of the primes of the ring, and the property can be checked on a localization.

The section starts with the language of Section 4 for primes in an algebra $R \to S$: the relation of lying over and the classes for going up and going down. These are the supporting results of Sections 4 and 5, with short proofs.

In this section all rings are commutative. The height $\operatorname{ht} \mathfrak{p}$ of a prime is the supremum of the lengths of chains of primes that end at $\mathfrak{p}$, and the height of an ideal $I \ne R$ is the infimum of the heights of the minimal primes over $I$ (Section 4).

### Definitions

**Definition (Lying over).** Let $S$ be an $R$-algebra, $P$ an ideal of $S$ and $\mathfrak{p}$ an ideal of $R$. Then $P$ lies over $\mathfrak{p}$ if $P \cap R = \mathfrak{p}$, where $P \cap R$ is the inverse image of $P$ under $R \to S$.

The theorems of lying over, going up and going down of Sections 4 and 5 are statements about this relation.

::: mathlib
`Ideal.LiesOver` · `Mathlib.RingTheory.Ideal.Over`

A class with one field, the equation `p = Ideal.under A P`. The order of the arguments is `Ideal.LiesOver P p`, with the ideal of the big ring first. Because it is a class, the library finds it by instance search, and `Ideal.liesOver_iff` and `Ideal.over_def` convert it to the equation.

<?decl Ideal.LiesOver?>
:::

**Definition (Going up and going down).** An $R$-algebra $S$ has going up if for primes $\mathfrak{p} \subseteq \mathfrak{q}$ of $R$ and each prime $P$ of $S$ over $\mathfrak{p}$ there is a prime $Q \supseteq P$ of $S$ over $\mathfrak{q}$. It has going down if for primes $\mathfrak{p} \subseteq \mathfrak{q}$ of $R$ and each prime $Q$ of $S$ over $\mathfrak{q}$ there is a prime $P \subseteq Q$ of $S$ over $\mathfrak{p}$.

These are the classes `Algebra.HasGoingUp` and `Algebra.HasGoingDown` of Section 4.

### Theorems and proofs

#### Going up and going down

**Proposition (Integral algebras have going up).** If $S$ is integral over $R$, then $S$ has going up over $R$.

*Proof.* Let $\mathfrak{p} \subseteq \mathfrak{q}$ be primes of $R$ and $P$ a prime of $S$ over $\mathfrak{p}$. Then $P \cap R = \mathfrak{p} \subseteq \mathfrak{q}$. The theorem on lying over above a given prime (Section 5) gives a prime $Q \supseteq P$ with $Q \cap R = \mathfrak{q}$. $\square$

**Proposition (Going up and specializations).** An $R$-algebra $S$ has going up if and only if the map $\varphi^* : \operatorname{Spec} S \to \operatorname{Spec} R$, $Q \mapsto Q \cap R$, lifts specializations: if $\varphi^*(P)$ specializes to $\mathfrak{q}$, then $P$ specializes to some $Q$ with $\varphi^*(Q) = \mathfrak{q}$.

*Proof.* In a prime spectrum the closure of the point $\mathfrak{p}$ is the set $V(\mathfrak{p})$ of primes that contain $\mathfrak{p}$. So $\mathfrak{p}$ specializes to $\mathfrak{q}$ exactly when $\mathfrak{p} \subseteq \mathfrak{q}$. With this translation, the condition on $\varphi^*$ says: for a prime $P$ of $S$ and a prime $\mathfrak{q} \supseteq P \cap R$ there is a prime $Q \supseteq P$ with $Q \cap R = \mathfrak{q}$. This is going up with $\mathfrak{p} = P \cap R$. $\square$

This is the mirror image of the theorem on going down and generalizing maps of Section 5.

**Proposition (Flat algebras have going down).** If $S$ is flat over $R$, then $S$ has going down over $R$.

*Proof idea.* By the local criterion of Section 5, it suffices that for each prime $P$ of $S$ with $\mathfrak{q} = P \cap R$, the map $\operatorname{Spec} S_P \to \operatorname{Spec} R_{\mathfrak{q}}$ is surjective. The map $R_{\mathfrak{q}} \to S_P$ is a flat local homomorphism of local rings, so it is faithfully flat. A faithfully flat map is surjective on spectra. The flatness theory of a later volume proves these two facts. $\square$

::: mathlib
`Algebra.HasGoingUp.of_isIntegral` · `Mathlib.RingTheory.Ideal.HasGoingUp`

An instance for `[Algebra.IsIntegral R S]`. The topological form is `Algebra.HasGoingUp.iff_specializingMap_primeSpectrumComap`, with `SpecializingMap (PrimeSpectrum.comap (algebraMap R S))`. The instance for flat algebras is `Algebra.HasGoingDown.of_flat`, for `[Module.Flat R S]`.

<?decl Algebra.HasGoingUp.of_isIntegral?>
:::

#### Krull's height theorem

**Theorem (Krull's height theorem).** Let $R$ be a Noetherian ring and $I = (x_1, \dots, x_n)$ an ideal generated by $n$ elements. If $\mathfrak{p}$ is a minimal prime over $I$, then $\operatorname{ht} \mathfrak{p} \le n$.

*Proof.* The idea: take a prime $\mathfrak{q}$ just below $\mathfrak{p}$. Replace $n - 1$ of the generators by elements of $\mathfrak{q}$, and use the principal ideal theorem for the last generator. Then $\mathfrak{q}$ is minimal over an ideal with $n - 1$ generators, and induction applies.

The proof is by induction on $n$. For $n = 0$, $I = 0$ and $\mathfrak{p}$ is a minimal prime of $R$, so $\operatorname{ht} \mathfrak{p} = 0$. Let $n \ge 1$.

Step 1: reduce to a local ring. As in Step 1 of the proof of the principal ideal theorem (Section 5), $\operatorname{ht} \mathfrak{p} = \operatorname{ht} \mathfrak{p} R_{\mathfrak{p}}$, the ring $R_{\mathfrak{p}}$ is Noetherian, and $\mathfrak{p} R_{\mathfrak{p}}$ is the only prime of $R_{\mathfrak{p}}$ that contains the elements $x_i/1$. So assume that $R$ is local with maximal ideal $\mathfrak{p}$, and that $\mathfrak{p}$ is the only prime that contains $I$.

Step 2: a reduction to primes just below $\mathfrak{p}$. Call a prime $\mathfrak{q} \subsetneq \mathfrak{p}$ adjacent if no prime lies strictly between $\mathfrak{q}$ and $\mathfrak{p}$. Assume $\operatorname{ht} \mathfrak{q} \le n - 1$ for each adjacent $\mathfrak{q}$. Let $\mathfrak{p}_0 \subsetneq \dots \subsetneq \mathfrak{p}_m = \mathfrak{p}$ be a chain with $m \ge 1$. The primes $\mathfrak{q}'$ with $\mathfrak{p}_{m-1} \subseteq \mathfrak{q}' \subsetneq \mathfrak{p}$ form a nonempty set. By the maximal condition (Section 1) it has a maximal element $\mathfrak{q}$, and $\mathfrak{q}$ is adjacent. The chain $\mathfrak{p}_0 \subsetneq \dots \subsetneq \mathfrak{p}_{m-1}$ ends inside $\mathfrak{q}$, so $m - 1 \le \operatorname{ht} \mathfrak{q} \le n - 1$. Thus $m \le n$ and $\operatorname{ht} \mathfrak{p} \le n$.

Step 3: new generators. Let $\mathfrak{q}$ be adjacent. Since $\mathfrak{p}$ is the only prime that contains $I$, the ideal $I$ is not inside $\mathfrak{q}$. Renumber so that $x_n \notin \mathfrak{q}$. A prime that contains $\mathfrak{q} + (x_n)$ strictly contains $\mathfrak{q}$, and it lies inside the maximal ideal $\mathfrak{p}$. Since $\mathfrak{q}$ is adjacent, it is $\mathfrak{p}$. The radical of an ideal is the intersection of the primes that contain it (Chapter 1, Section 2), so $r(\mathfrak{q} + (x_n)) = \mathfrak{p}$. Hence there are $t \ge 1$, $y_i \in \mathfrak{q}$ and $a_i \in R$ with
$$x_i^t = y_i + a_i x_n \qquad (1 \le i \le n - 1).$$

Step 4: the principal ideal theorem modulo $J$. Put $J = (y_1, \dots, y_{n-1})$, so $J \subseteq \mathfrak{q}$. A prime that contains $J + (x_n)$ contains each $x_i^t$, so it contains $I$, and it is $\mathfrak{p}$. The primes of $R/J$ correspond to the primes of $R$ that contain $J$, and the correspondence preserves inclusion. So $\mathfrak{p}/J$ is the only prime of $R/J$ over the principal ideal generated by the image of $x_n$. The ring $R/J$ is Noetherian, and the principal ideal theorem gives $\operatorname{ht}(\mathfrak{p}/J) \le 1$.

Step 5: $\mathfrak{q}$ is minimal over $J$. Let $\mathfrak{q}'$ be a prime with $J \subseteq \mathfrak{q}' \subsetneq \mathfrak{q}$. Then $\mathfrak{q}'/J \subsetneq \mathfrak{q}/J \subsetneq \mathfrak{p}/J$ is a chain of length $2$ in $R/J$, which contradicts Step 4. So $\mathfrak{q}$ is a minimal prime over $J$, and $J$ has $n - 1$ generators. The induction hypothesis gives $\operatorname{ht} \mathfrak{q} \le n - 1$. Step 2 completes the proof. $\square$

Each prime ideal $\mathfrak{p}$ of a Noetherian ring is finitely generated, and it is minimal over itself. So the theorem gives: each prime of a Noetherian ring has finite height. The theorem bounds the height of an ideal too.

**Corollary (Height of an ideal).** Let $R$ be Noetherian and $I \ne R$ an ideal generated by $n$ elements. Then $\operatorname{ht} I \le n$.

*Proof.* The ideal $I$ lies in a prime, so it has a minimal prime $\mathfrak{p}$ over it (Chapter 1). Then $\operatorname{ht} I \le \operatorname{ht} \mathfrak{p} \le n$ by the definition of $\operatorname{ht} I$ and the theorem. $\square$

::: mathlib
`Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes` · `Mathlib.RingTheory.Ideal.KrullsHeightTheorem`

For `[IsNoetherianRing R]` and `p ∈ I.minimalPrimes` it gives `p.height ≤ Cardinal.toENat (Submodule.spanRank I)`. The number of generators is the cardinal `Submodule.spanRank I`, the least cardinality of a generating set, and `Cardinal.toENat` sends an infinite cardinal to `⊤`, so no finiteness hypothesis on `I` is needed. The form for a `Finset` of generators is `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`, and the corollary is `Ideal.height_le_spanRank_toENat`.

<?decl Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes?>
:::

The bound is sharp in the following sense: every prime of height at most $n$ is minimal over an ideal with $n$ generators.

**Proposition (Converse of the height theorem).** Let $R$ be Noetherian, $\mathfrak{p}$ a prime and $n \in \mathbb{N}$. Then $\operatorname{ht} \mathfrak{p} \le n$ if and only if $\mathfrak{p}$ is a minimal prime over some ideal $I$ with at most $n$ generators.

*Proof idea.* The direction from right to left is the theorem. For the other direction let $h = \operatorname{ht} \mathfrak{p} \le n$. Choose $x_1, \dots, x_h \in \mathfrak{p}$ one by one, with $x_i$ outside each minimal prime of $(x_1, \dots, x_{i-1})$ of height $i - 1$. There are finitely many such primes (Section 3), none of them contains $\mathfrak{p}$, and prime avoidance (Chapter 1, Section 3) gives $x_i$. By induction each minimal prime of $(x_1, \dots, x_i)$ inside $\mathfrak{p}$ has height at least $i$. For $i = h$ such a prime has height $h$, so it is $\mathfrak{p}$. $\square$

In the library this is `Ideal.height_le_iff_exists_minimalPrimes`, with `n : ℕ∞` and the condition `Submodule.spanRank I ≤ n`.

#### Height one primes and unique factorization

Recall that a unique factorization domain is a domain in which each nonzero nonunit is a product of irreducible elements and each irreducible element is prime (Volume 6, Chapter 6). A Noetherian domain has the first property (Section 1).

**Theorem (Height one criterion).** Let $R$ be a Noetherian domain. Then $R$ is a unique factorization domain if and only if each prime of $R$ of height $1$ is principal.

*Proof.* First assume that $R$ is a unique factorization domain. Let $\mathfrak{p}$ be a prime of height $1$. Then $\mathfrak{p} \ne 0$, since $0$ is a prime of height $0$. Take $a \ne 0$ in $\mathfrak{p}$. It is not a unit, so $a = \pi_1 \cdots \pi_k$ with prime elements $\pi_j$. The prime ideal $\mathfrak{p}$ contains some $\pi = \pi_j$. The ideal $(\pi)$ is prime and nonzero, so $0 \subsetneq (\pi) \subseteq \mathfrak{p}$. If $(\pi) \ne \mathfrak{p}$, then $0 \subsetneq (\pi) \subsetneq \mathfrak{p}$ is a chain of length $2$, and $\operatorname{ht} \mathfrak{p} \ge 2$. So $\mathfrak{p} = (\pi)$ is principal.

Now assume that each prime of height $1$ is principal. Each nonzero nonunit is a product of irreducible elements, since $R$ is a Noetherian domain. It remains to show that each irreducible $x$ is prime. The ideal $(x)$ is not $R$, so it has a minimal prime $\mathfrak{q}$ over it. The principal ideal theorem (Section 5) gives $\operatorname{ht} \mathfrak{q} \le 1$. Also $\mathfrak{q} \ne 0$, since $x \ne 0$, and $0$ is prime, so $0 \subsetneq \mathfrak{q}$ and $\operatorname{ht} \mathfrak{q} = 1$. By hypothesis $\mathfrak{q} = (\pi)$, and $\pi$ is a prime element, since $\mathfrak{q}$ is a nonzero prime ideal. From $x \in \mathfrak{q}$ follows $x = \pi u$ for some $u \in R$. The element $\pi$ is not a unit, and $x$ is irreducible, so $u$ is a unit. So $x$ is an associate of the prime $\pi$, and $x$ is prime. $\square$

The Noetherian hypothesis is used twice: for the existence of factorizations, and for the principal ideal theorem.

::: mathlib
`UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one` · `Mathlib.RingTheory.Ideal.UFD`

For `[IsDomain R]` and `[IsNoetherianRing R]`, `UniqueFactorizationMonoid R` holds if and only if `∀ (p : Ideal R) [p.IsPrime], p.height = 1 → Submodule.IsPrincipal p`. A related criterion for all domains is `UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime`: each nonzero prime contains a prime element.

<?decl UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one?>
:::

The criterion makes unique factorization a property that can be tested after the inversion of a prime element.

**Proposition (Localization at a prime element).** Let $R$ be a Noetherian domain and $x \in R$ a prime element. Then $R$ is a unique factorization domain if and only if $R[1/x]$ is one.

*Proof.* First let $R$ have unique factorization. The image of a prime element of $R$ in $R[1/x]$ is a unit or a prime. A nonzero element $a/x^k$ of $R[1/x]$ is a unit times the images of the prime factors of $a$, so $R[1/x]$ has unique factorization. Now assume that $R[1/x]$ has unique factorization. By the theorem, it suffices to show that a prime $\mathfrak{p}$ of $R$ of height $1$ is principal. If $x \in \mathfrak{p}$, then $0 \subsetneq (x) \subseteq \mathfrak{p}$ and $(x)$ is prime, so $\mathfrak{p} = (x)$ as in the proof of the theorem. If $x \notin \mathfrak{p}$, then $\mathfrak{p} R[1/x]$ is a prime of height $1$ (Chapter 2, Section 2), so it is principal. It has a generator $a/1$ with $a \in \mathfrak{p}$. Write $a = x^m b$ with $x \nmid b$; this is possible since the chain $(a) \subseteq (a/x) \subseteq \cdots$ of principal ideals stops. Then $b \in \mathfrak{p}$, since $x \notin \mathfrak{p}$. For $c \in \mathfrak{p}$ there are $d \in R$ and $k$ with $x^k c = b d$. Since $x$ is prime and $x \nmid b$, $x^k$ divides $d$, so $c \in (b)$. Thus $\mathfrak{p} = (b)$. $\square$

In the library this is `UniqueFactorizationMonoid.iff_localizationAway_of_prime`, with `Localization.Away x` for $R[1/x]$.

### Examples

**Example (The height of $(X_1, \dots, X_n)$).** Let $k$ be a field and $R = k[X_1, \dots, X_n]$, a Noetherian ring by the Hilbert basis theorem (Section 2). The ideal $\mathfrak{p}_i = (X_1, \dots, X_i)$ is prime, since $R/\mathfrak{p}_i \cong k[X_{i+1}, \dots, X_n]$ is a domain. The chain $0 = \mathfrak{p}_0 \subsetneq \mathfrak{p}_1 \subsetneq \dots \subsetneq \mathfrak{p}_n$ has length $n$, so $\operatorname{ht} \mathfrak{p}_n \ge n$. The prime $\mathfrak{p}_n$ is minimal over itself, and it has $n$ generators, so Krull's height theorem gives $\operatorname{ht} \mathfrak{p}_n \le n$. So $\operatorname{ht} \mathfrak{p}_n = n$, and the bound of the theorem is attained.

**Example (A Noetherian domain without unique factorization).** Let $R = \mathbb{Z}[\sqrt{-5}]$ and $N(a + b \sqrt{-5}) = a^2 + 5 b^2$, a multiplicative norm. Let $\mathfrak{p} = (2, 1 + \sqrt{-5})$. In $R/\mathfrak{p}$, $\sqrt{-5} \equiv -1$ and $2 \equiv 0$, so $R/\mathfrak{p}$ is $\mathbb{Z}/2$ and $\mathfrak{p}$ is maximal. Let $\mathfrak{q}$ be a nonzero prime with $\mathfrak{q} \subseteq \mathfrak{p}$. For $\alpha \ne 0$ in $\mathfrak{q}$, the integer $N(\alpha) = \alpha \bar\alpha$ is a nonzero element of $\mathfrak{q} \cap \mathbb{Z}$. So $\mathfrak{q}$ contains a prime number $\ell$. Then $R/\mathfrak{q}$ is a quotient of $R/\ell R$, which has $\ell^2$ elements. A finite domain is a field, so $\mathfrak{q}$ is maximal and $\mathfrak{q} = \mathfrak{p}$. Thus $\operatorname{ht} \mathfrak{p} = 1$. If $\mathfrak{p} = (\alpha)$, then $N(\alpha)$ divides $N(2) = 4$ and $N(1 + \sqrt{-5}) = 6$, so $N(\alpha) \in \{1, 2\}$. The equation $a^2 + 5 b^2 = 2$ has no integer solution, and $N(\alpha) = 1$ makes $\alpha$ a unit. Both are impossible. So $\mathfrak{p}$ is a prime of height $1$ that is not principal, and by the criterion $R$ is not a unique factorization domain. This agrees with $2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$.

**Counterexample (Going down without going up).** Let $S = \mathbb{Q}$ as a $\mathbb{Z}$-algebra. It is flat, since it is a localization of $\mathbb{Z}$, so it has going down. The only prime of $\mathbb{Q}$ is $0$, and it lies over $0$. For a prime number $p$, $0 \subseteq (p)$, but no prime of $\mathbb{Q}$ lies over $(p)$. So going up fails. In the language of the proposition on specializations, the point $0$ of $\operatorname{Spec} \mathbb{Z}$ specializes to $(p)$, but this does not lift. Here $\mathbb{Q}$ is not integral over $\mathbb{Z}$.

### The library around it

- `Ideal.LiesOver`: the class `Ideal.LiesOver P p`, which says `p = Ideal.under A P`.
- `Algebra.HasGoingUp.of_isIntegral`: an integral algebra has going up.
- `Algebra.HasGoingUp.iff_specializingMap_primeSpectrumComap`: going up holds if and only if `PrimeSpectrum.comap (algebraMap R S)` is a `SpecializingMap`.
- `Algebra.HasGoingDown.of_flat`: a flat algebra has going down.
- `Ideal.height_le_spanRank_toENat`: for `I ≠ ⊤` in a Noetherian ring, `I.height ≤ Cardinal.toENat (Submodule.spanRank I)`. The form with the finite number `Submodule.spanFinrank I` is `Ideal.height_le_spanFinrank`.
- `Ideal.height_le_iff_exists_minimalPrimes`: for a prime `p` and `n : ℕ∞`, `p.height ≤ n` if and only if `p ∈ I.minimalPrimes` for an ideal `I` with `Submodule.spanRank I ≤ n`.
- `UniqueFactorizationMonoid.iff_localizationAway_of_prime`: for a prime `x` of a Noetherian domain, `UniqueFactorizationMonoid R` is equivalent to `UniqueFactorizationMonoid (Localization.Away x)`.

The lemmas `Ideal.exists_ideal_ge_liesOver_of_le` and `Ideal.exists_ideal_le_liesOver_of_le` give the conclusions of going up and going down from the classes. A common error: `Submodule.spanRank` is a cardinal, so a bound in `ℕ∞` needs `Cardinal.toENat`.

### Exercises

1. (A) Let $(R, \mathfrak{m})$ be a Noetherian local ring with $\mathfrak{m}$ generated by $d$ elements. Show that each prime of $R$ has height at most $d$, so the Krull dimension of $R$ is at most $d$.
2. (A) Let $R$ be a Noetherian domain and $x$ a prime element. Show that $\operatorname{ht}(x) = 1$.
3. (A) Use the counterexample above to show that $\mathbb{Z} \to \mathbb{Q}$ is not integral, with the proposition on integral algebras and no computation.
4. (B) Let $R$ be a Noetherian domain in which each prime of height $1$ is principal. Show directly that each nonzero prime of $R$ contains a prime element. Hint: a minimal prime over $(a)$ for $a \ne 0$ in the prime.
5. (B) Show that the prime $(3, 1 + \sqrt{-5})$ of $\mathbb{Z}[\sqrt{-5}]$ has height $1$ and is not principal.
6. (B) Let $R = k[X, Y, Z]$ and $\mathfrak{p}$ a minimal prime over $(X Y, Z)$. Show that $\operatorname{ht} \mathfrak{p} \le 2$, find the minimal primes over $(X Y, Z)$, and show that their heights are $2$.
7. (C) Show that a Noetherian ring has no infinite strictly descending chain of prime ideals. Hint: Krull's height theorem for the first prime of the chain.

### Notes and history

The height theorem and the principal ideal theorem carry the name of Krull. The proof by induction with the principal ideal theorem is the one in Matsumura, Commutative Ring Theory, Theorem 13.5, and the criterion for unique factorization is Theorem 20.1 there. The proposition on localization at a prime element is a special case of a criterion of Nagata, which allows a multiplicative set generated by primes.

### Reference

<?reference?>
