---
title: Unramified algebras in detail
kind: theory
modules:
  - Mathlib.RingTheory.Unramified.Locus
  - Mathlib.RingTheory.Unramified.Field
  - Mathlib.RingTheory.Unramified.LocalRing
  - Mathlib.RingTheory.Unramified.Finite
  - Mathlib.RingTheory.Unramified.Pi
  - Mathlib.RingTheory.TotallySplit
explains:
  E2: [Algebra.IsUnramifiedAt, Algebra.IsUnramifiedIn, Algebra.basicOpen_subset_unramifiedLocus_iff, Algebra.unramifiedLocus_eq_univ_iff, Algebra.isOpen_unramifiedLocus, Algebra.isUnramifiedAt_iff_map_eq, Algebra.FormallyUnramified.isReduced_of_field, Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing, Algebra.FormallyUnramified.pi_iff, Algebra.FormallyUnramified.finite_of_free, Algebra.FormallyUnramified.flat_of_restrictScalars, Localization.localRingHom_injective_of_primesOver_eq_singleton, Localization.localRingHom_surjective_of_primesOver_eq_singleton, Localization.exists_awayMap_bijective_of_residueField_surjective, Algebra.IsFiniteSplit.exists_tensorProduct_of_etale]
  E1: auto
lower:
  Algebra.IsUnramifiedAt: "the pointwise form of Algebra.FormallyUnramified, the membership predicate of Algebra.unramifiedLocus"
  Algebra.IsUnramifiedIn: "the API of Algebra.IsUnramifiedAt: the condition at all primes over a prime of the base"
  Algebra.basicOpen_subset_unramifiedLocus_iff: "the API of the definition Algebra.unramifiedLocus: it tests the locus on a basic open set"
  Algebra.unramifiedLocus_eq_univ_iff: "the case f = 1 of Algebra.basicOpen_subset_unramifiedLocus_iff"
  Algebra.isOpen_unramifiedLocus: "a consequence of Algebra.unramifiedLocus_eq_compl_support and the closedness of the support of a finitely generated module"
  Algebra.isUnramifiedAt_iff_map_eq: "the pointwise form of Algebra.FormallyUnramified.iff_map_maximalIdeal_eq"
  Algebra.FormallyUnramified.isReduced_of_field: "a consequence of Algebra.FormallyUnramified.iff_map_maximalIdeal_eq over a field: the local rings are fields"
  Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing: "the case of an algebraically closed field of Algebra.FormallyUnramified.iff_isSeparable"
  Algebra.FormallyUnramified.pi_iff: "the stability of Algebra.FormallyUnramified under finite products, a companion of Algebra.FormallySmooth.pi_iff"
  Algebra.FormallyUnramified.finite_of_free: "a consequence of the diagonal idempotent of Algebra.FormallyUnramified.iff_exists_tensorProduct"
  Algebra.FormallyUnramified.flat_of_restrictScalars: "a consequence of the section Algebra.FormallyUnramified.sec of the action map"
  Localization.localRingHom_injective_of_primesOver_eq_singleton: "a technical step for Localization.exists_awayMap_bijective_of_residueField_surjective"
  Localization.localRingHom_surjective_of_primesOver_eq_singleton: "a technical step for Localization.exists_awayMap_bijective_of_residueField_surjective, by Nakayama"
  Localization.exists_awayMap_bijective_of_residueField_surjective: "a technical step for the local structure of unramified and quasi-finite algebras, after Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq"
  Algebra.IsFiniteSplit.exists_tensorProduct_of_etale: "a splitting lemma for finite étale algebras, used in the Galois theory of CommAlgCat.FiniteEtale"
families: []
requires: [V10.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Unramified algebras in detail

### Overview

Section 2 defines unramified algebras: an $R$-algebra $A$ is formally unramified when $\Omega_{A/R} = 0$, and unramified when it is also of finite type. Section 9 lists the library around this notion. This section gives the proofs of the main facts of that list, in four groups.

1. The unramified locus: it is open, and it can be tested on basic open sets and at each prime by the residue field criterion.
2. Unramified algebras over a field: they are reduced, and their local rings are finite separable field extensions.
3. Products, freeness and flatness: a free unramified algebra is finite, and flatness over $R$ of a module passes to flatness over an unramified algebra.
4. Finite algebras with one prime over a given prime: an unramified point with the same residue field is an isomorphism near the base prime. A finite étale algebra splits after a finite étale base change.

The main tools are the localization of $\Omega$, Nakayama's lemma of Chapter 2, and the diagonal idempotent of Section 9.

### Definitions

Let $R$ be a ring and $A$ an $R$-algebra.

**Definition (Unramified at a prime).** Let $\mathfrak q$ be a prime of $A$. The algebra $A$ is unramified at $\mathfrak q$ if $A_{\mathfrak q}$ is formally unramified over $R$. A prime $\mathfrak p$ of $R$ is unramified in $A$ if $A$ is unramified at each prime $\mathfrak q$ of $A$ over $\mathfrak p$.

The first condition is the membership condition of the unramified locus of Section 9. The second is the condition of algebraic number theory: for a ring of integers $A$ of a number field and a prime number $p$, the prime $(p)$ is unramified in $A$ if and only if $p$ does not divide the discriminant.

::: mathlib
`Algebra.IsUnramifiedAt` · `Mathlib.RingTheory.Unramified.Locus`

`Algebra.IsUnramifiedAt R q` is `Algebra.FormallyUnramified R (Localization.AtPrime q)`, for a prime ideal `q` of `A`. The predicate `Algebra.IsUnramifiedIn A p` says that each prime of `A` that lies over `p` is unramified.

<?decl Algebra.IsUnramifiedAt?>
:::

**Definition (Finite split algebra).** An $R$-algebra $S$ is finite split if $S \cong R^n$ as $R$-algebras, for some $n$. In Mathlib this is the class `Algebra.IsFiniteSplit`.

A finite split algebra is the trivial cover of degree $n$. It is finite étale, as a product of copies of $R$.

### Theorems and proofs

#### The unramified locus

**Proposition.** Let $A$ be an $R$-algebra and $f \in A$. Then $D(f)$ lies in the unramified locus if and only if $A_f$ is formally unramified. In particular the locus is all of $\operatorname{Spec} A$ if and only if $A$ is formally unramified. If $A$ is essentially of finite type over $R$, the locus is open.

*Proof.* For a multiplicative set $M$, the differentials of $M^{-1}A$ are $M^{-1}\Omega_{A/R}$ (Section 13). So $A$ is unramified at $\mathfrak q$ if and only if $(\Omega_{A/R})_{\mathfrak q} = 0$, and $A_f$ is formally unramified if and only if $(\Omega_{A/R})_f = 0$. A module $N_f$ is zero if and only if $N_{\mathfrak q} = 0$ for each prime $\mathfrak q$ with $f \notin \mathfrak q$. This gives the first claim, and $f = 1$ gives the second. The locus is the complement of the support of $\Omega_{A/R}$. For $A$ essentially of finite type, $\Omega_{A/R}$ is a finitely generated $A$-module, and the support of a finitely generated module is closed. $\square$

The three statements are `Algebra.basicOpen_subset_unramifiedLocus_iff`, `Algebra.unramifiedLocus_eq_univ_iff` and `Algebra.isOpen_unramifiedLocus`.

**Proposition (Residue field criterion at a prime).** Let $A$ be essentially of finite type over $R$, $\mathfrak q$ a prime of $A$ and $\mathfrak p$ its contraction to $R$. Then $A$ is unramified at $\mathfrak q$ if and only if $\kappa(\mathfrak q)$ is separable over $\kappa(\mathfrak p)$ and $\mathfrak p A_{\mathfrak q} = \mathfrak q A_{\mathfrak q}$.

*Proof.* The localization $R_{\mathfrak p}$ has $\Omega_{R_{\mathfrak p}/R} = 0$. So the first fundamental exact sequence of Section 10 for the tower $R \to R_{\mathfrak p} \to A_{\mathfrak q}$ gives $\Omega_{A_{\mathfrak q}/R} \cong \Omega_{A_{\mathfrak q}/R_{\mathfrak p}}$. Thus $A_{\mathfrak q}$ is formally unramified over $R$ if and only if it is formally unramified over $R_{\mathfrak p}$. The map $R_{\mathfrak p} \to A_{\mathfrak q}$ is a local map of local rings. Apply the local criterion `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq` of Section 9. $\square$

In Mathlib this is `Algebra.isUnramifiedAt_iff_map_eq`. For the ring of integers of a number field, it says that $\mathfrak q$ is unramified over $p$ when the ramification index is $1$ and the residue extension is separable, which is automatic for finite fields.

#### Unramified algebras over a field

**Proposition.** Let $K$ be a field and $A$ a formally unramified $K$-algebra, essentially of finite type. Then each local ring $A_{\mathfrak q}$ is a finite separable field extension of $K$, and $A$ is reduced. If $K$ is algebraically closed and $A$ is local, then $K \to A$ is bijective.

*Proof.* Apply the residue field criterion with $\mathfrak p = 0$. Then $\mathfrak q A_{\mathfrak q} = 0$, so $A_{\mathfrak q}$ is the field $\kappa(\mathfrak q)$, and it is separable over $K$. A field that is essentially of finite type and separable over $K$ is a finite extension, by `Algebra.FormallyUnramified.iff_isSeparable` of Section 9. A ring whose localizations at all primes are reduced is reduced. If $A$ is local, then $A$ is a finite separable extension of $K$. Over an algebraically closed field such an extension is $K$ itself. $\square$

In Mathlib the two statements are `Algebra.FormallyUnramified.isReduced_of_field` and `Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing`.

#### Products, freeness and flatness

**Proposition.** Let $A_1, \dots, A_n$ be $R$-algebras. Then $\prod_i A_i$ is formally unramified over $R$ if and only if each $A_i$ is.

*Proof.* Let $A = \prod_i A_i$ and $e_i$ the idempotent with $A e_i = A_i$. Then $A_i$ is the localization of $A$ at $e_i$, so $\Omega_{A_i/R} \cong (\Omega_{A/R})_{e_i} = e_i \, \Omega_{A/R}$. Each $A$-module $N$ is the product of the $e_i N$, since $\sum_i e_i = 1$. So $\Omega_{A/R} = 0$ if and only if each $\Omega_{A_i/R} = 0$. $\square$

This is `Algebra.FormallyUnramified.pi_iff`. For the next two results recall the diagonal idempotent of Section 9. If $S$ is formally unramified and essentially of finite type over $R$, there is an element $e = \sum_{i=1}^k a_i \otimes b_i$ of $S \otimes_R S$ with $\sum_i a_i b_i = 1$ and $(s \otimes 1)\,e = (1 \otimes s)\,e$ for all $s \in S$.

**Proposition.** Let $S$ be formally unramified, essentially of finite type and free as an $R$-module. Then $S$ is finite over $R$.

*Proof.* For an $R$-linear map $\varphi : S \to R$, put $c_\varphi = \sum_i a_i \varphi(b_i)$. Apply $\mathrm{id} \otimes \varphi : S \otimes_R S \to S$ to the identity $(1 \otimes s)\,e = (s \otimes 1)\,e$. This gives $\sum_i a_i \varphi(s b_i) = s\,c_\varphi$. So $s\,c_\varphi$ lies in the $R$-span $N$ of $a_1, \dots, a_k$, for each $s \in S$. Let $(v_j)$ be a basis of $S$ with coordinate maps $\varphi_j$. Then
$$1 = \sum_i a_i b_i = \sum_i a_i \sum_j \varphi_j(b_i)\,v_j = \sum_j v_j\,c_{\varphi_j},$$
a finite sum. For $s \in S$, $s = \sum_j (s v_j)\,c_{\varphi_j} \in N$. So $S = N$ is finitely generated. $\square$

**Proposition.** Let $S$ be formally unramified and essentially of finite type over $R$, and let $M$ be an $S$-module that is flat over $R$. Then $M$ is flat over $S$.

*Proof.* The idempotent gives an $S$-linear section $M \to S \otimes_R M$, $m \mapsto \sum_i a_i \otimes b_i m$, of the action map $S \otimes_R M \to M$. Here $S$ acts on $S \otimes_R M$ through the left factor, and the identity $(s \otimes 1)e = (1 \otimes s)e$ makes the section $S$-linear. So $M$ is a direct summand of $S \otimes_R M$. This module is flat over $S$, as the base change of the flat $R$-module $M$. A direct summand of a flat module is flat. $\square$

The two statements are `Algebra.FormallyUnramified.finite_of_free` and `Algebra.FormallyUnramified.flat_of_restrictScalars`. The section is `Algebra.FormallyUnramified.sec`.

#### A single prime over a prime

Let $S$ be an $R$-algebra, $\mathfrak p$ a prime of $R$, and suppose that $\mathfrak q$ is the only prime of $S$ over $\mathfrak p$.

**Proposition.** Suppose that $S$ is integral over $R$ and $R \to S$ is injective. Then the map $R_{\mathfrak p} \to S_{\mathfrak q}$ is injective.

*Proof.* The ring $S_{\mathfrak p} = (R \setminus \mathfrak p)^{-1} S$ is integral over $R_{\mathfrak p}$. Its maximal ideals lie over the maximal ideal of $R_{\mathfrak p}$, by Chapter 1, so they come from primes of $S$ over $\mathfrak p$. There is only one, so $S_{\mathfrak p}$ is local with maximal ideal $\mathfrak q S_{\mathfrak p}$, and $S_{\mathfrak p} = S_{\mathfrak q}$. Localization is exact, so $R_{\mathfrak p} \to S_{\mathfrak p}$ is injective. $\square$

**Proposition.** Suppose that $S$ is finite over $R$, unramified at $\mathfrak q$, and that $\kappa(\mathfrak p) \to \kappa(\mathfrak q)$ is surjective. Then $R_{\mathfrak p} \to S_{\mathfrak q}$ is surjective.

*Proof.* As in the last proof, $S_{\mathfrak q} = S_{\mathfrak p}$, which is a finite $R_{\mathfrak p}$-module. By the residue field criterion, $\mathfrak p S_{\mathfrak q}$ is the maximal ideal of $S_{\mathfrak q}$. So $S_{\mathfrak q} / \mathfrak p S_{\mathfrak q} = \kappa(\mathfrak q)$, which is the image of $R_{\mathfrak p}$ by hypothesis. Thus $S_{\mathfrak q} = \operatorname{im}(R_{\mathfrak p}) + \mathfrak p S_{\mathfrak q}$, and Nakayama's lemma gives $S_{\mathfrak q} = \operatorname{im}(R_{\mathfrak p})$. $\square$

**Corollary.** Suppose that $S$ is finite over $R$, $R \to S$ is injective, $S$ is unramified at $\mathfrak q$ and $\kappa(\mathfrak p) \to \kappa(\mathfrak q)$ is surjective. Then there is $r \notin \mathfrak p$ such that $R_{r'} \to S_{r'}$ is bijective for each multiple $r'$ of $r$.

*Proof.* By the two propositions, $R_{\mathfrak p} \to S_{\mathfrak p}$ is bijective. The cokernel $C$ of $R \to S$ is a finitely generated $R$-module with $C_{\mathfrak p} = 0$. So some $r \notin \mathfrak p$ kills $C$, and $C_{r'} = 0$ for each multiple $r'$ of $r$. The map $R_{r'} \to S_{r'}$ is injective, since $R \to S$ is injective and localization is exact. $\square$

In Mathlib these are `Localization.localRingHom_injective_of_primesOver_eq_singleton`, `Localization.localRingHom_surjective_of_primesOver_eq_singleton` and `Localization.exists_awayMap_bijective_of_residueField_surjective`. They combine with the étale neighbourhoods of Section 13 in the local structure theory of unramified algebras.

#### Splitting finite étale algebras

**Theorem.** Let $S$ be finite étale over $R$ of constant rank $n$. Then there is a finite, faithfully flat and étale $R$-algebra $T$ such that $T \otimes_R S \cong T^n$.

*Proof idea.* Use induction on $n$. For $n = 0$, $S = 0$ and $T = R$ works. For $n \ge 1$, the algebra $S$ is finite and locally free of positive rank, so it is faithfully flat. The multiplication $S \otimes_R S \to S$ has a kernel generated by an idempotent, by the diagonal idempotent of Section 9, so $S \otimes_R S \cong S \times S'$ as $S$-algebras. Here $S'$ is finite étale of rank $n - 1$ over $S$. By induction there is $T'$ over $S$ that splits $S'$. Then $T = T'$, as an $R$-algebra, splits $S$, and it is finite, faithfully flat and étale over $R$ as a composite. See Lenstra, *Galois theory for schemes*, Section 5. $\square$

This is `Algebra.IsFiniteSplit.exists_tensorProduct_of_etale`, with the rank given by `Module.rankAtStalk`. It is the first step of the Galois theory of finite étale algebras of Section 13: after a faithfully flat base change, each finite étale algebra is a trivial cover.

### Examples

**Example.** Let $R = \mathbb{Z}$ and $A = \mathbb{Z}[i]$. Then $\Omega_{A/\mathbb{Z}} = A\,dx/(2x\,dx) \cong A/(2)$, since $x = i$ is a unit. Its support is the single prime $(1 + i)$ over $2$. So the unramified locus is the complement of $(1 + i)$, and the prime $(p)$ of $\mathbb{Z}$ is unramified in $A$ if and only if $p \ne 2$. At $(1 + i)$ the residue field criterion fails: $2A_{(1+i)} = (1+i)^2 A_{(1+i)}$ is not the maximal ideal.

**Example.** Let $k$ be a field of characteristic $p > 0$, $a \in k$ not a $p$-th power and $L = k(a^{1/p})$. Then $L = k[X]/(X^p - a)$ and $\Omega_{L/k} = L\,dX \ne 0$, since the derivative $pX^{p-1}$ is $0$. So $L$ is not unramified over $k$, in agreement with the criterion over a field: $L/k$ is not separable.

**Example.** Let $R = \mathbb{Z}$ and $S = \mathbb{Z}[\sqrt 3]$, which is free of rank $2$. At the prime $\mathfrak p = (11)$, the polynomial $X^2 - 3$ has the roots $\pm 5$ in $\mathbb{F}_{11}$, so two primes of $S$ lie over $11$, and the propositions on a single prime do not apply. At $\mathfrak p = (5)$, the polynomial $X^2 - 3$ is irreducible over $\mathbb{F}_5$, so there is one prime $\mathfrak q = 5S$ over $5$, with $\kappa(\mathfrak q) = \mathbb{F}_{25}$. Here $S$ is unramified at $\mathfrak q$, but the residue field map is not surjective, and indeed $\mathbb{Z}_{(5)} \to S_{\mathfrak q}$ is not surjective.

**Example.** Let $R = \mathbb{R}$ and $S = \mathbb{C}$, finite étale of rank $2$. Take $T = \mathbb{C}$. Then $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \cong \mathbb{C} \times \mathbb{C}$, by $z \otimes w \mapsto (zw, z\bar w)$. So $T$ splits $S$, as in the theorem.

### The library around it

- `Algebra.IsUnramifiedAt`: $A_{\mathfrak q}$ is formally unramified over $R$.
- `Algebra.IsUnramifiedIn`: each prime of $A$ over $\mathfrak p$ is unramified.
- `Algebra.basicOpen_subset_unramifiedLocus_iff`: $D(f)$ is in the unramified locus if and only if $A_f$ is formally unramified.
- `Algebra.unramifiedLocus_eq_univ_iff`: the locus is everything if and only if $A$ is formally unramified.
- `Algebra.isOpen_unramifiedLocus`: the locus is open for an algebra essentially of finite type.
- `Algebra.isUnramifiedAt_iff_map_eq`: the residue field criterion at a prime.
- `Algebra.FormallyUnramified.isReduced_of_field`: an unramified algebra of essentially finite type over a field is reduced.
- `Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing`: a local unramified algebra over an algebraically closed field is the field itself.
- `Algebra.FormallyUnramified.pi_iff`: a finite product is formally unramified if and only if each factor is.
- `Algebra.FormallyUnramified.finite_of_free`: a free unramified algebra of essentially finite type is finite.
- `Algebra.FormallyUnramified.flat_of_restrictScalars`: flatness over $R$ passes to flatness over an unramified $S$.
- `Localization.localRingHom_injective_of_primesOver_eq_singleton`: with one prime over $\mathfrak p$, the local map of an integral extension is injective.
- `Localization.localRingHom_surjective_of_primesOver_eq_singleton`: with one unramified prime over $\mathfrak p$ and the same residue field, the local map of a finite algebra is surjective.
- `Localization.exists_awayMap_bijective_of_residueField_surjective`: under these hypotheses $R_r \to S_r$ is bijective for some $r \notin \mathfrak p$.
- `Algebra.IsFiniteSplit.exists_tensorProduct_of_etale`: a finite étale algebra of constant rank splits after a finite, faithfully flat and étale base change.

### Exercises

1. (A) Show that $R[X]/(X^2)$ is not unramified over $R$ when $R \ne 0$.
2. (A) Find the primes $p$ that are unramified in $\mathbb{Z}[\sqrt{-5}]$. Hint: compute $\Omega$ as in the first example.
3. (B) Let $S = R[X]/(f)$ with $f$ monic. Show that $S$ is unramified at a prime $\mathfrak q$ if and only if $f'(x) \notin \mathfrak q$.
4. (B) Give an example of a reduced finite $k$-algebra that is not unramified over $k$. Hint: use an inseparable extension.
5. (B) Show that a finite separable field extension $L/K$ is split by its normal closure $M$: $M \otimes_K L \cong M^{[L:K]}$.
6. (C) Give an example where $R \to S$ is finite and injective, $\mathfrak q$ is the only prime over $\mathfrak p$, the residue fields agree, and $R_{\mathfrak p} \to S_{\mathfrak q}$ is not surjective. Which hypothesis fails?
7. (C) Let $S$ be formally unramified and essentially of finite type over $R$. Show that $\operatorname{Hom}_R(S, B) \to \operatorname{Hom}_R(S, B/I)$ is injective for each nilpotent ideal $I$ of $B$, not only for $I^2 = 0$.

### Notes and history

The word unramified comes from algebraic number theory and from Riemann surfaces, where a cover is unramified at a point when the local degree is $1$. The residue field criterion is the algebraic form of this: the ramification index is $1$ and the residue extension is separable. In algebraic geometry, an unramified morphism is locally a closed immersion into an étale morphism, and the diagonal of an unramified morphism is an open immersion. The splitting of finite étale algebras is the base of the Galois theory of schemes, in which finite étale covers play the role of the covering spaces of topology.

### Reference

<?reference?>
