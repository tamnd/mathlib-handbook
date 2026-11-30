---
title: Length and support of modules
kind: theory
modules:
  - Mathlib.RingTheory.Length
  - Mathlib.RingTheory.LocalRing.Length
  - Mathlib.RingTheory.Support
explains:
  E3: [Module.length, Module.support]
  E2: [Module.length_pos, Module.length_ne_top, IsLocalRing.length_baseChange, Module.mem_support_iff_exists_annihilator, Module.support_eq_empty_iff, Module.support_of_exact, LocalizedModule.exists_subsingleton_away]
  E1: auto
lower:
  Module.length_pos: "the API of the definition Module.length: a nonzero module has positive length, one direction of Module.length_pos_iff"
  Module.length_ne_top: "the instance form of Module.length_ne_top_iff for a module that is Noetherian and Artinian"
  IsLocalRing.length_baseChange: "the flat counterpart of IsLocalRing.length_restrictScalars, a computation of length under change of rings"
  Module.mem_support_iff_exists_annihilator: "the API of the definition Module.support: membership by the annihilator of one element"
  Module.support_eq_empty_iff: "the API of the definition Module.support: the support detects the zero module"
  Module.support_of_exact: "the API of the definition Module.support: its behavior on a short exact sequence, from the exactness of localization"
  LocalizedModule.exists_subsingleton_away: "a technical step of the proof that the support of a finite module is closed, Module.support_eq_zeroLocus"
families: []
requires: [V09, V10.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Length and support of modules

### Overview

A vector space has a dimension, and a module over a field is determined by it. A module over a general ring has no basis, so two other invariants take the place of the dimension. The length counts the simple steps from $0$ to $M$. The support is the set of primes at which $M$ does not vanish after localization. The length answers the question "how large is $M$?", and the support answers the question "where does $M$ live on $\operatorname{Spec} R$?".

The two invariants are related. A module of finite length over a Noetherian ring has support in the maximal ideals, and the dimension of the support of a module, the subject of Sections 2 and 3, is zero exactly for these modules when $M$ is finite and $R$ is local. The multiplicity of a point on a curve, the order of vanishing of Section 3 and the degree of a divisor are all lengths of modules with a support of dimension zero.

This section gives the definitions, the theorem that every composition series of a module has the same length, the additivity of length, and the first properties of the support: its description by annihilators of elements, its behavior on exact sequences and the fact that it detects the zero module. Section 3 of this chapter collects the API of the same modules and proves that the support of a finite module is the closed set $V(\operatorname{Ann} M)$.

### Definitions

Let $R$ be a ring and $M$ a left $R$-module. A chain of submodules of length $k$ is a sequence $M_0 < M_1 < \dots < M_k$ of submodules with strict inclusions. A composition series is a chain from $0$ to $M$ in which each quotient $M_{i+1}/M_i$ is a simple module. A module has finite length if it has a composition series.

**Definition (Length).** The length $\ell_R(M)$ of $M$ is the supremum of the lengths of the chains of submodules of $M$. It is an element of $\mathbb{N}_\infty = \mathbb{N} \cup \{\infty\}$.

So $\ell_R(M)$ is the Krull dimension of the partially ordered set of submodules of $M$. Over a field $k$ the length of a vector space is its dimension, since a chain of subspaces raises the dimension by at least one at each step, and a basis gives a chain of the length of the dimension. The length of $M$ is $0$ exactly when $M = 0$, and it is $1$ exactly when $M$ is simple. The main theorem below says that the length of a composition series does not depend on the series.

::: mathlib
`Module.length` · `Mathlib.RingTheory.Length`

`Module.length R M` is a value in `ℕ∞`, defined through the Krull dimension of the lattice `Submodule R M`; `Module.coe_length` states this. A module that is not of finite length has length `⊤`, and `Module.length_ne_top_iff` relates the value to the predicate `IsFiniteLength R M`.

<?decl Module.length?>
:::

Now let $R$ be a commutative ring. For a prime $\mathfrak p$, $M_{\mathfrak p}$ is the localization of $M$ at the complement of $\mathfrak p$.

**Definition (Support).** The support of $M$ is the set
$$\operatorname{Supp} M = \{\mathfrak p \in \operatorname{Spec} R : M_{\mathfrak p} \ne 0\}.$$

The support is a subset of the prime spectrum. For an ideal $I$, the support of $R/I$ is $V(I)$: the localization $(R/I)_{\mathfrak p}$ is $R_{\mathfrak p}/IR_{\mathfrak p}$, and it is $0$ exactly when $I$ contains an element outside $\mathfrak p$. So the support generalizes the closed subsets $V(I)$ to modules. It lets a statement about a module be checked one prime at a time: $M = 0$ if and only if $M_{\mathfrak p} = 0$ for every prime $\mathfrak p$.

::: mathlib
`Module.support` · `Mathlib.RingTheory.Support`

`Module.support R M` is a `Set (PrimeSpectrum R)`. The definition uses `LocalizedModule` at `p.asIdeal.primeCompl`, and `Module.mem_support_iff` says that `p` is in the support when this localization is `Nontrivial`.

<?decl Module.support?>
:::

### Theorems and proofs

#### Length

The first result is the length part of the theorem of Jordan and Hölder. It makes the length computable: to find $\ell(M)$, it is enough to find one composition series.

**Theorem (Length of a composition series).** Let $0 = M_0 < M_1 < \dots < M_n = M$ be a composition series of $M$. Then every chain of submodules of $M$ has length at most $n$, and $\ell_R(M) = n$. In particular, all composition series of $M$ have the same length.

*Proof.* The series itself is a chain of length $n$, so $\ell_R(M) \ge n$. It remains to show that each chain $N_0 < N_1 < \dots < N_k$ has $k \le n$. Use induction on $n$. For $n = 0$, $M = 0$ has only one submodule, so $k = 0$.

Let $n \ge 1$ and $M' = M_{n-1}$. Then $M'$ has the composition series $M_0 < \dots < M_{n-1}$ of length $n - 1$, and $M/M'$ is simple. For each $i$, put $A_i = N_i \cap M'$, a submodule of $M'$, and $B_i = (N_i + M')/M'$, a submodule of $M/M'$. Both sequences increase with $i$.

Suppose that $A_i = A_{i+1}$ and $B_i = B_{i+1}$ for one $i$. Then $N_i + M' = N_{i+1} + M'$. As $N_i \subseteq N_{i+1}$, the modular law gives
$$N_{i+1} = N_{i+1} \cap (N_i + M') = N_i + (N_{i+1} \cap M') = N_i + (N_i \cap M') = N_i,$$
a contradiction. So at each of the $k$ steps, $A$ or $B$ grows strictly. The distinct values of the $A_i$ form a chain in $M'$, so by induction $A$ grows strictly at most $n - 1$ times. The module $M/M'$ is simple, so its only submodules are $0$ and $M/M'$, and $B$ grows strictly at most once. Hence $k \le (n - 1) + 1 = n$. $\square$

::: mathlib
`Module.length_compositionSeries` · `Mathlib.RingTheory.Length`

For `s : CompositionSeries (Submodule R M)` with `RelSeries.head s = ⊥` and `RelSeries.last s = ⊤`, the length of `s` cast to `ℕ∞` is `Module.length R M`.

<?decl Module.length_compositionSeries?>
:::

The same argument with an arbitrary submodule $M'$ in place of $M_{n-1}$ gives the additivity of length. Section 3 of this chapter states it as `Module.length_eq_add_of_exact`: for a short exact sequence $0 \to M' \to M \to M'' \to 0$, $\ell(M) = \ell(M') + \ell(M'')$ in $\mathbb{N}_\infty$.

**Proposition (Nonzero modules have positive length).** If $M \ne 0$, then $\ell_R(M) > 0$.

*Proof.* The chain $0 < M$ has length $1$. $\square$

**Proposition (Finite length).** If $M$ is Noetherian and Artinian, then $\ell_R(M) < \infty$.

*Proof.* Build a chain downward. Put $N_0 = M$. If $N_j \ne 0$, then $N_j$ is Noetherian, so the set of its proper submodules has a maximal element $N_{j+1}$, and $N_j/N_{j+1}$ is simple. The chain $N_0 > N_1 > \dots$ decreases strictly, so it stops, because $M$ is Artinian. It stops only at $0$. The result is a composition series of some length $n$, and $\ell_R(M) = n$ by the theorem. $\square$

The converse also holds: a module of finite length is Noetherian and Artinian, since a strictly monotone chain of submodules has length at most $\ell(M)$. Mathlib states the equivalence as `isFiniteLength_iff_isNoetherian_isArtinian`.

**Proposition (Length and flat base change).** Let $A \to B$ be a local homomorphism of local rings with $B$ flat over $A$, and let $M$ be an $A$-module. Then
$$\ell_B(B \otimes_A M) = \ell_A(M) \cdot \ell_B(B/\mathfrak m_A B).$$

*Proof idea.* The functor $B \otimes_A -$ is exact, because $B$ is flat, so both sides are additive in $M$ on short exact sequences. A composition series of $M$ has quotients isomorphic to the residue field $k_A$, and $B \otimes_A k_A = B/\mathfrak m_A B$. This gives the formula for $M$ of finite length. For $M$ of infinite length, a flat local homomorphism is faithfully flat, so a chain of length $k$ in $M$ gives a chain of length $k$ in $B \otimes_A M$, and both sides are $\infty$. $\square$

Section 3 of this chapter states the companion formula for restriction of scalars, `IsLocalRing.length_restrictScalars`: for a $B$-module $M$, $\ell_A(M) = \ell_B(M) \cdot [k_B : k_A]$.

#### Support

For an element $m \in M$, the annihilator $\operatorname{Ann}(m) = \{r \in R : rm = 0\}$ is an ideal, and $Rm \cong R/\operatorname{Ann}(m)$. The first result reduces the support to the cyclic submodules.

**Proposition (Support by annihilators of elements).** A prime $\mathfrak p$ is in $\operatorname{Supp} M$ if and only if $\operatorname{Ann}(m) \subseteq \mathfrak p$ for some $m \in M$.

*Proof.* By the construction of the localization, $m/s = 0$ in $M_{\mathfrak p}$ if and only if $tm = 0$ for some $t \notin \mathfrak p$, that is, if and only if $\operatorname{Ann}(m) \not\subseteq \mathfrak p$. Every element of $M_{\mathfrak p}$ has the form $m/s$ with $s \notin \mathfrak p$, and $m/s = 0$ exactly when $m/1 = 0$. So $M_{\mathfrak p} \ne 0$ if and only if some $m$ has $\operatorname{Ann}(m) \subseteq \mathfrak p$. $\square$

**Proposition (The support detects zero).** $\operatorname{Supp} M = \emptyset$ if and only if $M = 0$.

*Proof.* If $M = 0$, every localization is $0$. If $m \in M$ is not zero, then $1 \notin \operatorname{Ann}(m)$, so $\operatorname{Ann}(m)$ is a proper ideal. It lies in a maximal ideal $\mathfrak m$, which is prime. By the last proposition, $\mathfrak m \in \operatorname{Supp} M$. $\square$

So a module is zero if and only if all its localizations at maximal ideals are zero. This is the principle of checking a property locally.

**Proposition (Support and exact sequences).** Let $0 \to M' \to M \to M'' \to 0$ be exact. Then $\operatorname{Supp} M = \operatorname{Supp} M' \cup \operatorname{Supp} M''$.

*Proof.* Localization at $\mathfrak p$ is exact, so $0 \to M'_{\mathfrak p} \to M_{\mathfrak p} \to M''_{\mathfrak p} \to 0$ is exact. In an exact sequence of this form, the middle term is $0$ if and only if both outer terms are $0$. So $\mathfrak p \notin \operatorname{Supp} M$ if and only if $\mathfrak p \notin \operatorname{Supp} M'$ and $\mathfrak p \notin \operatorname{Supp} M''$. $\square$

For a finite module, the vanishing at one prime spreads to an open neighborhood. The neighborhood is a basic open set $D(f) = \{\mathfrak q : f \notin \mathfrak q\}$, and the localization of $M$ at the powers of $f$ is written $M_f$.

**Proposition (Vanishing near a prime).** Let $M$ be a finite $R$-module and $\mathfrak p$ a prime with $M_{\mathfrak p} = 0$. Then there is $f \notin \mathfrak p$ with $M_f = 0$.

*Proof.* Let $m_1, \dots, m_k$ generate $M$. Each $m_i/1$ is $0$ in $M_{\mathfrak p}$, so there is $s_i \notin \mathfrak p$ with $s_i m_i = 0$. Put $f = s_1 \cdots s_k$. Then $f \notin \mathfrak p$, because $\mathfrak p$ is prime, and $f m_i = 0$ for each $i$. So $f M = 0$, and $M_f = 0$. $\square$

This is the step that makes the support of a finite module closed: its complement is a union of sets $D(f)$. Section 3 of this chapter states the full description $\operatorname{Supp} M = V(\operatorname{Ann} M)$ for a finite module, `Module.support_eq_zeroLocus`. The proof is the same: if $\mathfrak p \notin \operatorname{Supp} M$, the element $f$ above lies in $\operatorname{Ann} M$ and not in $\mathfrak p$; conversely, if $\operatorname{Ann} M \not\subseteq \mathfrak p$, an element of $\operatorname{Ann} M$ outside $\mathfrak p$ kills $M_{\mathfrak p}$.

### Examples

**Example (A composition series of $\mathbb{Z}/12$).** The chain $0 < 6\mathbb{Z}/12 < 2\mathbb{Z}/12 < \mathbb{Z}/12$ has quotients $\mathbb{Z}/2$, $\mathbb{Z}/2$ and $\mathbb{Z}/3$. These are simple, so the chain is a composition series and $\ell_{\mathbb{Z}}(\mathbb{Z}/12) = 3$. The chain $0 < 4\mathbb{Z}/12 < 2\mathbb{Z}/12 < \mathbb{Z}/12$ is a second composition series, with quotients $\mathbb{Z}/3$, $\mathbb{Z}/2$, $\mathbb{Z}/2$. The theorem says that its length must also be $3$, and it is. In general $\ell_{\mathbb{Z}}(\mathbb{Z}/n)$ is the number of prime factors of $n$, counted with multiplicity.

**Example (Infinite length).** The $\mathbb{Z}$-module $\mathbb{Z}$ has the chains $2^k\mathbb{Z} < 2^{k-1}\mathbb{Z} < \dots < \mathbb{Z}$ of every length $k$. So $\ell_{\mathbb{Z}}(\mathbb{Z}) = \infty$. Here $\mathbb{Z}$ is Noetherian but not Artinian. The Prüfer group $\mathbb{Z}[1/p]/\mathbb{Z}$ is Artinian but not Noetherian, and it also has infinite length.

**Example (Supports over $\mathbb{Z}$).** Let $n \ge 2$. By the proposition on annihilators, $(q) \in \operatorname{Supp}(\mathbb{Z}/n)$ exactly when $(n) \subseteq (q)$, so $\operatorname{Supp}(\mathbb{Z}/n) = \{(p) : p \mid n\} = V(n)$. The module $\mathbb{Q}$ has $\operatorname{Ann}(1) = 0$, so its support is all of $\operatorname{Spec}\mathbb{Z}$. The module $\mathbb{Q}/\mathbb{Z}$ has the element $1/p$ with annihilator $(p)$ for each prime $p$, and each element has a nonzero annihilator. So its support is the set of all $(p)$ with $p$ prime, and it does not contain $(0)$.

**Counterexample (Finiteness is needed for the vanishing near a prime).** Let $M = \mathbb{Q}/\mathbb{Z}$ and $\mathfrak p = (0)$. The last example gives $M_{(0)} = 0$. But for each $f \ne 0$, a prime $p$ that does not divide $f$ has $(p) \in D(f) \cap \operatorname{Supp} M$, so $M_f \ne 0$. The support $\operatorname{Supp} M$ is not closed in $\operatorname{Spec}\mathbb{Z}$: its closure contains $(0)$. The module $M$ is not finite.

**Example (Flat base change).** Let $k$ be a field, $A = k[[t]]$ and $B = k[[s]]$, with $A \to B$ given by $t \mapsto s^2$. Then $B$ is free over $A$ with basis $1, s$, so it is flat, and the map is local. The ring $B/\mathfrak m_A B = k[[s]]/(s^2)$ has length $2$ over $B$. So the proposition gives $\ell_B(B \otimes_A M) = 2\ell_A(M)$. For $M = A/(t^n)$ this says $\ell_B(B/(s^{2n})) = 2n$, which is true.

### The library around it

The definitions and the theorem on composition series have boxes above. The other names of this section:

- `Module.length_pos`: a nontrivial module has `0 < Module.length R M`; `Module.length_pos_iff` is the equivalence.
- `Module.length_ne_top`: for a module with `[IsArtinian R M]` and `[IsNoetherian R M]`, `Module.length R M ≠ ⊤`.
- `IsLocalRing.length_baseChange`: for a flat local homomorphism `A → B` and an `A`-module `M`, the length of `TensorProduct A B M` over `B` is `Module.length A M` times the length of `B ⧸ Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)`.
- `Module.mem_support_iff_exists_annihilator`: `p ∈ Module.support R M` if and only if `(R ∙ m).annihilator ≤ p.asIdeal` for some `m`.
- `Module.support_eq_empty_iff`: the support is empty if and only if `Subsingleton M`.
- `Module.support_of_exact`: for `f` injective, `g` surjective and `Function.Exact f g`, the support of the middle term is the union of the supports of the outer terms.
- `LocalizedModule.exists_subsingleton_away`: for a finite module whose localization at the prime `p` is trivial, there is `f ∉ p` with `LocalizedModule.Away f M` trivial.

Related results: `Module.length_eq_zero_iff` and `Module.length_eq_one_iff` characterize the modules of length $0$ and $1$; `Module.notMem_support_iff` describes the complement of the support by localization; `Module.support_subset_of_injective` and `Module.support_subset_of_surjective` are the two halves of `Module.support_of_exact`; `LocalizedModule.subsingleton_iff_support_subset` says that $M_f = 0$ if and only if $\operatorname{Supp} M \subseteq V(f)$; and `Module.isClosed_support` says that the support of a finite module is closed.

### Exercises

1. (A) Find two composition series of $\mathbb{Z}/30$ and check that they have the same length.
2. (A) Let $k$ be a field. Show that $\ell_{k[x]}(k[x]/(x^n)) = n$, and find the support of $k[x]/(x^n)$.
3. (B) Let $0 \to M' \to M \to M'' \to 0$ be exact, with $M$ of finite length. Use the proof of the theorem to show that $\ell(M) = \ell(M') + \ell(M'')$.
4. (B) Show that a module of finite length over a commutative ring has only maximal ideals in its support.
5. (B) Let $M = \bigoplus_{p} \mathbb{Z}/p$, the sum over all primes $p$. Find $\operatorname{Supp} M$ and show that it is not closed in $\operatorname{Spec}\mathbb{Z}$.
6. (B) Let $M$ be a finite $R$-module. Use the proposition on vanishing near a prime to show that the set of primes $\mathfrak p$ with $M_{\mathfrak p} = 0$ is open.
7. (C) Let $A \to B$ be as in the example on flat base change, and let $M$ be a finite $A$-module of length $n$. Without the proposition, compute a composition series of $B \otimes_A M$ from one of $M$.

### Notes and history

The invariance of the length of a composition series is the theorem of Jordan and Hölder; the full theorem says that the quotients of two composition series agree up to order and isomorphism. The proof above, by intersection with a maximal submodule, follows the standard treatment in Atiyah and Macdonald, Chapter 6, where length is also shown to be additive. The support and the closed set $V(\operatorname{Ann} M)$ are in Matsumura, *Commutative Ring Theory*, Section 4, and in Eisenbud, *Commutative Algebra*, Section 2.4. The formula for flat base change is a standard step in the theory of multiplicities and of flat local homomorphisms; see the chapter on flatness in Matsumura.

Mathlib defines the length as a Krull dimension of the lattice of submodules. This makes the length defined for every module, with the value $\infty$ for a module that is not of finite length, and it makes additivity an identity in $\mathbb{N}_\infty$ with no hypothesis.

### Reference

<?reference?>
