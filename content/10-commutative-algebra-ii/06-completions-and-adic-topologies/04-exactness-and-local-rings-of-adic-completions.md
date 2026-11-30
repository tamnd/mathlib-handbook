---
title: Exactness, lifts and local rings of adic completions
kind: theory
modules:
  - Mathlib.RingTheory.AdicCompletion.Basic
  - Mathlib.RingTheory.AdicCompletion.Completeness
  - Mathlib.RingTheory.AdicCompletion.Exactness
  - Mathlib.RingTheory.AdicCompletion.LocalRing
  - Mathlib.RingTheory.AdicCompletion.Functoriality
  - Mathlib.RingTheory.AdicCompletion.Topology
explains:
  E2: [AdicCompletion.lift, IsAdicComplete.lift, AdicCompletion.ofPowSMul, AdicCompletion.ofValEqZero, AdicCompletion.pow_smul_top_eq_ker_eval, AdicCompletion.map_surjective, AdicCompletion.map_injective, AdicCompletion.maximalIdeal_eq_map_of_fg, AdicCompletion.isAdicComplete_of_fg, AdicCompletion.spanFinrank_maximalIdeal_eq, AdicCompletion.piEquivOfFintype, IsAdic.isPrecomplete_iff]
  E1: auto
lower:
  AdicCompletion.lift: "the universal property of AdicCompletion as an inverse limit, for linear maps"
  IsAdicComplete.lift: "the universal property of a complete module, AdicCompletion.lift composed with the inverse of AdicCompletion.ofLinearEquiv"
  AdicCompletion.ofPowSMul: "a technical map in the proof of AdicCompletion.pow_smul_top_eq_ker_eval"
  AdicCompletion.ofValEqZero: "a technical construction in the proof of AdicCompletion.pow_smul_top_eq_ker_eval"
  AdicCompletion.pow_smul_top_eq_ker_eval: "the technical step of the proof of AdicCompletion.isAdicComplete, proved there"
  AdicCompletion.map_surjective: "the right half of AdicCompletion.map_exact, true without the Noetherian hypothesis"
  AdicCompletion.map_injective: "the left half of AdicCompletion.map_exact, a consequence of the Artin-Rees lemma Ideal.exists_pow_inf_eq_pow_smul"
  AdicCompletion.maximalIdeal_eq_map_of_fg: "a first property of the local ring of AdicCompletion.isLocalRing_of_fg, the case n = 1 of AdicCompletion.pow_smul_top_eq_ker_eval"
  AdicCompletion.isAdicComplete_of_fg: "a corollary of AdicCompletion.isAdicComplete and AdicCompletion.maximalIdeal_eq_map_of_fg"
  AdicCompletion.spanFinrank_maximalIdeal_eq: "a corollary of AdicCompletion.maximalIdeal_eq_map_of_fg and Nakayama's lemma: completion keeps the embedding dimension"
  AdicCompletion.piEquivOfFintype: "the API of AdicCompletion: completion commutes with finite products, the companion of AdicCompletion.sumEquivOfFintype"
  IsAdic.isPrecomplete_iff: "the precomplete half of IsAdic.isAdicComplete_iff, a link to Volume 14"
families: []
requires: [V10.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Exactness, lifts and local rings of adic completions

### Overview

Section 2 proves three facts about the adic completion $\hat M = \varprojlim M/I^nM$: it is complete when $I$ is finitely generated, it is exact on finite modules over a Noetherian ring, and it satisfies Hensel's lemma. This section collects the supporting results behind these facts and their first consequences for local rings.

The results fall into four groups. The first group is the universal property: a compatible family of maps into the quotients $N/I^nN$ is the same as a map into $\hat N$, and into $N$ itself when $N$ is complete. The second group is the description of the kernel of $\hat M \to M/I^nM$ as $I^n\hat M$. It is the technical heart of the completeness theorem of Section 2. The third group splits the exactness of completion into two halves. Completion preserves surjections for every ring. It preserves injections between finite modules over a Noetherian ring, by the Artin-Rees lemma of Section 1. The fourth group applies all this to a local ring $(R, \mathfrak m)$ with $\mathfrak m$ finitely generated. The completion $\hat R$ is again local, its maximal ideal is $\mathfrak m\hat R$, it is complete for this maximal ideal, and for $R$ Noetherian its maximal ideal needs exactly as many generators as $\mathfrak m$.

These results are the reason that a student can replace a Noetherian local ring by its completion in many questions. The completion has the same residue field and the same least number of generators of the maximal ideal, and it has Hensel's lemma.

### Definitions

**Definition (Lift into the completion).** Let $M$ and $N$ be $R$-modules and let $f_n : M \to N/I^nN$ be linear maps with $\pi_{m,n} \circ f_n = f_m$ for $m \le n$, where $\pi_{m,n}$ is the projection $N/I^nN \to N/I^mN$. The lift is the linear map $f : M \to \hat N$, $f(x) = (f_n(x))_n$. It is the only linear map with $\mathrm{ev}_n \circ f = f_n$ for all $n$, because an element of $\hat N$ is determined by its components.

**Definition (Lift into a complete module).** If $N$ is $I$-adically complete, then $N \to \hat N$ is an isomorphism, by Section 2. The lift of a compatible family $(f_n)$ into $N$ is the composite of the lift $M \to \hat N$ with the inverse of this isomorphism. It is the unique linear map $f : M \to N$ with $f(x) \equiv f_n(x) \pmod{I^nN}$ for all $x$ and $n$: two such maps differ by a map into $\bigcap_n I^nN = 0$.

The two lifts express the universal property of the completion. To build a map into a complete module, it is enough to build compatible maps into its finite levels $N/I^nN$.

::: mathlib
`IsAdicComplete.lift` · `Mathlib.RingTheory.AdicCompletion.Basic`

`AdicCompletion.lift I f h : M →ₗ[R] AdicCompletion I N` takes `f : ∀ n, M →ₗ[R] N ⧸ (I ^ n • ⊤)` and the compatibility `h` with `AdicCompletion.transitionMap`. The components are `AdicCompletion.eval_lift`. For `[IsAdicComplete I N]`, `IsAdicComplete.lift` lands in `N`, and `IsAdicComplete.of_lift` says that its image in the completion is the first lift. The ring versions are in Section 3.

<?decl IsAdicComplete.lift?>
:::

**Definition (Completion of $I^nM$ inside $\hat M$).** The inclusion $I^nM \to M$ induces a map $\iota_n : (I^nM)^\wedge \to \hat M$ of completions. Here $I^nM$ carries its own $I$-adic filtration $I^k(I^nM) = I^{n+k}M$. The map is injective: the level $k$ of $(I^nM)^\wedge$ is $I^nM/I^{n+k}M$, which embeds in the level $n + k$ of $\hat M$. Its image lies in the kernel of $\mathrm{ev}_n : \hat M \to M/I^nM$.

**Definition (Preimage of an element of the kernel).** Conversely, let $x = (x_k) \in \hat M$ with $x_n = 0$. For $k \ge 0$, the component $x_{n+k} \in M/I^{n+k}M$ maps to $x_n = 0$, so it lies in $I^nM/I^{n+k}M$. These elements form a compatible family, an element $y \in (I^nM)^\wedge$ with $\iota_n(y) = x$. So the image of $\iota_n$ is exactly the kernel of $\mathrm{ev}_n$.

::: mathlib
`AdicCompletion.ofValEqZero` · `Mathlib.RingTheory.AdicCompletion.Completeness`

`AdicCompletion.ofPowSMul I M n` is the map $\iota_n$, defined as `AdicCompletion.map` of the inclusion of `I ^ n • ⊤`, and `AdicCompletion.ofPowSMul_injective` is its injectivity. For `hxn : x.val n = 0`, `AdicCompletion.ofValEqZero I hxn` is the element $y$, with `AdicCompletion.ofPowSMul_ofValEqZero` as the equation $\iota_n(y) = x$.

<?decl AdicCompletion.ofValEqZero?>
:::

### Theorems and proofs

**Proposition (The kernel of the evaluation).** Let $I$ be finitely generated. Then $I^n\hat M$ is the kernel of $\mathrm{ev}_n : \hat M \to M/I^nM$, so $\hat M/I^n\hat M \cong M/I^nM$.

*Proof idea.* By the definitions above, the kernel is the image of $\iota_n$. Let $I^n$ be generated by $m_1, \dots, m_s$. Then $I^nM$ is the image of the map $M^s \to I^nM$, $(y_j) \mapsto \sum_j m_jy_j$. Completion preserves surjections, by the next proposition, and the completion of $M^s$ is $\hat M^s$, by the proposition on finite products below. So every element of $(I^nM)^\wedge$ is a sum $\sum_j m_j\hat y_j$ with $\hat y_j \in \hat M$. Its image under $\iota_n$ lies in $I^n\hat M$. The other inclusion is clear. Section 2 gives this argument as the main step of the theorem that the completion is complete. $\square$

In Mathlib this is `AdicCompletion.pow_smul_top_eq_ker_eval : I.FG → I ^ n • ⊤ = (AdicCompletion.eval I M n).ker`.

**Proposition (Completion preserves surjections).** Let $f : M \to N$ be a surjective linear map. Then $\hat f : \hat M \to \hat N$ is surjective. No hypothesis on $R$, $I$, $M$ or $N$ is needed.

*Proof.* Let $y = (y_n) \in \hat N$. Since $f(I^nM) = I^nN$, the preimage of $I^nN$ is $\ker f + I^nM$. Choose $x_1 \in M$ with $f(x_1) \equiv y_1$. Given $x_n$ with $f(x_n) \equiv y_n \pmod{I^nN}$, choose any $x'$ with $f(x') \equiv y_{n+1} \pmod{I^{n+1}N}$. Then $f(x' - x_n) \in I^nN$, so $x' - x_n = k + z$ with $k \in \ker f$ and $z \in I^nM$. Put $x_{n+1} = x' - k$. Then $f(x_{n+1}) \equiv y_{n+1}$ and $x_{n+1} \equiv x_n \pmod{I^nM}$. The classes of the $x_n$ form an element of $\hat M$ that maps to $y$. $\square$

In Mathlib this is `AdicCompletion.map_surjective`, for `AdicCompletion.map I f`.

**Proposition (Completion preserves injections of finite modules).** Let $R$ be Noetherian, $N$ a finite $R$-module and $f : M \to N$ an injective linear map. Then $\hat f$ is injective.

*Proof.* Identify $M$ with the submodule $f(M)$ of $N$. Let $x = (x_n) \in \hat M$ with $\hat f(x) = 0$. Lift $x_n$ to $u_n \in M$. Then $u_n \in M \cap I^nN$. By the Artin-Rees lemma of Section 1 there is $k$ with $M \cap I^nN = I^{n-k}(M \cap I^kN) \subseteq I^{n-k}M$ for $n \ge k$. So the component $x_{n-k}$, the class of $u_n$ modulo $I^{n-k}M$, is $0$. Every component of $x$ has this form, so $x = 0$. $\square$

In Mathlib this is `AdicCompletion.map_injective`. With the previous proposition it gives `AdicCompletion.map_exact` of Section 2.

**Proposition (Completion of a finite product).** For finitely many modules $M_1, \dots, M_k$, the map $(\prod_i M_i)^\wedge \to \prod_i \hat M_i$ with components $\hat p_i$, for the projections $p_i$, is an isomorphism of $\hat R$-modules.

*Proof.* At level $n$ the map is the isomorphism $(\prod_i M_i)/I^n(\prod_i M_i) \cong \prod_i M_i/I^nM_i$, since $I^n \prod_i M_i = \prod_i I^nM_i$ for a finite product. An inverse limit of products is the product of the inverse limits. $\square$

In Mathlib this is `AdicCompletion.piEquivOfFintype`. The companion for direct sums, `AdicCompletion.sumEquivOfFintype`, is in Section 3.

**Proposition (The completion of a local ring).** Let $(R, \mathfrak m)$ be a local ring with $\mathfrak m$ finitely generated, and $\hat R$ its $\mathfrak m$-adic completion. Then:

1. the maximal ideal of $\hat R$ is $\mathfrak m\hat R$;
2. $\hat R$ is complete for its maximal ideal;
3. if $R$ is Noetherian, the maximal ideals of $R$ and $\hat R$ need the same least number of generators.

*Proof.* (1) By Section 2, $\hat R$ is local, and its maximal ideal is the kernel of $\mathrm{ev}_1 : \hat R \to R/\mathfrak m$. By the proposition on the kernel with $n = 1$, this kernel is $\mathfrak m\hat R$.

(2) By (1), the powers of the maximal ideal are $\mathfrak m^n\hat R$. So completeness for the maximal ideal is completeness for the ideal $\mathfrak m$, which is the theorem of Section 2.

(3) The kernel of $\mathrm{ev}_2$ is $\mathfrak m^2\hat R$, so $\hat R/\mathfrak m^2\hat R \cong R/\mathfrak m^2$. This isomorphism maps $\mathfrak m\hat R/\mathfrak m^2\hat R$ onto $\mathfrak m/\mathfrak m^2$, a vector space over the common residue field $k = R/\mathfrak m$. By Nakayama's lemma (Chapter 2, Section 2), the least number of generators of the maximal ideal of a local ring with finitely generated maximal ideal is the dimension of this vector space. The dimensions agree, so the numbers agree. $\square$

In Mathlib the three parts are `AdicCompletion.maximalIdeal_eq_map_of_fg`, `AdicCompletion.isAdicComplete_of_fg` and `AdicCompletion.spanFinrank_maximalIdeal_eq`. The first two assume only that the maximal ideal is finitely generated. The third uses `Submodule.spanFinrank` for the least number of generators and assumes `[IsNoetherianRing R]`.

**Proposition (Algebraic and topological precompleteness).** Let $R$ carry the $I$-adic topology and a uniform structure compatible with the addition. Then $R$ is $I$-adically precomplete if and only if it is complete as a uniform space.

*Proof idea.* The ideals $I^n$ form a basis of neighbourhoods of $0$. So the $I$-adic Cauchy sequences are uniform Cauchy sequences, and every uniform Cauchy sequence has an $I$-adic Cauchy subsequence. The uniform structure has a countable basis, so completeness can be tested on sequences. Section 3 gives the same argument for `IsAdic.isAdicComplete_iff`. $\square$

In Mathlib this is `IsAdic.isPrecomplete_iff : IsAdic I → (IsPrecomplete I R ↔ CompleteSpace R)`, with `[IsUniformAddGroup R]`.

### Examples

**Example (Power series as a completion).** Let $R = k[X, Y]_{(X, Y)}$, the local ring of the plane at the origin, with $\mathfrak m = (X, Y)$. Its completion is $\hat R = k[[X, Y]]$. The maximal ideal of $k[[X, Y]]$ is the set of series with constant term $0$, and it equals $\mathfrak m\hat R = (X, Y)k[[X, Y]]$: a series $f$ without constant term is $Xg + Yh$, with $g$ the sum of the terms that contain $X$, divided by $X$, and $h$ the rest divided by $Y$. Both maximal ideals need $2$ generators, as part 3 of the proposition says.

**Example (Surjectivity on a presentation).** Let $R = \mathbb{Z}$, $I = (p)$ and $f : \mathbb{Z}^2 \to \mathbb{Z}$, $f(a, b) = a + pb$. The map is surjective, so $\hat f : \mathbb{Z}_p^2 \to \mathbb{Z}_p$ is surjective. Here this is clear, since $\hat f(z, 0) = z$. The construction in the proof matters when no section is visible: it corrects a lift at level $n$ by an element of the kernel.

**Counterexample (Injectivity needs finiteness).** Let $R = \mathbb{Z}$, $I = (p)$, $M = \mathbb{Z}$ and $N = \mathbb{Q}$, with the inclusion $f : \mathbb{Z} \to \mathbb{Q}$. Then $pN = N$, so $N/p^nN = 0$ and $\hat N = 0$. The map $\hat f : \mathbb{Z}_p \to 0$ is not injective. The module $\mathbb{Q}$ is not finite over $\mathbb{Z}$, and the proof breaks at the Artin-Rees step: $\mathbb{Z} \cap p^n\mathbb{Q} = \mathbb{Z}$ is not contained in $p^{n-k}\mathbb{Z}$.

**Example (The kernel of the evaluation).** For $R = M = \mathbb{Z}$ and $I = (p)$, the kernel of $\mathbb{Z}_p \to \mathbb{Z}/p^n$ is $p^n\mathbb{Z}_p$. An element $x = (x_k)$ with $x_n = 0$ has $x_{n+k} = p^ny_k$ for a unique class $y_k \in \mathbb{Z}/p^k$, and $y = (y_k)$ is the element of $(p^n\mathbb{Z})^\wedge \cong \mathbb{Z}_p$ that the construction gives.

### The library around it

The declarations of this section:

- `AdicCompletion.lift`: the linear map `M →ₗ[R] AdicCompletion I N` with components a compatible family `f n : M →ₗ[R] N ⧸ (I ^ n • ⊤)`.
- `IsAdicComplete.lift`: the same lift with values in `N`, for `[IsAdicComplete I N]`.
- `AdicCompletion.ofPowSMul`: the map from the completion of `I ^ n • ⊤` to `AdicCompletion I M`.
- `AdicCompletion.ofValEqZero`: the element of the completion of `I ^ n • ⊤` that maps to an `x` with `x.val n = 0`.
- `AdicCompletion.pow_smul_top_eq_ker_eval`: for `I.FG`, the submodule `I ^ n • ⊤` of the completion is the kernel of `AdicCompletion.eval I M n`.
- `AdicCompletion.map_surjective`: `AdicCompletion.map I f` is surjective when `f` is.
- `AdicCompletion.map_injective`: `AdicCompletion.map I f` is injective when `f` is, for `[IsNoetherianRing R] [Module.Finite R N]`.
- `AdicCompletion.piEquivOfFintype`: the completion of a finite product is the product of the completions, as an `AdicCompletion I R`-linear equivalence.
- `AdicCompletion.maximalIdeal_eq_map_of_fg`: the maximal ideal of the completion is the image of the maximal ideal of `R`.
- `AdicCompletion.isAdicComplete_of_fg`: the completion is complete for its own maximal ideal.
- `AdicCompletion.spanFinrank_maximalIdeal_eq`: the maximal ideals of `R` and of its completion have the same `Submodule.spanFinrank`.
- `IsAdic.isPrecomplete_iff`: for an adic topology, `IsPrecomplete I R ↔ CompleteSpace R`.

The file `Mathlib/RingTheory/AdicCompletion/LocalRing.lean` also has versions for a Noetherian local ring without the finiteness hypothesis, such as `AdicCompletion.maximalIdeal_eq_map`, and `AdicCompletion.residueField_map_bijective_of_fg` for the residue fields. The ring version of the lift, `AdicCompletion.liftRingHom`, is in Section 3.

Common errors of a learner:

- The lift needs the compatibility for all $m \le n$, stated with `AdicCompletion.transitionMap` for `AdicCompletion.lift` and with `Ideal.Quotient.factorPow` for `IsAdicComplete.lift`.
- `AdicCompletion.map_injective` asks for `N` finite, not `M`; over a Noetherian ring the submodule `M` is then finite as well.
- The local ring results complete `R` at its maximal ideal. The completion at a smaller ideal is local only in special cases.

### Exercises

1. (A) Let $N$ be $I$-adically complete and $f, g : M \to N$ linear with $f(x) \equiv g(x) \pmod{I^nN}$ for all $x$ and $n$. Show that $f = g$.
2. (A) Show directly that $\iota_n : (I^nM)^\wedge \to \hat M$ is injective.
3. (A) Compute the maximal ideal of $\mathbb{Z}_p$ and check part 1 of the proposition on local rings.
4. (B) Show that completion preserves surjections without the Noetherian hypothesis, for $R = k[X_1, X_2, \dots]$ and the map $R \to k$ that sends every $X_i$ to $0$, with $I = (X_1, X_2, \dots)$.
5. (B) Let $R$ be a Noetherian local ring with residue field $k$. Show that $\hat R/\mathfrak m^n\hat R \cong R/\mathfrak m^n$ for every $n$, and deduce that $R$ and $\hat R$ have the same Hilbert function $n \mapsto \dim_k \mathfrak m^n/\mathfrak m^{n+1}$.
6. (B) Show that the kernel of $\mathbb{Z}[[X]] \to \mathbb{Z}[X]/(X^n)$ is $X^n\mathbb{Z}[[X]]$, with the description of the kernel of the evaluation.
7. (C) Let $R = \mathbb{Z}$, $I = (p)$ and $M = \bigoplus_{n \ge 1} \mathbb{Z}/p^n$. Show that $\hat M$ is the module of sequences $(x_n)$, $x_n \in \mathbb{Z}/p^n$, such that for each $k$ the element $x_n$ lies in $p^k\mathbb{Z}/p^n$ for all large $n$. Deduce that the map $\hat M \to \prod_n \mathbb{Z}/p^n$ is injective but not surjective.

### Notes and history

The exactness of completion on finite modules over a Noetherian ring and the identification $\hat R \otimes_R M \cong \hat M$ are standard tools of commutative algebra, in Atiyah and Macdonald, Chapter 10, and in Matsumura, Section 8. The fact that the completion of a Noetherian local ring is a complete Noetherian local ring with the same residue field and embedding dimension is the starting point of the Cohen structure theorem for complete local rings.

### Reference

<?reference?>
