---
title: Finite modules in detail
kind: theory
modules:
  - Mathlib.RingTheory.Finiteness.Defs
  - Mathlib.RingTheory.Finiteness.Basic
  - Mathlib.RingTheory.Finiteness.Ideal
  - Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
  - Mathlib.RingTheory.FiniteLength
explains:
  E3: [Module.Finite]
  E2: [Ideal.FG, RingHom.Finite, AlgHom.Finite, IsFiniteLength, Module.FinitePresentation.of_finite_of_finitePresentation, Algebra.FinitePresentation.of_finitePresentation]
  E1: auto
lower:
  Ideal.FG: "the case of Submodule.FG for an ideal seen as a submodule of the ring"
  RingHom.Finite: "the ring map form of Module.Finite: the target is a finite module through the map, see RingHom.finite_algebraMap"
  AlgHom.Finite: "the algebra map form of RingHom.Finite, applied to the underlying ring map"
  IsFiniteLength: "an inductive form of finite length, equal to the Noetherian and Artinian condition by isFiniteLength_iff_isNoetherian_isArtinian"
  Module.FinitePresentation.of_finite_of_finitePresentation: "a comparison of Module.FinitePresentation with Algebra.FinitePresentation for an algebra that is a finite module"
  Algebra.FinitePresentation.of_finitePresentation: "the converse comparison of Module.FinitePresentation.of_finite_of_finitePresentation"
families: []
requires: [V07, V09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Finite modules in detail

### Overview

A module is finite when a finite set generates it. This is the most frequent finiteness hypothesis in commutative algebra. Nakayama's lemma, the Cayley-Hamilton trick, the theory of integral extensions and the theory of dimension all start from it. Section 1 of this chapter lists the library of `Mathlib.RingTheory.Finiteness`. This section gives the full treatment of the class `Module.Finite`: the definition, the reason for its form, the first properties with proofs, examples and exercises.

The section then treats three related notions. A ring map is finite when the target is a finite module over the source. An algebra that is a finite module is finitely presented as a module if and only if it is finitely presented as an algebra. A module has finite length when it has a composition series, and the library gives this notion as an inductive predicate.

The reader needs modules, spans and linear maps from Volume 7, and Noetherian rings from Volume 9.

### Definitions

**Definition (Finite module).** Let $R$ be a semiring and let $M$ be an $R$-module. The module $M$ is *finite* over $R$ if there is a finite subset $S \subseteq M$ with $\operatorname{span}_R S = M$. Equivalently, there are $n \in \mathbb{N}$ and $m_1, \dots, m_n \in M$ such that each $m \in M$ is $\sum_{i=1}^n r_im_i$ for some $r_1, \dots, r_n \in R$.

::: mathlib
`Module.Finite` · `Mathlib.RingTheory.Finiteness.Defs`

The class `Module.Finite R M` says that the top submodule of $M$ is finitely generated. The lemma `Module.finite_def` gives the equivalence with `(⊤ : Submodule R M).FG`, and `Module.Finite.exists_fin` gives a generating family indexed by `Fin n`.

<?decl Module.Finite?>
:::

The word "finite" in this definition is about generation and not about the number of elements. The module $\mathbb{Z}$ over $\mathbb{Z}$ is finite, and it has infinitely many elements. In the other direction, a module with finitely many elements is finite over each ring, by the instance `Module.Finite.of_finite`, because the set of all elements generates.

*Motivation.* A finite module is the image of a free module of finite rank. If $m_1, \dots, m_n$ generate $M$, then the map $R^n \to M$, $(r_i) \mapsto \sum_i r_im_i$, is surjective. So a statement about $M$ often reduces to a statement about matrices over $R$. This is the source of the determinant trick: an endomorphism $\varphi$ of $M$ satisfies a monic polynomial, because $\varphi(m_i) = \sum_j a_{ij}m_j$ gives the matrix identity $(\varphi I - A)m = 0$, and multiplication by the adjugate gives $\det(\varphi I - A) = 0$ on $M$. Nakayama's lemma and the integrality of finite algebras both come from this argument.

The definition uses a set and not a list, so it has no preferred order of generators. It also asks for nothing about relations. A module with finitely many generators and finitely many relations is *finitely presented*, `Module.FinitePresentation`, and this is a stronger condition in general.

The class has a version for submodules. A submodule $N \subseteq M$ is finitely generated, `Submodule.FG N`, when $N = \operatorname{span}_R S$ for a finite set $S$. The lemma `Module.Finite.iff_fg` says that `Module.Finite R N` holds for the subtype of $N$ if and only if `N.FG`. An ideal is a submodule of the ring, and the same notion for ideals has its own name.

**Definition (Finitely generated ideal).** An ideal $I$ of a semiring $R$ is finitely generated, `Ideal.FG I`, if it is finitely generated as a submodule of $R$.

The definition is used through the lemmas for `Submodule.FG`. The image of a finitely generated ideal under a ring map generates a finitely generated ideal, `Ideal.FG.map`, and in a Noetherian ring every ideal is finitely generated.

- `Ideal.FG`: an ideal $I$ is finitely generated when it is so as a submodule of $R$.

**Definition (Finite ring map).** A ring map $f : A \to B$ of commutative rings is *finite*, `RingHom.Finite f`, if $B$ is a finite $A$-module for the action $a \cdot b = f(a)b$. An algebra map $g : A \to B$ over $R$ is finite, `AlgHom.Finite g`, if its underlying ring map is finite.

These definitions let a statement about finiteness move along a ring map without the choice of an `Algebra` instance. The lemma `RingHom.finite_algebraMap` says that `(algebraMap A B).Finite` is equivalent to `Module.Finite A B`.

- `RingHom.Finite`: the ring map form of `Module.Finite`, defined with the algebra structure that the map gives.
- `AlgHom.Finite`: the same condition for an algebra map, applied to the underlying ring map.

**Definition (Module of finite length).** Let $R$ be a ring. The predicate `IsFiniteLength R M` is the smallest predicate on $R$-modules with these two properties. A module with at most one element has finite length. If $N \subseteq M$ is a submodule of finite length and $M/N$ is a simple module, then $M$ has finite length.

So $M$ has finite length if and only if there is a chain $0 = M_0 \subset M_1 \subset \dots \subset M_k = M$ of submodules with each $M_i/M_{i-1}$ simple. The library proves this form as `isFiniteLength_iff_exists_compositionSeries`, and it uses the inductive form to prove results by induction on the chain.

- `IsFiniteLength`: the inductive definition of a module of finite length, with the constructors `IsFiniteLength.of_subsingleton` and `IsFiniteLength.of_simple_quotient`.

### Theorems and proofs

The first properties of `Module.Finite` say that the class passes to images, to finite products, to tensor products and to base change. Section 1 of this chapter proves the passage to towers, `Module.Finite.trans`, and to extensions, `Module.Finite.of_exact`.

**Proposition (Images).** Let $\sigma : R \to S$ be a ring map, let $M$ be a finite $R$-module, and let $f : M \to P$ be a surjective $\sigma$-semilinear map to an $S$-module $P$. Then $P$ is a finite $S$-module.

*Proof.* Let $m_1, \dots, m_n$ generate $M$. Each $p \in P$ is $f(m)$ for some $m = \sum_i r_im_i$, and then $p = \sum_i \sigma(r_i)f(m_i)$. So $f(m_1), \dots, f(m_n)$ generate $P$ over $S$. $\square$

In Mathlib this is `Module.Finite.of_surjective`. The case of the identity of $R$ gives the instance `Module.Finite.quotient` for a quotient $M/N$, and the case of a linear equivalence gives `Module.Finite.equiv`.

**Proposition (Products, tensor products and base change).** Let $R$ be a commutative semiring, and let $M$ and $N$ be finite $R$-modules. Then $M \times N$ and $M \otimes_R N$ are finite $R$-modules. For an $R$-algebra $A$, the $A$-module $A \otimes_R M$ is finite.

*Proof.* Let $m_1, \dots, m_n$ generate $M$ and let $n_1, \dots, n_k$ generate $N$. The elements $(m_i, 0)$ and $(0, n_j)$ generate $M \times N$, because $(m, n) = (m, 0) + (0, n)$. The pure tensors generate $M \otimes_R N$, and $m \otimes n = \sum_{i,j} r_is_j\,(m_i \otimes n_j)$ when $m = \sum_i r_im_i$ and $n = \sum_j s_jn_j$, so the $m_i \otimes n_j$ generate. In the same way $a \otimes m = \sum_i a r_i\,(1 \otimes m_i)$, so the $1 \otimes m_i$ generate $A \otimes_R M$ over $A$. $\square$

The instances are `Module.Finite.prod`, `Module.Finite.pi` for a finite family, `Module.Finite.tensorProduct` and `Module.Finite.base_change`. With them, type class search finds the finiteness of most modules that the user builds from finite ones.

**Proposition (Larger ring of scalars).** Let $R \to A$ be a map of semirings, and let $M$ be an $A$-module with a compatible $R$-module structure. If $M$ is finite over $R$, then $M$ is finite over $A$.

*Proof.* A set that generates $M$ over $R$ also generates $M$ over $A$, because each $R$-combination is an $A$-combination with the images of the coefficients. $\square$

This is `Module.Finite.of_restrictScalars_finite`. The converse is false: $\mathbb{R}$ is finite over $\mathbb{R}$, and it is not finite over $\mathbb{Q}$, because a finitely generated $\mathbb{Q}$-vector space is countable.

**Proposition (Bases of a finite module).** Let $R$ be a nontrivial semiring, and let $M$ be a finite $R$-module with a basis $(b_i)_{i \in \iota}$. Then $\iota$ is finite.

*Proof.* Let $S$ be a finite generating set of $M$. Each $s \in S$ is a combination of finitely many $b_i$, so there is a finite set $J \subseteq \iota$ with $S \subseteq \operatorname{span}(b_j)_{j \in J}$, and thus $M = \operatorname{span}(b_j)_{j \in J}$. If $i \notin J$, then $b_i$ is a combination of the $b_j$ with $j \in J$, and the $i$-th coordinate gives $1 = 0$ in $R$. This is false since $R$ is nontrivial, so $\iota = J$ is finite. $\square$

This is `Module.Finite.finite_basis`. Section 1 records the companion `Module.not_finite_of_infinite_basis`.

**Proposition (Submodules over a Noetherian module).** Let $f : M \to N$ be an injective linear map, and let $N$ be a Noetherian module. Then $M$ is finite. In particular, over a Noetherian ring $R$, each submodule of a finite $R$-module is finite.

*Proof.* Every submodule of a Noetherian module is finitely generated, so the image $f(M)$ is finitely generated. The map $f$ is a linear equivalence from $M$ to $f(M)$, so $M$ is finite. For the second claim, a finite module over a Noetherian ring is Noetherian, by Volume 9, and the inclusion of a submodule is injective. $\square$

This is `Module.Finite.of_injective`. Without the Noetherian hypothesis the claim is false, see Example 3 below.

**Proposition (Finite ring maps).** Let $f : A \to B$ and $g : B \to C$ be ring maps of commutative rings. If $f$ and $g$ are finite, then $g \circ f$ is finite. If $g \circ f$ is finite, then $g$ is finite.

*Proof.* The first claim is the tower property `Module.Finite.trans` for $A \to B \to C$. For the second claim, the action of $A$ on $C$ through $g \circ f$ is the action of $B$ restricted along $f$, so a set that generates $C$ over $A$ generates $C$ over $B$, by the proposition on a larger ring of scalars. $\square$

The library names are `RingHom.Finite.comp` and `RingHom.Finite.of_comp_finite`, with `RingHom.Finite.id` for the identity and `AlgHom.Finite.comp` for algebra maps.

The next two results compare two notions of finite presentation for an algebra $S$ that is a finite module. Section 2 of this chapter and Section 4 treat `Algebra.FinitePresentation`. A module is finitely presented, `Module.FinitePresentation`, when it is the quotient of $R^n$ by a finitely generated submodule.

**Proposition (Module presentation gives algebra presentation).** Let $R$ be a commutative ring and let $S$ be a commutative $R$-algebra. If $S$ is finitely presented as an $R$-module, then $S$ is finitely presented as an $R$-algebra.

*Proof.* Let $s_1, \dots, s_m$ generate $S$ as an $R$-module, and let $\varphi : P = R[X_1, \dots, X_m] \to S$ send $X_k$ to $s_k$; it is surjective. Write $s_is_j = \sum_k c_{ijk}s_k$ and $1 = \sum_k e_ks_k$, and let $J \subseteq \ker\varphi$ be the ideal generated by the finitely many elements $X_iX_j - \sum_k c_{ijk}X_k$ and $1 - \sum_k e_kX_k$. In $P/J$ each monomial is an $R$-combination of the classes of the $X_k$, by induction on the degree, so $P/J$ is a finite $R$-module. The map $P/J \to S$ is a surjection from a finite module onto a finitely presented module, so its kernel $\ker\varphi/J$ is a finitely generated $R$-module, by `Module.FinitePresentation.fg_ker`. Lifts of its generators together with the generators of $J$ generate $\ker\varphi$ as an ideal. $\square$

::: mathlib
`Algebra.FinitePresentation.of_finitePresentation` · `Mathlib.RingTheory.Finiteness.ModuleFinitePresentation`

An instance: if `Module.FinitePresentation R S` holds for a commutative $R$-algebra $S$, then `Algebra.FinitePresentation R S` holds.

<?decl Algebra.FinitePresentation.of_finitePresentation?>
:::

**Proposition (Algebra presentation gives module presentation).** Let $R$ be a commutative ring and let $S$ be a commutative $R$-algebra that is a finite $R$-module. If $S$ is finitely presented as an $R$-algebra, then $S$ is finitely presented as an $R$-module.

*Proof.* Write $S = P/I$ with $P = R[X_1, \dots, X_n]$ and $I$ a finitely generated ideal, and let $x_i$ be the class of $X_i$. Since $S$ is a finite $R$-module, each $x_i$ is integral over $R$, by `Algebra.IsIntegral.of_finite`, so there is a monic $f_i \in R[T]$ of degree $d_i$ with $f_i(x_i) = 0$, and then $f_i(X_i) \in I$. The ring $P' = P/(f_1(X_1), \dots, f_n(X_n))$ is a free $R$-module with basis the classes of the monomials $X_1^{a_1}\cdots X_n^{a_n}$ with $a_i < d_i$, by division by the monic $f_i$ one variable at a time. The image $I'$ of $I$ in $P'$ is generated as an ideal by finitely many $g_1, \dots, g_k$, so as an $R$-module it is generated by the finitely many products of the basis monomials with the $g_j$. So $S = P'/I'$ is the quotient of a free module of finite rank by a finitely generated submodule. $\square$

::: mathlib
`Module.FinitePresentation.of_finite_of_finitePresentation` · `Mathlib.RingTheory.Finiteness.ModuleFinitePresentation`

If `Module.Finite R S` and `Algebra.FinitePresentation R S` hold, then `Module.FinitePresentation R S` holds.

<?decl Module.FinitePresentation.of_finite_of_finitePresentation?>
:::

Over a Noetherian ring every finite module is finitely presented, so the two results matter for a general base ring. They are used in the theory of finite étale algebras, where an algebra must be finite and finitely presented in both senses.

For modules of finite length, Section 1 of this chapter states `isFiniteLength_iff_isNoetherian_isArtinian`: a module has finite length if and only if it is Noetherian and Artinian. In particular, a module of finite length is finite.

### Examples

**Example.** The ring $\mathbb{Z}[i] = \{a + bi : a, b \in \mathbb{Z}\}$ is a finite $\mathbb{Z}$-module, generated by $1$ and $i$. So the inclusion $\mathbb{Z} \to \mathbb{Z}[i]$ is a finite ring map. More generally, for a monic $f \in R[X]$ of degree $d$, the ring $R[X]/(f)$ is a free $R$-module with basis $1, X, \dots, X^{d-1}$, so it is finite over $R$.

**Example.** The polynomial ring $R[X]$ over a nontrivial commutative ring $R$ is not a finite $R$-module. It is free with the basis $1, X, X^2, \dots$, and this basis is infinite, so `Module.Finite.finite_basis` excludes finiteness. The rational numbers $\mathbb{Q}$ are not a finite $\mathbb{Z}$-module either. If $a_1/b, \dots, a_n/b$ generated $\mathbb{Q}$ with a common denominator $b$, then each element of $\mathbb{Q}$ would have the form $c/b$ with $c \in \mathbb{Z}$, and $1/(2b)$ does not have this form.

**Example.** Let $R = k[X_1, X_2, \dots]$ be the polynomial ring over a field $k$ in countably many variables. The module $R$ is finite over $R$, generated by $1$. The ideal $I = (X_1, X_2, \dots)$ is a submodule, and it is not finitely generated: finitely many elements of $I$ use only finitely many variables $X_1, \dots, X_N$, so they lie in the ideal $(X_1, \dots, X_N)$, which does not contain $X_{N+1}$. So `Ideal.FG I` is false, and a submodule of a finite module need not be finite.

**Example.** A finite abelian group $G$ is a finite $\mathbb{Z}$-module by `Module.Finite.of_finite`. It also has finite length: a chain of subgroups with quotients of prime order exists by induction on $|G|$, and the length is the number of prime factors of $|G|$, counted with multiplicity. The group $\mathbb{Z}$ is a finite $\mathbb{Z}$-module and does not have finite length, because the chain $\mathbb{Z} \supset 2\mathbb{Z} \supset 4\mathbb{Z} \supset \cdots$ shows that it is not Artinian.

### The library around it

- `Module.finite_def`: `Module.Finite R M` is equivalent to the finite generation of the top submodule.
- `Module.Finite.exists_fin`: a finite module has a generating family indexed by `Fin n`.
- `Module.Finite.iff_fg`: a submodule is finite as a module if and only if it is finitely generated.
- `Module.Finite.of_surjective`: a semilinear image of a finite module is finite.
- `Module.Finite.of_restrictScalars_finite`: finiteness over a smaller ring gives finiteness over a larger ring.
- `Module.Finite.finite_basis`: a basis of a finite module over a nontrivial ring is finite.
- `Module.Finite.of_injective`: a module with an injective map to a Noetherian module is finite.
- `Module.Finite.base_change`: the base change of a finite module is finite.
- `Module.Finite.of_finite`: a module with finitely many elements is finite.
- `Ideal.FG.map`: the image of a finitely generated ideal generates a finitely generated ideal.
- `RingHom.finite_algebraMap`: the algebra map is finite if and only if the algebra is a finite module.
- `RingHom.Finite.comp` and `RingHom.Finite.of_comp_finite`: composition of finite ring maps, and the right factor of a finite composite.
- `isFiniteLength_iff_exists_compositionSeries`: finite length is the existence of a composition series.

### Exercises

1. (A) Show that $\mathbb{Z}[\sqrt{2}]$ is a finite $\mathbb{Z}$-module, and give a generating set with two elements.
2. (A) Let $M$ be a finite $R$-module and let $I$ be an ideal of $R$. Show that $M/IM$ is a finite $R/I$-module.
3. (A) Show that $\mathbb{Z}/n\mathbb{Z}$ is a finite $\mathbb{Z}$-module of finite length, and compute its length for $n = 12$.
4. (B) Let $f : A \to B$ be a surjective ring map. Show that `RingHom.Finite f` holds.
5. (B) Show that the ring map $k[X] \to k[X, Y]/(Y^2 - X)$ is finite, and that $k[X] \to k[X, Y]/(XY - 1)$ is not finite.
6. (B) Let $M$ be a finite $R$-module and let $\varphi : M \to M$ be $R$-linear. Use the determinant trick of the Overview to show that $\varphi$ satisfies a monic polynomial with coefficients in $R$.
7. (C) Let $R$ be a commutative ring and let $M$ be a finite $R$-module with $IM = M$ for an ideal $I$. Show that there is $a \in 1 + I$ with $aM = 0$.
8. (C) Give an $R$-algebra $S$ that is a finite $R$-module and is not finitely presented as an $R$-module. Use a non-Noetherian ring $R$ and a quotient $R/I$.

### Notes and history

The determinant trick and Nakayama's lemma are the classical tools for finite modules, and the standard texts present them in this order. In Mathlib the class `Module.Finite` works over a semiring, so it applies to modules over $\mathbb{N}$ and to ideals of semirings. The ring map forms `RingHom.Finite` and `AlgHom.Finite` exist because many constructions in algebraic geometry give ring maps without an `Algebra` instance. The predicate `IsFiniteLength` is inductive, so a proof about modules of finite length can use induction on the composition series.

### Reference

<?reference?>
