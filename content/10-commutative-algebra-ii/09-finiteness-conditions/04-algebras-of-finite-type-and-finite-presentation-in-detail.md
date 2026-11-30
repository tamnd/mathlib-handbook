---
title: Algebras of finite type and finite presentation in detail
kind: theory
modules:
  - Mathlib.RingTheory.FiniteType
  - Mathlib.RingTheory.FinitePresentation
  - Mathlib.RingTheory.EssentialFiniteness
  - Mathlib.RingTheory.Finiteness.FiniteTypeLocal
  - Mathlib.RingTheory.Finiteness.FinitePresentationLocal
  - Mathlib.RingTheory.OrzechProperty
explains:
  E3: [Algebra.FiniteType, Algebra.FinitePresentation]
  E2: [RingHom.FiniteType, AlgHom.FiniteType, RingHom.FinitePresentation, AlgHom.FinitePresentation, Algebra.EssFiniteType.algHom_ext, Algebra.FiniteType.of_span_eq_top_source, Algebra.FinitePresentation.of_span_eq_top_target, CommRing.orzechProperty]
  E1: auto
lower:
  RingHom.FiniteType: "the ring map form of Algebra.FiniteType, linked to it by RingHom.finiteType_algebraMap"
  AlgHom.FiniteType: "the algebra map form of RingHom.FiniteType, applied to the underlying ring map"
  RingHom.FinitePresentation: "the ring map form of Algebra.FinitePresentation, linked to it by RingHom.finitePresentation_algebraMap"
  AlgHom.FinitePresentation: "the algebra map form of RingHom.FinitePresentation, applied to the underlying ring map"
  Algebra.EssFiniteType.algHom_ext: "an extensionality lemma for Algebra.EssFiniteType through its chosen set Algebra.EssFiniteType.finset"
  Algebra.FiniteType.of_span_eq_top_source: "the local criterion on the source, a companion of Algebra.FiniteType.of_span_eq_top_target"
  Algebra.FinitePresentation.of_span_eq_top_target: "the finitely presented form of Algebra.FiniteType.of_span_eq_top_target, proved with Algebra.FinitePresentation.ker_fG_of_surjective"
  CommRing.orzechProperty: "the instance of OrzechProperty for commutative rings, a reduction to IsNoetherian.injective_of_surjective_of_injective"
families: []
requires: [V08, V09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Algebras of finite type and finite presentation in detail

### Overview

An affine variety over a field $k$ is the zero set of finitely many polynomials in finitely many variables. Its ring of functions is a quotient $k[X_1, \dots, X_n]/I$. Two finiteness conditions come from this picture. An algebra is *of finite type* when finitely many elements generate it, so that it is a quotient of a polynomial ring in finitely many variables. It is *finitely presented* when, in addition, finitely many relations are enough, so that the ideal $I$ is finitely generated.

Section 2 of this chapter lists the library of these two classes. This section gives the full treatment of `Algebra.FiniteType` and `Algebra.FinitePresentation`: the definitions, the reasons for their form, the first properties with proofs, examples and exercises. It then treats the ring map forms, the local criteria on an open cover, and the Orzech property, which the library proves in the same module as the finite type results.

The reader needs polynomial rings and quotients from Volume 8 and Volume 9, the finite modules of Section 3, and localization away from an element.

### Definitions

**Definition (Algebra of finite type).** Let $R$ be a commutative semiring and let $A$ be an $R$-algebra. The algebra $A$ is *of finite type* over $R$ if there are $a_1, \dots, a_n \in A$ such that the smallest $R$-subalgebra of $A$ that contains them is $A$. One writes $A = R[a_1, \dots, a_n]$.

::: mathlib
`Algebra.FiniteType` · `Mathlib.RingTheory.FiniteType`

The class `Algebra.FiniteType R A` says that the top subalgebra of $A$ is finitely generated, `(⊤ : Subalgebra R A).FG`. For a commutative algebra, `Algebra.FiniteType.iff_quotient_mvPolynomial''` gives the form with a surjection from `MvPolynomial (Fin n) R`.

<?decl Algebra.FiniteType?>
:::

*Motivation.* For a commutative algebra $A$, the choice of generators $a_1, \dots, a_n$ is the same as a surjective $R$-algebra map $R[X_1, \dots, X_n] \to A$ with $X_i \mapsto a_i$. So $A$ is of finite type if and only if it is a quotient of a polynomial ring in finitely many variables. The geometric meaning is a closed subset of affine $n$-space. The condition is the hypothesis of the Nullstellensatz, of Noether normalization and of the dimension theory of algebras over a field.

The first properties follow from the description by generators. A polynomial ring $R[X_1, \dots, X_n]$ is of finite type, an image of an algebra of finite type is of finite type, and finite type over finite type is finite type. A finite module is of finite type, by the first proposition below. Over a Noetherian ring an algebra of finite type is a Noetherian ring, by the Hilbert basis theorem.

**Definition (Finitely presented algebra).** Let $R$ be a commutative semiring and let $A$ be an $R$-algebra. The algebra $A$ is *finitely presented* over $R$ if there are $n \in \mathbb{N}$ and a surjective $R$-algebra map $f : R[X_1, \dots, X_n] \to A$ whose kernel is a finitely generated ideal. Equivalently, $A \cong R[X_1, \dots, X_n]/(g_1, \dots, g_k)$ for some polynomials $g_j$.

::: mathlib
`Algebra.FinitePresentation` · `Mathlib.RingTheory.FinitePresentation`

The class `Algebra.FinitePresentation R A` asks for $n$ and a surjection from `MvPolynomial (Fin n) R` onto $A$ whose kernel is finitely generated. The lemma `Algebra.FinitePresentation.iff` gives the form with a quotient by a finitely generated ideal.

<?decl Algebra.FinitePresentation?>
:::

*Motivation.* A finitely presented algebra is given by a finite amount of data: finitely many variables and finitely many polynomial equations. This has two uses. First, each equation has finitely many coefficients, so the algebra comes from an algebra over a finitely generated subring of $R$. This is the base of the limit arguments of algebraic geometry. Second, the maps out of a finitely presented algebra commute with filtered colimits of the target, because a map is the choice of $n$ elements that satisfy $k$ equations. The theory of étale and smooth algebras in Chapter 8 uses finite presentation for these reasons.

The first properties are these. A finitely presented algebra is of finite type, `Algebra.FiniteType.of_finitePresentation`. The polynomial rings are finitely presented, `Algebra.FinitePresentation.polynomial` and `Algebra.FinitePresentation.mvPolynomial`. Over a Noetherian ring the two notions agree, `Algebra.FinitePresentation.of_finiteType`, because every ideal of $R[X_1, \dots, X_n]$ is finitely generated. The condition does not depend on the choice of the generators, by `Algebra.FinitePresentation.ker_fG_of_surjective`, which Section 2 proves.

The ring map forms of the two classes have their own names.

**Definition (Ring maps of finite type and of finite presentation).** A ring map $f : A \to B$ of commutative rings is of finite type, `RingHom.FiniteType f`, if $B$ is of finite type as an $A$-algebra through $f$. It is of finite presentation, `RingHom.FinitePresentation f`, if $B$ is finitely presented as an $A$-algebra through $f$. For an algebra map $g$ over $R$, the conditions `AlgHom.FiniteType g` and `AlgHom.FinitePresentation g` apply these to the underlying ring map.

The ring map forms state the stability results for composition and base change of ring maps without a choice of an `Algebra` instance. The lemmas `RingHom.finiteType_algebraMap` and `RingHom.finitePresentation_algebraMap` move between the two forms.

- `RingHom.FiniteType`: the target is a finitely generated algebra through the ring map.
- `AlgHom.FiniteType`: the condition `RingHom.FiniteType` for the underlying ring map of an algebra map.
- `RingHom.FinitePresentation`: the target is a finitely presented algebra through the ring map.
- `AlgHom.FinitePresentation`: the condition `RingHom.FinitePresentation` for the underlying ring map of an algebra map.

### Theorems and proofs

Section 2 of this chapter proves the tower property `Algebra.FiniteType.trans`, the independence of the presentation `Algebra.FinitePresentation.ker_fG_of_surjective`, and the local criterion on the target for finite type. This part proves the other first properties and the remaining local criteria.

**Proposition (Finite modules are of finite type).** Let $A$ be an $R$-algebra that is a finite $R$-module. Then $A$ is of finite type over $R$.

*Proof.* Let $a_1, \dots, a_n$ generate $A$ as an $R$-module. The subalgebra $R[a_1, \dots, a_n]$ is an $R$-submodule that contains each $a_i$, so it contains their span, which is $A$. $\square$

This is the instance `Module.Finite.finiteType`. The converse is false: $R[X]$ is of finite type over $R$ and, for $R$ nontrivial, it is not a finite $R$-module.

**Proposition (Quotients).** Let $R$ be a commutative ring and let $I$ be an ideal of $R$. The quotient $R/I$ is of finite type over $R$. It is finitely presented over $R$ if and only if $I$ is finitely generated.

*Proof.* The quotient map $R \to R/I$ is surjective, so the empty set generates $R/I$ as an $R$-algebra. If $I$ is finitely generated, then the quotient map is a presentation with no variables and a finitely generated kernel. Conversely, $R$ is finitely presented over $R$, and if $R/I$ is finitely presented, then the kernel $I$ of the surjection $R \to R/I$ is finitely generated, by `Algebra.FinitePresentation.ker_fG_of_surjective`. $\square$

More generally, `Algebra.FinitePresentation.quotient` says that $A/J$ is finitely presented when $A$ is finitely presented and $J$ is a finitely generated ideal.

**Proposition (Localization away from an element).** Let $A$ be a finitely presented $R$-algebra and let $a \in A$. Then $A_a$ is finitely presented over $R$.

*Proof.* The universal property of localization gives $A_a \cong A[T]/(aT - 1)$. The algebra $A[T]$ is finitely presented over $A$, so it is finitely presented over $R$ by `Algebra.FinitePresentation.trans`. The quotient by the single element $aT - 1$ is finitely presented by `Algebra.FinitePresentation.quotient`. $\square$

The library has `IsLocalization.Away.finitePresentation` for the case $A = R$, and `Algebra.FinitePresentation.of_isLocalizationAway` for the general case.

**Lemma (Maps out of an essentially finite type algebra).** Let $S$ be an $R$-algebra essentially of finite type, with the chosen finite set $\sigma \subseteq S$ such that $S$ is a localization of $R[\sigma]$. Let $f, g : S \to T$ be $R$-algebra maps with $f(x) = g(x)$ for all $x \in \sigma$. Then $f = g$.

*Proof.* The maps $f$ and $g$ are $R$-algebra maps that agree on $\sigma$, so they agree on the subalgebra $R[\sigma]$. Each element of $S$ has the form $bu^{-1}$ with $b, u \in R[\sigma]$ and $u$ a unit of $S$. Then $f(bu^{-1}) = f(b)f(u)^{-1} = g(b)g(u)^{-1} = g(bu^{-1})$. $\square$

::: mathlib
`Algebra.EssFiniteType.algHom_ext` · `Mathlib.RingTheory.EssentialFiniteness`

Two $R$-algebra maps out of an algebra essentially of finite type are equal when they agree on the finite set `Algebra.EssFiniteType.finset R S`.

<?decl Algebra.EssFiniteType.algHom_ext?>
:::

**Proposition (Finite type is local on the source).** Let $S$ be an $R$-algebra, and let $s \subseteq R$ be a set that generates the unit ideal of $R$. If $R_r \otimes_R S$ is of finite type over $R_r$ for each $r \in s$, then $S$ is of finite type over $R$.

*Proof.* A finite subset of $s$ generates the unit ideal, so assume that $s$ is finite. For $r \in s$ the algebra $R_r \otimes_R S$ is the localization $S_r$ of $S$ at the image of $r$, and it has finitely many generators $y/r^k$ over $R_r$ with $y \in S$. Let $B \subseteq S$ be the $R$-subalgebra generated by all these numerators $y$. For $t \in S$ and $r \in s$, the image of $t$ in $S_r$ is a polynomial in the generators with coefficients in $R_r$, so $r^Nt \in B$ for a large $N$ that works for all $r \in s$. Since the $r^N$ for $r \in s$ generate the unit ideal of $R$, write $1 = \sum_r c_rr^N$ with $c_r \in R$, and then $t = \sum_r c_r(r^Nt) \in B$. $\square$

::: mathlib
`Algebra.FiniteType.of_span_eq_top_source` · `Mathlib.RingTheory.Finiteness.FiniteTypeLocal`

If `Ideal.span s = ⊤` in $R$ and each base change to `Localization.Away r` for $r \in s$ is of finite type, then `Algebra.FiniteType R S` holds.

<?decl Algebra.FiniteType.of_span_eq_top_source?>
:::

**Proposition (Finite presentation is local on the target).** Let $S$ be an $R$-algebra, and let $s \subseteq S$ be a set that generates the unit ideal of $S$. If $S_x$ is finitely presented over $R$ for each $x \in s$, then $S$ is finitely presented over $R$.

*Proof.* Assume that $s$ is finite. By the finite type case `Algebra.FiniteType.of_span_eq_top_target`, there is a surjection $\varphi : P = R[X_1, \dots, X_n] \to S$; let $I$ be its kernel, choose $p_x \in P$ with $\varphi(p_x) = x$, and choose $i_1, \dots, i_l \in I$ and $a_x \in P$ with $1 = \sum_x a_xp_x + \sum_j i_j$. The localization $P_{p_x}$ is finitely presented over $R$ and maps onto $S_x$ with kernel $I_{p_x}$, so $I_{p_x}$ is finitely generated by `Algebra.FinitePresentation.ker_fG_of_surjective`. Let $I_0 \subseteq I$ be the finitely generated ideal generated by the $i_j$ and by numerators of generators of each $I_{p_x}$, so that each $m \in I$ has $p_x^Nm \in I_0$ for all $x$ and a large $N$. The $p_x^N$ generate the unit ideal modulo $I_0$, so $1 = \sum_x c_xp_x^N + j$ with $j \in I_0$, and $m = \sum_x c_x(p_x^Nm) + jm \in I_0$, so $I = I_0$ is finitely generated. $\square$

::: mathlib
`Algebra.FinitePresentation.of_span_eq_top_target` · `Mathlib.RingTheory.Finiteness.FinitePresentationLocal`

If `Ideal.span s = ⊤` in $S$ and each `Localization.Away x` for $x \in s$ is finitely presented over $R$, then `Algebra.FinitePresentation R S` holds.

<?decl Algebra.FinitePresentation.of_span_eq_top_target?>
:::

The same module of the library proves the Orzech property for every commutative ring. It is a statement about finite modules, and it gives the injectivity of surjective endomorphisms.

**Proposition (Orzech property).** Let $R$ be a commutative ring, let $M$ be a finite $R$-module and let $N \subseteq M$ be a submodule. Each surjective $R$-linear map $f : N \to M$ is injective.

*Proof idea.* Over a Noetherian module the claim is `IsNoetherian.injective_of_surjective_of_injective`, and its proof uses an ascending chain of submodules that stops. For a general $R$, let $m_1, \dots, m_k$ generate $M$, choose $n_j \in N$ with $f(n_j) = m_j$, and write $n_j$ and a given element $n \in \ker f$ as combinations of the $m_i$. The finitely many coefficients generate a subring $R_0 \subseteq R$, which is Noetherian by the Hilbert basis theorem. The $R_0$-span $M_0$ of the $m_i$ is a Noetherian $R_0$-module, $f$ maps the $R_0$-span of the $n_j$ and $n$ onto $M_0$, and the Noetherian case gives $n = 0$. The reduction follows M. Orzech, Onto endomorphisms are isomorphisms, American Mathematical Monthly.

::: mathlib
`CommRing.orzechProperty` · `Mathlib.RingTheory.FiniteType`

An instance: each commutative ring satisfies `OrzechProperty`. The consequence `OrzechProperty.injective_of_surjective_endomorphism` says that a surjective endomorphism of a finite module is injective.

<?decl CommRing.orzechProperty?>
:::

### Examples

**Example.** Let $k$ be a field. The ring $A = k[X, Y]/(Y^2 - X^3)$ of the cuspidal cubic is of finite type over $k$, generated by the classes of $X$ and $Y$. It is finitely presented, with two generators and one relation. Since $k$ is Noetherian, `Algebra.FinitePresentation.of_finiteType` gives the second fact from the first.

**Example.** The ring $\mathbb{Z}[1/2]$ is finitely presented over $\mathbb{Z}$: it is $\mathbb{Z}[T]/(2T - 1)$, the localization away from $2$. It is of finite type, and it is not a finite $\mathbb{Z}$-module, because the denominators of a finite set of elements are bounded.

**Example.** The field $\mathbb{Q}$ is not of finite type over $\mathbb{Z}$. If $\mathbb{Q} = \mathbb{Z}[a_1, \dots, a_n]$, let $d$ be the product of the denominators of the $a_i$. Each element of $\mathbb{Z}[a_1, \dots, a_n]$ is then $c/d^e$ for some $c \in \mathbb{Z}$ and $e \in \mathbb{N}$, and $1/p$ for a prime $p$ that does not divide $d$ does not have this form. Section 2 notes that $\mathbb{Q}$ is still essentially of finite type over $\mathbb{Z}$.

**Example.** The polynomial ring $R = k[X_1, X_2, \dots]$ in countably many variables is not of finite type over $k$. Finitely many polynomials use only the variables $X_1, \dots, X_N$ for some $N$, so they generate a subalgebra of $k[X_1, \dots, X_N]$, which does not contain $X_{N+1}$. Over $R$, the quotient $R/(X_1, X_2, \dots) \cong k$ is of finite type and, by the proposition on quotients, it is not finitely presented over $R$.

**Example.** The inclusion $\mathbb{Z} \to \mathbb{Z}[i]$ is a ring map of finite presentation: $\mathbb{Z}[i] \cong \mathbb{Z}[T]/(T^2 + 1)$. So `RingHom.FinitePresentation` and `RingHom.FiniteType` hold for it. It is also finite, so `Module.FinitePresentation.of_finite_of_finitePresentation` of Section 3 makes $\mathbb{Z}[i]$ a finitely presented $\mathbb{Z}$-module, as the basis $1, i$ shows directly.

### The library around it

- `Algebra.FiniteType.iff_quotient_mvPolynomial''`: an algebra is of finite type if and only if a polynomial ring in finitely many variables maps onto it.
- `Algebra.FinitePresentation.iff`: an algebra is finitely presented if and only if it is a quotient of a polynomial ring in finitely many variables by a finitely generated ideal.
- `Algebra.FiniteType.of_finitePresentation`: finite presentation implies finite type.
- `Algebra.FinitePresentation.of_finiteType`: over a Noetherian ring, finite type and finite presentation agree.
- `Module.Finite.finiteType`: a finite module is of finite type.
- `Algebra.FinitePresentation.quotient`: the quotient by a finitely generated ideal of a finitely presented algebra is finitely presented.
- `Algebra.FinitePresentation.of_isLocalizationAway`: a localization away from an element of a finitely presented algebra is finitely presented.
- `Algebra.FinitePresentation.trans`: finitely presented over finitely presented is finitely presented.
- `RingHom.finiteType_algebraMap` and `RingHom.finitePresentation_algebraMap`: the algebra map has the ring map property if and only if the algebra has the property.
- `RingHom.FiniteType.comp` and `RingHom.FinitePresentation.comp`: the ring map properties are stable under composition.
- `OrzechProperty.injective_of_surjective_endomorphism`: a surjective endomorphism of a finite module over a ring with the Orzech property is injective.

### Exercises

1. (A) Show that $k[X, Y]/(XY - 1)$ is of finite type and finitely presented over a field $k$, and that it is isomorphic to the localization $k[X]_X$.
2. (A) Show that a quotient of an algebra of finite type is of finite type. Give the Lean name of the result.
3. (B) Show that $\mathbb{Z}[1/p : p \text{ prime}] = \mathbb{Q}$ is not of finite type over $\mathbb{Z}$, and show that $\mathbb{Z}[1/6]$ is of finite type.
4. (B) Let $A$ be a finitely presented $R$-algebra and let $J \subseteq A$ be an ideal such that $A/J$ is finitely presented over $R$. Show that $J$ is finitely generated.
5. (B) Let $M$ be a finite module over a commutative ring and let $f : M \to M$ be surjective. Prove that $f$ is injective with the determinant trick: view $M$ as a module over $R[T]$ with $T$ acting by $f$, and apply Nakayama's lemma to the ideal $(T)$.
6. (C) Let $R \to S$ be a ring map and let $f_1, \dots, f_n \in S$ generate the unit ideal. Show that $S$ is of finite type over $R$ if and only if each $S_{f_i}$ is, and compare the proof with the proof for finite presentation above.
7. (C) Give an algebra of finite type over a non-Noetherian ring $R$ that is a finitely presented $R$-module but is not finitely presented as an algebra, or prove that no such algebra exists. Use Section 3.

### Notes and history

The two conditions are the algebraic side of the finiteness conditions of algebraic geometry: a morphism of affine schemes is locally of finite type, or locally of finite presentation, when the ring map has the matching property. Finite presentation is the condition that survives the passage to a limit of rings, and this is why the definitions of étale and smooth algebras in Chapter 8 include it. In Mathlib the classes work over a commutative semiring, the ring map forms are separate definitions, and the local criteria on an open cover give the properties `RingHom.OfLocalizationSpanTarget` for these ring map forms in Chapter 12. The Orzech property is in the same module of the library because its proof uses the Hilbert basis theorem for finitely generated subrings.

### Reference

<?reference?>
