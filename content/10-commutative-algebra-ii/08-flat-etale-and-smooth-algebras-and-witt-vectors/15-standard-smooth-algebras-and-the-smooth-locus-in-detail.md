---
title: Standard smooth algebras and the smooth locus in detail
kind: theory
modules:
  - Mathlib.RingTheory.Smooth.StandardSmooth
  - Mathlib.RingTheory.Smooth.StandardSmoothOfFree
  - Mathlib.RingTheory.Smooth.Locus
  - Mathlib.RingTheory.Smooth.Fiber
  - Mathlib.RingTheory.Smooth.Pi
  - Mathlib.RingTheory.Smooth.Kaehler
  - Mathlib.RingTheory.Smooth.IntegralClosure
explains:
  E2: [Algebra.IsStandardSmooth.finitePresentation, Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial, Algebra.IsStandardSmooth.localization_away, Algebra.IsStandardSmooth.baseChange, Algebra.IsStandardSmooth.trans, Algebra.IsStandardSmooth.relativeDimension, Algebra.IsSmoothAt.exists_notMem_isStandardSmooth, Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero, Algebra.isOpen_smoothLocus, Algebra.basicOpen_subset_smoothLocus_iff, Algebra.smoothLocus_eq_univ_iff, Algebra.FormallySmooth.of_formallySmooth_residueField_tensor, Algebra.Etale.of_formallyUnramified_of_flat, Algebra.FormallySmooth.pi_iff, retractionKerCotangentToTensorEquivSection, TensorProduct.toIntegralClosure, TensorProduct.toIntegralClosure_injective_of_flat, TensorProduct.toIntegralClosure_bijective_of_isLocalization, TensorProduct.toIntegralClosure_mvPolynomial_bijective]
  E1: auto
lower:
  Algebra.IsStandardSmooth.finitePresentation: "an instance that follows at once from the finite presentation in the definition of Algebra.IsStandardSmooth"
  Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial: "the base example of Algebra.IsStandardSmoothOfRelativeDimension, with the presentation Algebra.PreSubmersivePresentation.mvPolynomial"
  Algebra.IsStandardSmooth.localization_away: "the second base example of Algebra.IsStandardSmooth, with Jacobian r"
  Algebra.IsStandardSmooth.baseChange: "the stability of Algebra.IsStandardSmooth under base change, from Algebra.SubmersivePresentation.baseChange"
  Algebra.IsStandardSmooth.trans: "the stability of Algebra.IsStandardSmooth under composition, from the product formula Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian"
  Algebra.IsStandardSmooth.relativeDimension: "the API of Algebra.IsStandardSmooth: the number that Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential identifies with the rank of the differentials"
  Algebra.IsSmoothAt.exists_notMem_isStandardSmooth: "the pointwise form of Algebra.Smooth.exists_span_eq_top_isStandardSmooth"
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero: "the case of relative dimension zero of Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential"
  Algebra.isOpen_smoothLocus: "a consequence of Algebra.smoothLocus_eq_compl_support_inter and Module.isOpen_freeLocus"
  Algebra.basicOpen_subset_smoothLocus_iff: "the API of the definition Algebra.smoothLocus: it tests the locus on a basic open set"
  Algebra.smoothLocus_eq_univ_iff: "the case f = 1 of Algebra.basicOpen_subset_smoothLocus_iff"
  Algebra.FormallySmooth.of_formallySmooth_residueField_tensor: "the local form of the fiber criterion Algebra.Smooth.of_formallySmooth_fiber"
  Algebra.Etale.of_formallyUnramified_of_flat: "a corollary of the fiber criterion Algebra.Smooth.of_formallySmooth_fiber and Algebra.FormallyEtale.iff_formallyUnramified_of_field"
  Algebra.FormallySmooth.pi_iff: "the stability of Algebra.FormallySmooth under finite products, a companion of Algebra.FormallyEtale.pi_iff"
  retractionKerCotangentToTensorEquivSection: "the form of retractionKerToTensorEquivSection for P/I^2, through tensorKaehlerQuotKerSqEquiv"
  TensorProduct.toIntegralClosure: "the comparison map of TensorProduct.toIntegralClosure_bijective_of_smooth, a special construction for integral closure"
  TensorProduct.toIntegralClosure_injective_of_flat: "the injective half of TensorProduct.toIntegralClosure_bijective_of_smooth, valid for any flat algebra"
  TensorProduct.toIntegralClosure_bijective_of_isLocalization: "a base case of TensorProduct.toIntegralClosure_bijective_of_smooth, from the localization of integral closure"
  TensorProduct.toIntegralClosure_mvPolynomial_bijective: "a base case of TensorProduct.toIntegralClosure_bijective_of_smooth, for polynomial rings"
families: []
requires: [V10.C02, V10.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Standard smooth algebras and the smooth locus in detail

### Overview

Section 8 lists the library of standard smooth algebras and of the smooth locus. This section gives the proofs of the main facts in that list, in four groups.

1. Standard smooth algebras: the first examples, base change, composition, the relative dimension, and the local structure theorem that each smooth algebra is standard smooth near each point. In relative dimension zero, standard smooth is the same as étale.
2. The smooth locus: it is open, and it can be tested on basic open sets.
3. The fiber criterion in local form, its consequence for unramified algebras, and finite products.
4. Smooth base change and integral closure.

Throughout, $R$ is a ring and $S$ an $R$-algebra. Section 6 gives the naive cotangent complex and its first homology $H_1(L_{S/R})$, and Section 14 writes it in coordinates.

### Definitions

Recall from Section 7 and Section 14 that a submersive presentation of $S$ is a finite presentation $R[X_i : i \in \iota] \to S$ with relations $f_j$, $j \in \sigma$, and an injective selection $m : \sigma \to \iota$, such that the Jacobian $\det(\partial f_j / \partial X_{m(i)})$ is a unit in $S$. The algebra $S$ is standard smooth if it has a submersive presentation (Section 8).

**Definition (Relative dimension).** Let $S$ be standard smooth over $R$. Its relative dimension is $\lvert \iota \rvert - \lvert \sigma \rvert$ for a submersive presentation.

The relative dimension does not depend on the presentation when $S \ne 0$: by Section 8, $\Omega_{S/R}$ is free with basis $dx_i$ for $i \notin m(\sigma)$, so the relative dimension is the rank of $\Omega_{S/R}$. In Mathlib the definition is `Algebra.IsStandardSmooth.relativeDimension`, and `Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential` gives the rank.

**Definition (Comparison map for integral closure).** Let $B$ be an $R$-algebra and $\overline R^B$ the integral closure of $R$ in $B$. For an $R$-algebra $S$, the comparison map is the $S$-algebra map
$$S \otimes_R \overline R^B \longrightarrow \overline S^{S \otimes_R B}, \quad s \otimes b \mapsto s \otimes b.$$
It is well defined, since $1 \otimes b$ is integral over $S$ when $b$ is integral over $R$.

The question is whether integral closure commutes with base change. It does not in general, but it does for a smooth $S$ (Section 8). This is the base of the result that normalization commutes with smooth base change.

::: mathlib
`TensorProduct.toIntegralClosure` · `Mathlib.RingTheory.Smooth.IntegralClosure`

`TensorProduct.toIntegralClosure R S B` is the map `S ⊗[R] integralClosure R B →ₐ[S] integralClosure S (S ⊗[R] B)`. It is injective for a flat $S$ and bijective for a smooth $S$.

<?decl TensorProduct.toIntegralClosure?>
:::

### Theorems and proofs

#### First examples and stability

**Proposition.** A standard smooth algebra is of finite presentation.

*Proof.* A submersive presentation has finitely many variables and finitely many relations, and the relations generate the kernel. $\square$

**Proposition.** The polynomial ring $R[X_1, \dots, X_n]$ is standard smooth of relative dimension $n$. For $r \in R$, the localization $R_r$ is standard smooth of relative dimension $0$.

*Proof.* For the polynomial ring, take the presentation with no relations. Its Jacobi matrix is empty, so the Jacobian is $1$, and the dimension is $n - 0$. For $R_r = R[X]/(rX - 1)$, select $X$ for the relation $rX - 1$. The Jacobian is $r$, which is a unit in $R_r$, and the dimension is $1 - 1 = 0$. $\square$

**Proposition.** Let $S$ be standard smooth over $R$.

1. For each $R$-algebra $T$, the algebra $T \otimes_R S$ is standard smooth over $T$.
2. If $U$ is standard smooth over $S$, then $U$ is standard smooth over $R$.

*Proof.* (1) Apply $T \otimes_R -$ to a submersive presentation. The result is a presentation of $T \otimes_R S$ over $T$ with the same variables and the images of the relations, since the tensor product is right exact. Partial derivatives commute with the change of coefficients, so the new Jacobian is $1 \otimes J$, which is a unit. (2) Compose a submersive presentation of $S$ over $R$ with one of $U$ over $S$. By Section 7, the composite is a presentation, and its Jacobian is the product of the two Jacobians in $U$. A product of units is a unit. $\square$

In Mathlib these are the instance `Algebra.IsStandardSmooth.finitePresentation`, the results `Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial` and `Algebra.IsStandardSmooth.localization_away`, the instance `Algebra.IsStandardSmooth.baseChange` and the result `Algebra.IsStandardSmooth.trans`.

#### Smooth algebras are locally standard smooth

**Theorem.** Let $S$ be of finite presentation over $R$, and let $\mathfrak q$ be a prime of $S$ at which $S$ is smooth. Then there is $f \notin \mathfrak q$ such that $S_f$ is standard smooth over $R$.

*Proof.* The module $\Omega_{S/R}$ is finitely presented over $S$, and $(\Omega_{S/R})_{\mathfrak q}$ is projective over the local ring $S_{\mathfrak q}$, so it is free. Choose $s_1, \dots, s_n \in S$ such that the $ds_i$ form a basis of $(\Omega_{S/R})_{\mathfrak q}$. A map between finitely presented modules that is an isomorphism at $\mathfrak q$ is an isomorphism on some $D(g)$ with $g \notin \mathfrak q$. So the $ds_i$ form a basis of $\Omega_{S_g/R}$. The module $H_1(L_{S/R})$ is finitely generated and vanishes at $\mathfrak q$, so it vanishes on some $D(h)$ with $h \notin \mathfrak q$, and $H_1$ localizes (Section 13). For $f = gh$, the algebra $S_f$ has $H_1 = 0$ and a basis $ds_i$ of its differentials. By the criterion of Section 8, `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential`, $S_f$ is standard smooth. $\square$

This is `Algebra.IsSmoothAt.exists_notMem_isStandardSmooth`. A finite number of such $f$ cover $\operatorname{Spec} S$, which gives `Algebra.Smooth.exists_span_eq_top_isStandardSmooth`.

**Corollary.** An $R$-algebra $S$ is étale if and only if it is standard smooth of relative dimension $0$.

*Proof.* If $S$ is étale, then $H_1(L_{S/R}) = 0$ and $\Omega_{S/R} = 0$. The empty family is a basis of $\Omega_{S/R}$, so the criterion of Section 8 gives a submersive presentation with as many relations as variables. Conversely, a standard smooth algebra is smooth, and in relative dimension $0$ its differentials are free of rank $0$, so $\Omega_{S/R} = 0$. A smooth algebra with $\Omega_{S/R} = 0$ is unramified, and so it is étale. $\square$

The corollary is `Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero`. Together with the theorem, it says that each étale algebra is, near each point, of the form $R[X_1, \dots, X_n]/(f_1, \dots, f_n)$ with an invertible Jacobian determinant.

#### The smooth locus

The smooth locus of an $R$-algebra $A$ is the set of primes $\mathfrak q$ with $A_{\mathfrak q}$ formally smooth over $R$ (Section 8).

**Proposition.** Let $A$ be of finite presentation over $R$. Then the smooth locus is open. For $f \in A$, the basic open set $D(f)$ lies in the smooth locus if and only if $A_f$ is formally smooth. In particular the locus is all of $\operatorname{Spec} A$ if and only if $A$ is formally smooth.

*Proof.* By Section 2, a ring $B$ is formally smooth over $R$ if and only if $H_1(L_{B/R}) = 0$ and $\Omega_{B/R}$ is projective. The modules $\Omega$ and $H_1$ localize (Section 13). So the locus is the set of primes outside the support of $H_1(L_{A/R})$ at which $\Omega_{A/R}$ is free, which is `Algebra.smoothLocus_eq_compl_support_inter`. The module $H_1(L_{A/R})$ is finitely generated, so its support is closed. The module $\Omega_{A/R}$ is finitely presented, so its free locus is open, by `Module.isOpen_freeLocus` of Chapter 12. This gives the openness. For $D(f)$, the module $\Omega_{A_f/R}$ is finitely presented over $A_f$. It is projective if and only if it is free at each prime of $A_f$. In the same way $H_1(L_{A_f/R})$ vanishes if and only if it vanishes at each prime of $A_f$. The primes of $A_f$ are the primes of $D(f)$. The last claim is the case $f = 1$. $\square$

The three statements are `Algebra.isOpen_smoothLocus`, `Algebra.basicOpen_subset_smoothLocus_iff` and `Algebra.smoothLocus_eq_univ_iff`.

#### The fiber criterion, unramified algebras and products

**Theorem (Local fiber criterion).** Let $R \to S$ be a local map of local rings with $S$ flat over $R$, and let $S$ be a localization of a finitely presented $R$-algebra $P$. Let $k$ be the residue field of $R$. If $k \otimes_R S$ is formally smooth over $k$, then $S$ is formally smooth over $R$.

*Proof idea.* Choose a formally smooth $R$-algebra that maps onto $S$ with a finitely generated kernel, as in Section 8. By the local criterion of Section 8, it suffices to show that the cotangent complex stays injective after the tensor product with the residue field $\kappa$ of $S$. Since $S$ is flat over $R$, the kernel $I$ of the presentation satisfies $k \otimes_R I \cong I_k$, the kernel of the presentation of the fiber. So, after $\kappa \otimes -$, the complex of $S$ is the complex of the fiber $k \otimes_R S$. This complex is injective, because the fiber is formally smooth. $\square$

This is `Algebra.FormallySmooth.of_formallySmooth_residueField_tensor`. The global form `Algebra.Smooth.of_formallySmooth_fiber` of Section 8 applies it at each prime.

**Corollary.** Let $S$ be flat, of finite presentation and unramified over $R$. Then $S$ is étale over $R$.

*Proof.* Each fiber $\kappa(\mathfrak p) \otimes_R S$ is unramified over the field $\kappa(\mathfrak p)$, since $\Omega$ commutes with base change. Over a field, an unramified algebra of essentially finite type is étale, by `Algebra.FormallyEtale.iff_formallyUnramified_of_field` of Section 2. So each fiber is formally smooth, and the fiber criterion makes $S$ smooth over $R$. A smooth and unramified algebra is étale. $\square$

This is `Algebra.Etale.of_formallyUnramified_of_flat`. The flatness is needed: $R/I$ is unramified over $R$ for each ideal $I$, and its fibers are fields or zero, but $R/I$ is not étale over $R$ unless $I$ is generated by an idempotent.

**Proposition.** Let $A_1, \dots, A_n$ be $R$-algebras. Then $\prod_i A_i$ is formally smooth over $R$ if and only if each $A_i$ is.

*Proof idea.* An $R$-algebra map $\prod_i A_i \to C$ is the same as a decomposition $C = \prod_i C_i$ by orthogonal idempotents together with maps $A_i \to C_i$. Let $J$ be an ideal of $B$ with $J^2 = 0$. Idempotents of $B/J$ lift uniquely to idempotents of $B$, so a decomposition of $B/J$ lifts to a decomposition of $B$. Then the lifting problem for $\prod_i A_i$ along $B \to B/J$ is the product of the lifting problems for the $A_i$ along $B_i \to B_i/J_i$. $\square$

This is `Algebra.FormallySmooth.pi_iff`, for a finite index type.

#### Sections of a square zero extension

Let $P \to S$ be a surjective map of $R$-algebras with kernel $I$. Section 6 shows that $S$ is formally smooth, for $P$ formally smooth, if and only if $P/I^2 \to S$ has a section. The next statement turns sections into linear algebra.

**Proposition.** The $R$-algebra sections $S \to P/I^2$ of $P/I^2 \to S$ are in bijection with the $S$-linear retractions of the map $I/I^2 \to S \otimes_P \Omega_{P/R}$, $x \mapsto 1 \otimes dx$.

*Proof.* Apply the square zero case of Section 8 to $P/I^2 \to S$, whose kernel $I/I^2$ has square zero. This gives a bijection between the sections and the retractions of $I/I^2 \to S \otimes_{P/I^2} \Omega_{(P/I^2)/R}$. The quotient map $P \to P/I^2$ induces an isomorphism $S \otimes_P \Omega_{P/R} \cong S \otimes_{P/I^2} \Omega_{(P/I^2)/R}$: the kernel of $\Omega_{P/R} \to \Omega_{(P/I^2)/R}$ is generated by the elements $d(xy)$ and $x\,\omega$ with $x \in I$, and both vanish after $S \otimes_P -$, since $d(xy) = x\,dy + y\,dx$. $\square$

In Mathlib the bijection is `retractionKerCotangentToTensorEquivSection`, the isomorphism of cotangent spaces is `tensorKaehlerQuotKerSqEquiv`, and the square zero case is `retractionKerToTensorEquivSection`.

#### Integral closure and smooth base change

**Proposition.** The comparison map $S \otimes_R \overline R^B \to \overline S^{S \otimes_R B}$ is injective when $S$ is flat over $R$. It is bijective when $S$ is a localization of $R$, and when $S$ is a polynomial ring over $R$.

*Proof.* For injectivity, compose with the inclusion of $\overline S^{S \otimes_R B}$ into $S \otimes_R B$. The composite is $S \otimes_R -$ applied to the inclusion $\overline R^B \to B$, which is injective since $S$ is flat. For a localization $S = M^{-1}R$, integral closure commutes with localization (Chapter 1): $M^{-1}\overline R^B$ is the integral closure of $M^{-1}R$ in $M^{-1}B$. For a polynomial ring, the integral closure of $R[X_1, \dots, X_n]$ in $B[X_1, \dots, X_n]$ is $\overline R^B[X_1, \dots, X_n]$. This is a classical result on integral closure in polynomial rings, proved by induction on $n$ from the case of one variable. $\square$

In Mathlib these are `TensorProduct.toIntegralClosure_injective_of_flat`, `TensorProduct.toIntegralClosure_bijective_of_isLocalization` and `TensorProduct.toIntegralClosure_mvPolynomial_bijective`. Section 8 combines them, with the local structure theorem above, into `TensorProduct.toIntegralClosure_bijective_of_smooth`.

### Examples

**Example.** Let $k$ be a field and $A = k[X, Y]/(XY)$, two lines that cross at the origin. Here $\Omega_{A/k}$ is generated by $dx, dy$ with the relation $y\,dx + x\,dy = 0$. At a prime $\mathfrak q$ with $x \notin \mathfrak q$, the element $x$ is a unit, so $dy = -x^{-1}y\,dx$ and $\Omega$ is free of rank one there. The same holds where $y$ is a unit. At the origin $(x, y)$ the relation vanishes in the residue field, so $\Omega$ needs two generators while the local ring has dimension one, and $A$ is not smooth there. So the smooth locus is $D(x) \cup D(y)$, an open set, and $A_x \cong k[X, X^{-1}]$ is standard smooth of relative dimension $1$.

**Example.** Let $R = \mathbb{Z}$ and $S = \mathbb{Z}[X]/(X^2 - 5)$. The presentation with the selected variable $X$ has Jacobian $2x$. On $D(2x) = D(10)$, the algebra $S_{10}$ is standard smooth of relative dimension $0$, so it is étale over $\mathbb{Z}$, in agreement with the corollary.

**Example.** Let $R = \mathbb{Z}$, $B = \mathbb{Q}(i)$ and $S = \mathbb{Z}[\frac12]$. The integral closure of $\mathbb{Z}$ in $B$ is $\mathbb{Z}[i]$. The localization $S$ is flat and a localization of $R$, so the comparison map is bijective: the integral closure of $\mathbb{Z}[\frac12]$ in $\mathbb{Q}(i)$ is $\mathbb{Z}[\frac12, i]$.

**Example.** Let $k$ be a field and $S = k[\varepsilon]/(\varepsilon^2)$. Then $S$ is flat and finitely presented over $k$, but it is not unramified, since $\Omega_{S/k} = S\,d\varepsilon/(2\varepsilon\,d\varepsilon) \ne 0$. So the corollary on unramified algebras does not apply, and indeed $S$ is not étale over $k$.

### The library around it

- `Algebra.IsStandardSmooth.finitePresentation`: a standard smooth algebra is finitely presented.
- `Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial`: a polynomial ring in $n$ variables is standard smooth of relative dimension $n$.
- `Algebra.IsStandardSmooth.localization_away`: a localization $R_r$ is standard smooth.
- `Algebra.IsStandardSmooth.baseChange`: standard smoothness is stable under base change.
- `Algebra.IsStandardSmooth.trans`: standard smoothness is stable under composition.
- `Algebra.IsStandardSmooth.relativeDimension`: the relative dimension of a standard smooth algebra.
- `Algebra.IsSmoothAt.exists_notMem_isStandardSmooth`: a smooth point has a neighbourhood $D(f)$ with $S_f$ standard smooth.
- `Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero`: étale is standard smooth of relative dimension $0$.
- `Algebra.isOpen_smoothLocus`: the smooth locus of a finitely presented algebra is open.
- `Algebra.basicOpen_subset_smoothLocus_iff`: $D(f)$ lies in the smooth locus if and only if $A_f$ is formally smooth.
- `Algebra.smoothLocus_eq_univ_iff`: the smooth locus is everything if and only if $A$ is formally smooth.
- `Algebra.FormallySmooth.of_formallySmooth_residueField_tensor`: the local fiber criterion for formal smoothness.
- `Algebra.Etale.of_formallyUnramified_of_flat`: flat, finitely presented and unramified implies étale.
- `Algebra.FormallySmooth.pi_iff`: a finite product is formally smooth if and only if each factor is.
- `retractionKerCotangentToTensorEquivSection`: sections of $P/I^2 \to S$ as retractions of the conormal map.
- `TensorProduct.toIntegralClosure`: the comparison map for integral closure under base change.
- `TensorProduct.toIntegralClosure_injective_of_flat`: the comparison map is injective for a flat algebra.
- `TensorProduct.toIntegralClosure_bijective_of_isLocalization`: the comparison map is bijective for a localization.
- `TensorProduct.toIntegralClosure_mvPolynomial_bijective`: the comparison map is bijective for a polynomial ring.

### Exercises

1. (A) Give a submersive presentation of $R[X, X^{-1}]$ over $R$ and compute its relative dimension.
2. (A) Show directly that $R \times R$ is standard smooth of relative dimension $0$ over $R$. Hint: $R \times R \cong R[X]/(X^2 - X)$.
3. (B) Let $k$ be a field of characteristic not $2$ and $A = k[X, Y]/(X^2 + Y^2 - 1)$. Show that $A$ is smooth over $k$ by covering $\operatorname{Spec} A$ with $D(x)$ and $D(y)$.
4. (B) Find the smooth locus of $A = k[X, Y]/(Y^2 - X^3)$ over a field $k$ of characteristic $0$.
5. (B) Show that $\mathbb{Z}/(p)$ is unramified and finitely presented over $\mathbb{Z}$ but not étale. Which hypothesis of the corollary fails?
6. (C) Let $S$ be standard smooth over $R$ with a submersive presentation of dimension $n$, and let $T$ be standard smooth over $S$ of dimension $m$. Show that the composite presentation has dimension $n + m$.
7. (C) Show that the comparison map for integral closure is not surjective for $R = \mathbb{Z}$, $S = \mathbb{Z}[X]/(X^2)$ and $B = \mathbb{Q}$. Hint: the element $\varepsilon \otimes \frac12$ is nilpotent.

### Notes and history

The local structure of smooth algebras as standard smooth algebras is the algebraic form of the statement that a smooth morphism is locally a composite of an étale morphism and an affine space. The openness of the smooth locus is the algebraic form of the openness of the smooth locus of a morphism of finite presentation. The fiber criterion says that smoothness is flatness plus smooth fibers. The base change of integral closure is the algebraic core of the result that normalization commutes with smooth base change. Mathlib proves it from the local structure theorem, by reduction to localizations and polynomial rings.

### Reference

<?reference?>
