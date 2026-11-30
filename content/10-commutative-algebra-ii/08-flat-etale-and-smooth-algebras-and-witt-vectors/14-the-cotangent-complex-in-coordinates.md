---
title: The cotangent complex in coordinates
kind: theory
modules:
  - Mathlib.RingTheory.Extension.Cotangent.Basic
  - Mathlib.RingTheory.Extension.Cotangent.BaseChange
  - Mathlib.RingTheory.Extension.Cotangent.Free
  - Mathlib.RingTheory.Extension.Presentation.Submersive
explains:
  E2: [Algebra.Extension.Hom, Algebra.Extension.CotangentSpace, Algebra.Extension.toKaehler, Algebra.Extension.toKaehler_surjective, Algebra.Generators.mvPolynomial, Algebra.Presentation.mvPolynomial, Algebra.Generators.cotangentSpaceBasis, Algebra.Extension.tensorCotangentOfFlat, Algebra.Extension.tensorH1CotangentOfFlat, Algebra.tensorH1CotangentOfFlat, Algebra.PreSubmersivePresentation, Algebra.PreSubmersivePresentation.differential, Algebra.PreSubmersivePresentation.jacobiMatrix, Algebra.PreSubmersivePresentation.mvPolynomial, Algebra.PreSubmersivePresentation.isUnit_jacobian_of_cotangentRestrict_bijective]
  E1: auto
lower:
  Algebra.Extension.Hom: "the API of the structure Algebra.Extension: maps of extensions, used to prove that Algebra.H1Cotangent does not depend on the extension"
  Algebra.Extension.CotangentSpace: "the middle term of the naive cotangent complex of an extension, a technical module behind Algebra.H1Cotangent"
  Algebra.Extension.toKaehler: "the right map of the naive cotangent complex, the map that Algebra.Extension.exact_cotangentComplex_toKaehler makes exact"
  Algebra.Extension.toKaehler_surjective: "the right end of the exact sequence Algebra.Extension.exact_cotangentComplex_toKaehler, from the surjectivity of the map on differentials"
  Algebra.Generators.mvPolynomial: "the trivial instance of Algebra.Generators for a polynomial ring"
  Algebra.Presentation.mvPolynomial: "the trivial instance of Algebra.Presentation for a polynomial ring, with no relations"
  Algebra.Generators.cotangentSpaceBasis: "the basis of the cotangent space of Algebra.Generators, the base change of the basis of the differentials of a polynomial ring"
  Algebra.Extension.tensorCotangentOfFlat: "the flat base change of Algebra.Extension.Cotangent, a step toward Algebra.tensorH1CotangentOfFlat"
  Algebra.Extension.tensorH1CotangentOfFlat: "the form of Algebra.tensorH1CotangentOfFlat for one extension"
  Algebra.tensorH1CotangentOfFlat: "the flat base change of Algebra.H1Cotangent, a technical step for the descent of smoothness in Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat"
  Algebra.PreSubmersivePresentation: "the data that Algebra.SubmersivePresentation completes with a unit Jacobian, a technical structure behind Algebra.IsStandardSmooth"
  Algebra.PreSubmersivePresentation.differential: "the API of Algebra.PreSubmersivePresentation: the linear map whose determinant is Algebra.PreSubmersivePresentation.jacobian"
  Algebra.PreSubmersivePresentation.jacobiMatrix: "the matrix form of Algebra.PreSubmersivePresentation.differential, related to the Jacobian by Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det"
  Algebra.PreSubmersivePresentation.mvPolynomial: "the trivial instance of Algebra.PreSubmersivePresentation for a polynomial ring"
  Algebra.PreSubmersivePresentation.isUnit_jacobian_of_cotangentRestrict_bijective: "a technical step for Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential: it turns a bijective restricted cotangent map into a unit Jacobian"
families: []
requires: [V08, V09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The cotangent complex in coordinates

### Overview

Section 6 builds the naive cotangent complex of an extension $P \to S$ with kernel $I$:
$$I/I^2 \xrightarrow{\ d\ } S \otimes_P \Omega_{P/R} \longrightarrow \Omega_{S/R} \longrightarrow 0.$$
Section 7 gives generators and presentations, the extensions in which $P$ is a polynomial ring. This section joins the two. It writes the complex in coordinates, so that the middle term is free with basis $dX_i$ and the map $d$ is a matrix of partial derivatives. Then it proves three facts that the later sections use.

1. The sequence is exact on the right: the map to $\Omega_{S/R}$ is surjective.
2. The complex and its first homology $H_1$ commute with flat base change.
3. For a presentation with as many selected variables as relations, the Jacobian determinant is a unit when the restricted map $d$ is bijective. This turns a statement about modules into the definition of a standard smooth algebra.

The section also fixes the basic examples: the polynomial ring, with its trivial generators and its presentation without relations.

### Definitions

Let $R$ be a ring and $S$ an $R$-algebra. An extension of $S$ is a surjective map $P \to S$ of $R$-algebras, with kernel $I$ (Section 6).

**Definition (Map of extensions).** Let $P \to S$ be an extension over $R$ and $P' \to S'$ an extension over $R'$, with maps $R \to R'$ and $S \to S'$. A map of extensions is a ring map $P \to P'$ that is compatible with the maps from $R$ and with the maps to $S'$.

A map of extensions sends $I$ into $I'$ and so induces maps on each term of the complex. Two maps between the same extensions induce the same map on $H_1$, which is the base of the proof that $H_1$ does not depend on the extension.

**Definition (Cotangent space).** The cotangent space of an extension $P \to S$ is the $S$-module $S \otimes_P \Omega_{P/R}$. The map $S \otimes_P \Omega_{P/R} \to \Omega_{S/R}$, $s \otimes dp \mapsto s\,d\bar p$, is the map induced by $P \to S$ on differentials.

The cotangent space is the middle term of the complex. For a polynomial ring $P$ it is free, so the complex is a map from $I/I^2$ to a free module.

::: mathlib
`Algebra.Extension.CotangentSpace` · `Mathlib.RingTheory.Extension.Cotangent.Basic`

`Algebra.Extension.CotangentSpace P` is the $S$-module $S \otimes_P \Omega_{P/R}$. The map to $\Omega_{S/R}$ is `Algebra.Extension.toKaehler`, and the map from $I/I^2$ is `Algebra.Extension.cotangentComplex`.

<?decl Algebra.Extension.CotangentSpace?>
:::

**Definition (Trivial generators and presentation).** For a set $\iota$, the polynomial ring $R[X_i : i \in \iota]$ has the generators $X_i$. With no relations these generators form a presentation, since the map $R[X_i] \to R[X_i]$ is the identity and its kernel is $0$.

These are the base cases of the constructions of Section 7. A composite of presentations starts from them, and many results are first checked on them.

**Definition (Pre-submersive presentation).** A pre-submersive presentation of $S$ is a presentation $R[X_i : i \in \iota] \to S$ with relations $(f_j)_{j \in \sigma}$, with $\sigma$ finite, and an injective map $m : \sigma \to \iota$. The map $m$ selects one variable $X_{m(j)}$ for each relation $f_j$.

The Jacobi matrix of a pre-submersive presentation is the $\sigma \times \sigma$ matrix with entries
$$\left(\frac{\partial f_j}{\partial X_{m(i)}}\right)_{i, j \in \sigma}$$
in the polynomial ring. The differential is the linear map of $P^\sigma$ given by this matrix, and the Jacobian is the image in $S$ of its determinant. A pre-submersive presentation is submersive when the Jacobian is a unit in $S$ (Section 7).

::: mathlib
`Algebra.PreSubmersivePresentation` · `Mathlib.RingTheory.Extension.Presentation.Submersive`

`Algebra.PreSubmersivePresentation R S ι σ` extends `Algebra.Presentation R S ι σ` with an injective map `map : σ → ι`. Its differential is `Algebra.PreSubmersivePresentation.differential`, a linear map of `σ → P.Ring`, and `Algebra.PreSubmersivePresentation.jacobiMatrix` is its matrix, for `[Fintype σ]` and `[DecidableEq σ]`.

<?decl Algebra.PreSubmersivePresentation?>
:::

The polynomial ring $R[X_i]$ has a pre-submersive presentation with no relations. Its Jacobi matrix is the empty matrix, so its Jacobian is $1$. This is the trivial pre-submersive presentation, and it is submersive.

### Theorems and proofs

#### The right end of the sequence

**Proposition.** For an extension $P \to S$, the map $S \otimes_P \Omega_{P/R} \to \Omega_{S/R}$ is surjective.

*Proof.* The module $\Omega_{S/R}$ is generated over $S$ by the elements $ds$ with $s \in S$. Each $s$ is the image $\bar p$ of some $p \in P$, because $P \to S$ is surjective. Then $ds = d\bar p$ is the image of $1 \otimes dp$. $\square$

Together with the exactness in the middle, which Section 6 proves, this gives the presentation of $\Omega_{S/R}$ as the cokernel of $d$. In Mathlib the proposition is `Algebra.Extension.toKaehler_surjective`.

#### The basis of the cotangent space

**Proposition.** Let $(x_i)_{i \in \iota}$ generate $S$ over $R$, and let $P = R[X_i : i \in \iota]$. Then the cotangent space $S \otimes_P \Omega_{P/R}$ is a free $S$-module with basis $(1 \otimes dX_i)_{i \in \iota}$.

*Proof.* The module $\Omega_{P/R}$ is free over $P$ with basis $(dX_i)$. Indeed, a derivation $D$ of $P$ into a $P$-module $M$ is fixed by the values $D(X_i)$, by the Leibniz rule, and each choice of values gives a derivation $\sum_i m_i \, \partial / \partial X_i$. The base change of a free module along $P \to S$ is free on the images of the basis. $\square$

In this basis the map $d : I/I^2 \to S \otimes_P \Omega_{P/R}$ sends the class of $f \in I$ to $\sum_i \overline{\partial f / \partial X_i} \, (1 \otimes dX_i)$. So, for a presentation with relations $f_j$, the matrix of $d$ is the full Jacobi matrix $(\partial f_j / \partial X_i)$, reduced to $S$. The basis is `Algebra.Generators.cotangentSpaceBasis`, and `Algebra.Generators.cotangentSpaceBasis_apply` gives its value at $i$.

#### Flat base change

Let $T$ be an $R$-algebra. The base change $T \otimes_R P \to T \otimes_R S$ of an extension is again an extension, with kernel $I_T$. The cotangent space commutes with every base change, since $\Omega$ does (Section 1). For $I/I^2$ and $H_1$ the base change needs flatness.

**Proposition.** Let $T$ be flat over $R$. Then $T \otimes_R (I/I^2) \cong I_T/I_T^2$, as modules over $T \otimes_R S$.

*Proof.* Apply $T \otimes_R -$ to the exact sequence $0 \to I \to P \to S \to 0$. Since $T$ is flat, the sequence stays exact, so $I_T \cong T \otimes_R I$. The ideal $I_T^2$ is the image of $T \otimes_R I^2$ in $T \otimes_R I$, and again flatness makes $T \otimes_R I^2 \to T \otimes_R I$ injective. Now apply $T \otimes_R -$ to $0 \to I^2 \to I \to I/I^2 \to 0$. The tensor product is right exact, so $T \otimes_R (I/I^2)$ is the quotient of $T \otimes_R I = I_T$ by the image of $T \otimes_R I^2$, which is $I_T^2$. $\square$

**Proposition.** Let $T$ be flat over $R$. Then $T \otimes_R H_1(P) \cong H_1(T \otimes_R P)$ for each extension $P \to S$.

*Proof.* The module $H_1(P)$ is the kernel of $d : I/I^2 \to S \otimes_P \Omega_{P/R}$. Since $T$ is flat, $T \otimes_R -$ keeps this kernel: $T \otimes_R H_1(P)$ is the kernel of $T \otimes_R d$. By the last proposition and the base change of the cotangent space, $T \otimes_R d$ is the map $d$ of the base change extension. $\square$

**Corollary.** Let $T$ be flat over $R$. Then $T \otimes_R H_1(L_{S/R}) \cong H_1(L_{(T \otimes_R S)/T})$.

*Proof.* Take a polynomial extension $P = R[X_i] \to S$. Its base change $T \otimes_R P = T[X_i]$ is a polynomial extension of $T \otimes_R S$ over $T$. By Section 6, the first homology of a polynomial extension is the first homology of the algebra. The proposition finishes the proof. $\square$

The three statements are `Algebra.Extension.tensorCotangentOfFlat`, `Algebra.Extension.tensorH1CotangentOfFlat` and `Algebra.tensorH1CotangentOfFlat`. Section 13 uses the corollary to descend smoothness along faithfully flat maps.

::: mathlib
`Algebra.tensorH1CotangentOfFlat` · `Mathlib.RingTheory.Extension.Cotangent.BaseChange`

`Algebra.tensorH1CotangentOfFlat R S T` is a $T$-linear equivalence `T ⊗[R] Algebra.H1Cotangent R S ≃ₗ[T] Algebra.H1Cotangent T (T ⊗[R] S)`, under `[Module.Flat R T]`. The forms for one extension are `Algebra.Extension.tensorH1CotangentOfFlat` and, for $I/I^2$, `Algebra.Extension.tensorCotangentOfFlat`.

<?decl Algebra.tensorH1CotangentOfFlat?>
:::

#### From a bijective cotangent map to a unit Jacobian

Let $P$ be a pre-submersive presentation of $S$ with variables $X_i$, $i \in \iota$, relations $f_j$, $j \in \sigma$, and selection $m : \sigma \to \iota$. Compose the map $d$ with the projection of $S \otimes_P \Omega_{P/R}$ onto the coordinates $1 \otimes dX_{m(i)}$, $i \in \sigma$. This gives the restricted map
$$d_m : I/I^2 \longrightarrow S^\sigma.$$

**Proposition.** Suppose that the classes $\bar f_j$ of the relations form a basis of $I/I^2$, and that $d_m$ is bijective. Then the Jacobian of $P$ is a unit in $S$, so $P$ is a submersive presentation.

*Proof.* Write the matrix of $d_m$ in the basis $(\bar f_j)$ of $I/I^2$ and the standard basis of $S^\sigma$. Its column $j$ is the image of $\bar f_j$, which is $(\overline{\partial f_j / \partial X_{m(i)}})_{i \in \sigma}$. So the matrix is the reduction to $S$ of the Jacobi matrix. A linear map between free modules of the same finite rank is bijective if and only if the determinant of its matrix is a unit. This determinant is the Jacobian. $\square$

In Mathlib the restricted map is `Algebra.Generators.cotangentRestrict` and the proposition is `Algebra.PreSubmersivePresentation.isUnit_jacobian_of_cotangentRestrict_bijective`. The hypothesis on the basis is a function `b : Module.Basis σ S P.toExtension.Cotangent` with `b r` equal to the class of the relation $r$. The link between the differential and the Jacobian is `Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det`, and `Algebra.PreSubmersivePresentation.jacobiMatrix_apply` gives the entries as partial derivatives `MvPolynomial.pderiv`.

The proposition is the last step of the proof of `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential` in Section 8. There, $H_1 = 0$ and a basis of $\Omega_{S/R}$ of the form $dx_i$ give a presentation whose relations form a basis of $I/I^2$, by `Algebra.Generators.exists_presentation_of_basis_cotangent`. The map $d_m$ is then bijective, by `Algebra.Generators.cotangentRestrict_bijective_of_basis_kaehlerDifferential`.

### Examples

**Example.** Let $S = R[X]/(f)$ with the presentation $P = R[X]$ and one relation $f$. Then $I/I^2$ is generated by $\bar f$, the cotangent space is $S\,dX$, and $d(\bar f) = f'(x)\,dX$, where $x$ is the class of $X$. So $\Omega_{S/R} = S\,dX/(f'(x)\,dX)$. Select the variable $X$ for the relation $f$. The Jacobi matrix is the $1 \times 1$ matrix $(f')$, and the Jacobian is $f'(x)$. For $f$ monic and $f'(x)$ a unit, the presentation is submersive and $\Omega_{S/R} = 0$.

**Example.** Let $S = R[X, Y]/(XY - 1) \cong R[X]_X$. Select $Y$ for the relation $f = XY - 1$. Then $\partial f / \partial Y = X$, which is a unit in $S$. So the Jacobian is a unit, and the presentation is submersive with dimension $2 - 1 = 1$. Selecting $X$ instead gives the Jacobian $Y = X^{-1}$, also a unit. The module $\Omega_{S/R}$ is free on $dX$, since $X\,dY + Y\,dX = 0$ gives $dY = -Y^2\,dX$.

**Example.** Let $k$ be a field and $S = k[X, Y]/(Y^2 - X^3)$, the cusp. Select $Y$ for $f = Y^2 - X^3$. The Jacobian is $2y$, the class of $2Y$. It is not a unit, since $y$ lies in the maximal ideal $(x, y)$. With the other choice, the Jacobian is $-3x^2$, again not a unit. In fact $\Omega_{S/k}$ has rank $2$ at the origin, so no choice can give a submersive presentation near the origin.

**Example.** Let $T = R[\frac{1}{2}]$, which is flat over $R$ as a localization. For an extension $P \to S$, the base change to $T$ is the localization at $2$. The flat base change results say that $I/I^2$ and $H_1$ localize. This is a special case of the localization of $H_1$ in Section 13.

### The library around it

- `Algebra.Extension.Hom`: a map of extensions, a ring map between the rings of two extensions that is compatible with the maps from the base and to the algebras.
- `Algebra.Extension.CotangentSpace`: the middle term $S \otimes_P \Omega_{P/R}$ of the naive cotangent complex.
- `Algebra.Extension.toKaehler`: the map from the cotangent space to $\Omega_{S/R}$.
- `Algebra.Extension.toKaehler_surjective`: this map is surjective.
- `Algebra.Generators.mvPolynomial`: the variables of a polynomial ring, as generators of it.
- `Algebra.Presentation.mvPolynomial`: the polynomial ring with its variables and no relations.
- `Algebra.Generators.cotangentSpaceBasis`: the basis $1 \otimes dX_i$ of the cotangent space of generators.
- `Algebra.Extension.tensorCotangentOfFlat`: flat base change of $I/I^2$.
- `Algebra.Extension.tensorH1CotangentOfFlat`: flat base change of the first homology of one extension.
- `Algebra.tensorH1CotangentOfFlat`: flat base change of $H_1(L_{S/R})$.
- `Algebra.PreSubmersivePresentation`: a finite presentation with one selected variable for each relation.
- `Algebra.PreSubmersivePresentation.differential`: the linear map of $P^\sigma$ given by the partial derivatives in the selected variables.
- `Algebra.PreSubmersivePresentation.jacobiMatrix`: the matrix of this linear map.
- `Algebra.PreSubmersivePresentation.mvPolynomial`: the polynomial ring with no relations, as a pre-submersive presentation.
- `Algebra.PreSubmersivePresentation.isUnit_jacobian_of_cotangentRestrict_bijective`: a bijective restricted cotangent map gives a unit Jacobian.

### Exercises

1. (A) For $S = R[X]/(X^2)$ with the presentation $R[X]$ and the relation $X^2$, compute $I/I^2$, the map $d$ and $\Omega_{S/R}$.
2. (A) Show that the Jacobian of `Algebra.PreSubmersivePresentation.mvPolynomial` is $1$.
3. (B) Let $S = R[X]/(aX - 1)$ for $a \in R$. Show that the presentation with one relation is submersive, and that $S \cong R_a$.
4. (B) Give an $R$-algebra $T$ that is not flat and an extension $P \to S$ for which $T \otimes_R (I/I^2) \to I_T/I_T^2$ is not injective. Hint: take $R = \mathbb{Z}$, $T = \mathbb{Z}/2$, $P = \mathbb{Z}$ and $I = 2\mathbb{Z}$.
5. (B) Let $P \to S$ and $P' \to S$ be two polynomial extensions. Use maps of extensions in both directions to show that their first homology modules are isomorphic.
6. (C) Let $S = k[X, Y, Z]/(f, g)$ with $f = X^2 + Y^2 + Z^2 - 1$ and $g = Z$, over a field $k$ of characteristic not $2$. Find a selection of variables and an element $h \in S$ such that the localized presentation is submersive on $D(h)$.
7. (C) Show that a linear map between free modules of the same finite rank over a commutative ring is bijective if and only if its determinant is a unit. Use the adjugate matrix.

### Notes and history

The naive cotangent complex is the truncation of the full cotangent complex of André and Quillen to its last two terms. It is enough for smooth and étale algebras, whose theory needs only $\Omega$ and $H_1$. The coordinate form of this section is the classical Jacobian criterion: a presentation is smooth of relative dimension $n - c$ near a point when some $c \times c$ minor of the Jacobi matrix is a unit there. Mathlib states the criterion with a fixed selection of variables, which makes the minor a determinant of a square matrix indexed by the relations. The flat base change of $H_1$ is a special case of the flat base change of the full cotangent complex.

### Reference

<?reference?>
