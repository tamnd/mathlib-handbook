---
title: Presentations by a root
kind: theory
modules:
  - Mathlib.RingTheory.IsAdjoinRoot
explains:
  E3: [IsAdjoinRoot, IsAdjoinRoot.lift, IsAdjoinRootMonic.powerBasis]
  E2: [IsAdjoinRoot.map, IsAdjoinRoot.root, IsAdjoinRoot.repr, IsAdjoinRoot.liftHom, IsAdjoinRoot.ofAlgEquiv, AdjoinRoot.isAdjoinRoot, AdjoinRoot.isAdjoinRootMonic, IsAdjoinRootMonic.modByMonicHom, IsAdjoinRootMonic.minpoly_eq]
  E1: auto
lower:
  IsAdjoinRoot.map: "the field of the E3 structure IsAdjoinRoot that holds the surjective map from R[X]"
  IsAdjoinRoot.root: "the image of X under the map of the E3 structure IsAdjoinRoot"
  IsAdjoinRoot.repr: "a choice of a preimage under the map of the E3 structure IsAdjoinRoot"
  IsAdjoinRoot.liftHom: "the algebra map form of the E3 universal property IsAdjoinRoot.lift"
  IsAdjoinRoot.ofAlgEquiv: "the transport of a presentation IsAdjoinRoot along an isomorphism, a composition of maps"
  AdjoinRoot.isAdjoinRoot: "the statement that the model AdjoinRoot of Section 3 is a presentation IsAdjoinRoot"
  AdjoinRoot.isAdjoinRootMonic: "the monic form of AdjoinRoot.isAdjoinRoot"
  IsAdjoinRootMonic.modByMonicHom: "the coordinate map of the E3 power basis IsAdjoinRootMonic.powerBasis, by division by a monic polynomial"
  IsAdjoinRootMonic.minpoly_eq: "an application of the result of Section 1 on monic polynomials over an integrally closed domain to the root of a presentation"
families: []
requires: [V06.C02, V06.C05, V07.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Presentations by a root

### Overview

Section 3 builds one ring $R[X]/(f)$ with a root of $f$, the type `AdjoinRoot f`. Many rings that occur in practice have the same form without being this type: $\mathbb{Z}[i]$ is $\mathbb{Z}[X]/(X^2 + 1)$, $\mathbb{C}$ is $\mathbb{R}[X]/(X^2 + 1)$, and a ring of integers $\mathbb{Z}[\alpha]$ is often $\mathbb{Z}[X]/(f)$ for the minimal polynomial $f$ of $\alpha$. A presentation of an $R$-algebra $S$ by $f$ is the data that identifies $S$ with $R[X]/(f)$: a surjective map $R[X] \to S$ with kernel $(f)$. With a presentation, each result about the model applies to $S$ directly, with no transfer along an isomorphism.

This section defines presentations, proves their universal property, and proves that a presentation by a monic polynomial of degree $n$ gives the basis $1, \alpha, \dots, \alpha^{n-1}$ of $S$ over $R$. It ends with the minimal polynomial of the root over an integrally closed domain.

### Definitions

Let $R$ be a commutative ring, $S$ an $R$-algebra and $f \in R[X]$. An $R$-algebra map $\varphi : R[X] \to S$ is determined by $\alpha = \varphi(X)$: for $g = \sum_i a_i X^i$, $\varphi(g) = \sum_i a_i \alpha^i = g(\alpha)$.

**Definition (Presentation by a root).** A presentation of $S$ by $f$ is an $R$-algebra map $\varphi : R[X] \to S$ that is surjective and has kernel the ideal $(f)$. Its root is $\alpha = \varphi(X)$.

The motivation is the isomorphism theorem: a presentation induces an isomorphism $R[X]/(f) \cong S$ of $R$-algebras that sends the class of $X$ to $\alpha$. So a presentation is the data of an isomorphism with the model of Section 3, without the model. The first properties follow from $\varphi(g) = g(\alpha)$.

1. $f(\alpha) = \varphi(f) = 0$, since $f \in \ker \varphi$.
2. For $g \in R[X]$, $g(\alpha) = 0$ if and only if $f \mid g$.
3. Each $x \in S$ is $g(\alpha)$ for some $g \in R[X]$, so $S = R[\alpha]$, and $S$ is commutative.
4. Two presentations of $S$ by $f$ with the same root are equal, since an $R$-algebra map out of $R[X]$ is determined by the image of $X$.

::: mathlib
`IsAdjoinRoot` · `Mathlib.RingTheory.IsAdjoinRoot`

`IsAdjoinRoot S f` is a structure over `[CommSemiring R] [Semiring S] [Algebra R S]` with the fields `map : R[X] →ₐ[R] S`, `map_surjective` and `ker_map : RingHom.ker map = Ideal.span {f}`. It is data, not a `Prop`: an $R$-algebra can have several presentations by the same $f$, with different roots. Property 4 is `IsAdjoinRoot.ext`.

<?decl IsAdjoinRoot?>
:::

For a presentation `h`, the map is `h.map`, the root is `h.root` (with `IsAdjoinRoot.map_X`: $h.\operatorname{map}(X) = h.\operatorname{root}$), and property 1 is `IsAdjoinRoot.aeval_root_self`. The function `h.repr : S → R[X]` chooses for each $x$ a polynomial $g$ with $g(\alpha) = x$ (`IsAdjoinRoot.map_repr`). The choice is not unique: $g$ and $g + f q$ give the same element.

**Definition (Monic presentation).** A monic presentation of $S$ by $f$ is a presentation by a monic polynomial $f$. The library calls it `IsAdjoinRootMonic S f`; it extends `IsAdjoinRoot S f` with the field `monic`.

For a monic presentation the choice of a representative can be made canonical. Division by the monic polynomial $f$ works over each commutative ring (Volume 6, Chapter 5): each $g \in R[X]$ is $g = f q + r$ with $\deg r < \deg f$, and $r$ is unique. The map $x \mapsto r$, where $g$ is any representative of $x$, is the $R$-linear map `IsAdjoinRootMonic.modByMonicHom : S →ₗ[R] R[X]`. It is well defined because two representatives differ by a multiple of $f$, which has remainder $0$. Its value on $\varphi(g)$ is $g \bmod f$ (`IsAdjoinRootMonic.modByMonicHom_map`).

**Definition (The power basis of a monic presentation).** Let $\varphi$ be a monic presentation of $S$ by $f$ with root $\alpha$, and let $n = \deg f$. The power basis of $\varphi$ is the family $1, \alpha, \dots, \alpha^{n-1}$ of elements of $S$, with generator $\alpha$ and dimension $n$. The theorem below proves that it is a basis of the $R$-module $S$, and the coordinates of $x$ are the coefficients of the remainder of any representative of $x$.

::: mathlib
`IsAdjoinRootMonic.powerBasis` · `Mathlib.RingTheory.IsAdjoinRoot`

`h.powerBasis : PowerBasis R S` for `h : IsAdjoinRootMonic S f` over a commutative ring $R$ and a ring $S$. Its generator is `h.root` (`IsAdjoinRootMonic.powerBasis_gen`) and its dimension is `f.natDegree` (`IsAdjoinRootMonic.powerBasis_dim`). The basis is `IsAdjoinRootMonic.basis`, whose coordinates are given by `IsAdjoinRootMonic.basis_repr` through `modByMonicHom`.

<?decl IsAdjoinRootMonic.powerBasis?>
:::

### Theorems and proofs

#### The universal property

**Theorem (Universal property of a presentation).** Let $\varphi : R[X] \to S$ be a presentation of $S$ by $f$ with root $\alpha$. Let $T$ be a commutative ring, $i : R \to T$ a ring map and $x \in T$ with $f^i(x) = 0$, where $f^i$ is $f$ with $i$ applied to its coefficients. Then there is exactly one ring map $\psi : S \to T$ with $\psi(a \cdot 1) = i(a)$ for $a \in R$ and $\psi(\alpha) = x$. It is $\psi(g(\alpha)) = g^i(x)$.

*Proof.* Let $\operatorname{ev} : R[X] \to T$ be the map $g \mapsto g^i(x)$. It is a ring map, because $T$ is commutative (Volume 6, Chapter 5). Existence: for $z \in S$ choose $g$ with $\varphi(g) = z$, which is possible since $\varphi$ is surjective, and put $\psi(z) = \operatorname{ev}(g)$. This does not depend on the choice. If $\varphi(g) = \varphi(g')$, then $g - g' \in \ker \varphi = (f)$, so $g - g' = f q$, and $\operatorname{ev}(g) - \operatorname{ev}(g') = \operatorname{ev}(f) \operatorname{ev}(q) = 0 \cdot \operatorname{ev}(q) = 0$. So $\psi \circ \varphi = \operatorname{ev}$. Since $\varphi$ is surjective and $\operatorname{ev}$ is a ring map, $\psi$ is a ring map: for $z = \varphi(g)$ and $w = \varphi(h)$, $\psi(z w) = \psi(\varphi(g h)) = \operatorname{ev}(g h) = \operatorname{ev}(g) \operatorname{ev}(h) = \psi(z) \psi(w)$, and in the same way for sums and for $1$. Also $\psi(a \cdot 1) = \operatorname{ev}(a) = i(a)$ and $\psi(\alpha) = \operatorname{ev}(X) = x$. Uniqueness: let $\psi'$ be a second such map. For $z = g(\alpha) = \sum_j a_j \alpha^j$, $\psi'(z) = \sum_j i(a_j) x^j = g^i(x) = \psi(z)$. $\square$

::: mathlib
`IsAdjoinRoot.lift` · `Mathlib.RingTheory.IsAdjoinRoot`

For `h : IsAdjoinRoot S f`, a ring map `i : R →+* T` to a commutative ring and `hx : f.eval₂ i x = 0`, `h.lift i x hx : S →+* T` is defined by `z ↦ (h.repr z).eval₂ i x`. The lemmas `IsAdjoinRoot.lift_algebraMap` and `IsAdjoinRoot.lift_root` give the two values, and `IsAdjoinRoot.apply_eq_lift` is the uniqueness.

<?decl IsAdjoinRoot.lift?>
:::

When $T$ is an $R$-algebra and $i$ is its structure map, $\psi$ is an $R$-algebra map; this is `IsAdjoinRoot.liftHom x hx' : S →ₐ[R] T`, with `IsAdjoinRoot.liftHom_root`. Section 7 uses it to prove that two presentations by the same $f$ are isomorphic (`IsAdjoinRoot.algEquiv`).

#### Building presentations

**Proposition (The model and transport).** (1) For each $f \in R[X]$ the quotient map $R[X] \to R[X]/(f)$ is a presentation of the model of Section 3 by $f$, with root the class of $X$. It is monic when $f$ is monic. (2) Let $\varphi$ be a presentation of $S$ by $f$ with root $\alpha$, and let $e : S \to T$ be an isomorphism of $R$-algebras. Then $e \circ \varphi$ is a presentation of $T$ by $f$ with root $e(\alpha)$.

*Proof.* (1) The quotient map is a surjective $R$-algebra map with kernel $(f)$. (2) The map $e \circ \varphi$ is a surjective $R$-algebra map, and $e(\varphi(g)) = 0$ if and only if $\varphi(g) = 0$, since $e$ is injective. So its kernel is $(f)$, and its root is $e(\varphi(X)) = e(\alpha)$. $\square$

The two parts are `AdjoinRoot.isAdjoinRoot f`, `AdjoinRoot.isAdjoinRootMonic f hf` and `IsAdjoinRoot.ofAlgEquiv`, with `IsAdjoinRoot.ofAlgEquiv_root` for the root. With part (2), a presentation of $S$ and any isomorphism $S \cong T$ give a presentation of $T$.

#### The power basis

**Theorem (Power basis of a monic presentation).** Let $\varphi$ be a presentation of $S$ by a monic $f$ of degree $n$, with root $\alpha$. Then $1, \alpha, \dots, \alpha^{n-1}$ is a basis of the $R$-module $S$. The coordinates of $x = \varphi(g)$ are the coefficients of the remainder $g \bmod f$. In particular $S$ is a free $R$-module of rank $n$.

*Proof.* The family spans $S$. Let $x \in S$ and choose $g$ with $\varphi(g) = x$. Division by the monic $f$ gives $g = f q + r$ with $\deg r < n$, say $r = \sum_{j < n} c_j X^j$. Then $x = \varphi(f) \varphi(q) + \varphi(r) = \varphi(r) = \sum_{j < n} c_j \alpha^j$.

The family is free. Let $\sum_{j < n} c_j \alpha^j = 0$ and put $r = \sum_{j < n} c_j X^j$. Then $\varphi(r) = 0$, so $r = f q$ for some $q \in R[X]$. If $q \ne 0$, the coefficient of $X^{n + \deg q}$ in $f q$ is the leading coefficient of $q$, because $f$ is monic, and it is not $0$. So $\deg(f q) = n + \deg q \ge n > \deg r$, which is impossible. Hence $q = 0$, $r = 0$ and all $c_j = 0$.

The coordinates of $x = \varphi(g)$ are the $c_j$ of the first paragraph, the coefficients of $g \bmod f$. $\square$

The linear map $x \mapsto g \bmod f$ of the definitions is the coordinate map of this basis, and over a ring with the strong rank condition `IsAdjoinRootMonic.finrank` gives $\operatorname{finrank}_R S = \deg f$. The theorem fails without the monic hypothesis; see the counterexample below.

#### The minimal polynomial of the root

**Proposition (Minimal polynomial of the root).** Let $R$ be an integrally closed domain with field of fractions $K$, let $S$ be a domain that is torsion free over $R$, and let $\varphi$ be a presentation of $S$ by a monic irreducible $f \in R[X]$ with root $\alpha$. Then the minimal polynomial of $\alpha$ over $R$ is $f$.

*Proof.* Recall that the minimal polynomial $p$ of the integral element $\alpha$ is a monic polynomial of the least degree in $R[X]$ with $p(\alpha) = 0$. Since $f$ is such a polynomial, $\deg p \le \deg f$. Let $L$ be the field of fractions of $S$. Since $S$ is torsion free and nonzero, $R \to S$ is injective and sends nonzero elements to nonzero elements, so it extends to a field map $K \to L$. The polynomials of $K[X]$ that vanish at $\alpha$ in $L$ form an ideal of $K[X]$ that contains $f$ and not $1$. It is generated by a monic $q$ of positive degree, and $q \mid f$ in $K[X]$. By Section 1 (Proposition on monic polynomials over an integrally closed domain), $f$ is irreducible in $K[X]$, so $q = f$. Now $p(\alpha) = 0$ gives $f \mid p$ in $K[X]$, so $\deg p \ge \deg f$. Hence $\deg p = \deg f$, $p = c f$ for a constant $c \in K$, and $c = 1$ because $p$ and $f$ are monic. $\square$

This is `IsAdjoinRootMonic.minpoly_eq`. In the other direction, when $\alpha \in S$ is integral and $R[\alpha] = S$, `IsAdjoinRoot.mkOfAdjoinEqTop` builds a presentation of $S$ by the minimal polynomial of $\alpha$.

### Examples

**Example (The Gaussian integers).** Let $\varphi : \mathbb{Z}[X] \to \mathbb{Z}[i]$ be $g \mapsto g(i)$. It is surjective, since $a + b i = \varphi(a + b X)$. Its kernel contains $X^2 + 1$. If $\varphi(g) = 0$, division by the monic $X^2 + 1$ gives $g = (X^2 + 1) q + a + b X$, and then $a + b i = 0$, so $a = b = 0$ and $X^2 + 1 \mid g$. So $\varphi$ is a monic presentation by $X^2 + 1$ with root $i$, and $1, i$ is a basis of $\mathbb{Z}[i]$ over $\mathbb{Z}$. For $x = i^3 + 2 = \varphi(X^3 + 2)$, division gives $X^3 + 2 = (X^2 + 1) X + (2 - X)$, so the coordinates of $x$ are $(2, -1)$, and indeed $i^3 + 2 = 2 - i$.

**Example (Complex conjugation).** In the same way $g \mapsto g(i)$ is a presentation of $\mathbb{C}$ over $\mathbb{R}$ by $X^2 + 1$. The element $x = -i$ of $T = \mathbb{C}$ is also a root of $X^2 + 1$. The universal property, with $i$ the inclusion $\mathbb{R} \to \mathbb{C}$, gives a ring map $\psi : \mathbb{C} \to \mathbb{C}$ with $\psi(a) = a$ for real $a$ and $\psi(i) = -i$. So $\psi(a + b i) = a - b i$: the universal property proves that conjugation is a ring map, with no computation of products.

**Example (Two presentations with different roots).** The map $g \mapsto g(-i)$ is a second presentation of $\mathbb{Z}[i]$ by $X^2 + 1$, with root $-i$. The two presentations are different, since their roots differ. The map $g \mapsto g(1 + i)$ is a presentation of $\mathbb{Z}[i]$ by $X^2 - 2X + 2$, since $(1 + i)^2 - 2(1 + i) + 2 = 0$ and $\mathbb{Z}[1 + i] = \mathbb{Z}[i]$. So one ring has presentations by different polynomials, which is the reason the library has a structure for presentations and not only the type `AdjoinRoot f`.

**Counterexample (A presentation that is not monic).** The ring $\mathbb{Z}[1/2]$ has the presentation $g \mapsto g(1/2)$ by $2X - 1$ (Section 7, `Localization.awayEquivAdjoin`). It is not a finitely generated $\mathbb{Z}$-module: finitely many elements $a_k / 2^{m_k}$ generate only fractions with denominator at most $2^{\max m_k}$, which does not contain $1/2^{\max m_k + 1}$. So no presentation of $\mathbb{Z}[1/2]$ over $\mathbb{Z}$ is monic, and the theorem on the power basis needs the monic hypothesis.

### The library around it

Section 7 lists the other results of the module: `IsAdjoinRoot.map_eq_zero_iff`, the isomorphism `IsAdjoinRoot.algEquiv` of two presentations, the isomorphism `IsAdjoinRoot.adjoinRootAlgEquiv` with the model, and the basis `IsAdjoinRootMonic.basis` with its coordinates `IsAdjoinRootMonic.coeff`. The model of Section 3 has its own power basis `AdjoinRoot.powerBasis'` for a monic $f$, and the two agree under `AdjoinRoot.isAdjoinRootMonic`. The function `h.repr` is a choice and is not additive; only its class modulo $f$ is additive, and for a monic presentation `IsAdjoinRootMonic.modByMonicHom` is the additive replacement.

### Exercises

1. (A) Show that $g \mapsto g(\sqrt{2})$ is a monic presentation of $\mathbb{Z}[\sqrt{2}]$ by $X^2 - 2$, and compute the coordinates of $(1 + \sqrt{2})^3$ in the power basis.
2. (A) Show that a presentation by a unit of $R$ is a presentation of the zero ring, and that a presentation by $0$ is an isomorphism $R[X] \cong S$.
3. (A) Let $\varphi$ be a presentation of $S$ by $f$ and $u \in R$ a unit. Show that $\varphi$ is also a presentation of $S$ by $u f$, with the same root.
4. (B) Use the universal property to build a ring map $\psi : \mathbb{Z}[i] \to \mathbb{Z}/5$ with $\psi(i) = 2$. Show that its kernel is the ideal $(2 - i)$.
5. (B) Let $\varphi$ be a monic presentation of $S$ by $f$ of degree $n$. Show that the $R$-linear map $S \to S$, $x \mapsto \alpha x$, has the companion matrix of $f$ in the power basis.
6. (B) Let $p$ be a prime. Show that $\mathbb{Z}[\sqrt{p}] \subset \mathbb{R}$ has a presentation by $X^2 - p$, and use the proposition on the minimal polynomial with the criterion of Eisenstein (Section 2) to show that the minimal polynomial of $\sqrt{p}$ over $\mathbb{Z}$ is $X^2 - p$.
7. (C) Show that $\mathbb{Z}[X]/(2X - 1)$ is isomorphic to $\mathbb{Z}[1/2]$, by the universal property in both directions.

### Notes and history

The quotient $R[X]/(f)$ with the class of $X$ as a root is the standard way to build field extensions in Lang, *Algebra*, Chapter V. A ring of integers of the form $\mathbb{Z}[\alpha]$ is called monogenic. Not every ring of integers is monogenic, and the question whether a given one is monogenic leads to hard Diophantine equations. The structure `IsAdjoinRoot` separates the property of being a quotient by a root from one model of that quotient, so that a theorem proved for `AdjoinRoot f` can be used for $\mathbb{Z}[i]$, for $\mathbb{C}$ or for a ring of integers.

### Reference

<?reference?>
