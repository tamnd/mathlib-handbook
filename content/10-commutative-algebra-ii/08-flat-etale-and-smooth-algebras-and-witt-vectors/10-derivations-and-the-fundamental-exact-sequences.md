---
title: Derivations and the fundamental exact sequences
kind: theory
modules:
  - Mathlib.RingTheory.Derivation.Basic
  - Mathlib.RingTheory.Derivation.Lie
  - Mathlib.RingTheory.Derivation.ToSquareZero
  - Mathlib.RingTheory.Kaehler.Basic
  - Mathlib.RingTheory.Kaehler.TensorProduct
explains:
  E3: [Derivation, KaehlerDifferential.exact_mapBaseChange_map, KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange]
  E2: [Derivation.llcomp, Derivation.instLieAlgebra, derivationToSquareZeroOfLift, KaehlerDifferential.kerTotal, KaehlerDifferential.quotKerTotalEquiv, KaehlerDifferential.map, KaehlerDifferential.map_surjective, KaehlerDifferential.mapBaseChange_surjective, KaehlerDifferential.tensorKaehlerEquivBase, KaehlerDifferential.tensorKaehlerEquiv, KaehlerDifferential.isLocalizedModule_of_isLocalizedModule]
  E1: auto
lower:
  Derivation.llcomp: "the API of the definition Derivation: composition with a linear map, as a bilinear map"
  Derivation.instLieAlgebra: "a structure on the derivations of A into A, from the commutator of Derivation.commutator_apply"
  derivationToSquareZeroOfLift: "one direction of the bijection derivationToSquareZeroEquivLift between derivations and lifts"
  KaehlerDifferential.kerTotal: "a technical step of the construction of KaehlerDifferential by generators and relations"
  KaehlerDifferential.quotKerTotalEquiv: "the presentation of KaehlerDifferential by generators and relations, from its universal property"
  KaehlerDifferential.map: "the functoriality of KaehlerDifferential for a square of algebras, the maps in KaehlerDifferential.exact_mapBaseChange_map"
  KaehlerDifferential.map_surjective: "the surjectivity at the right end of the sequence of KaehlerDifferential.exact_mapBaseChange_map"
  KaehlerDifferential.mapBaseChange_surjective: "the surjectivity at the right end of the sequence of KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange"
  KaehlerDifferential.tensorKaehlerEquivBase: "the base change property of KaehlerDifferential for a pushout square"
  KaehlerDifferential.tensorKaehlerEquiv: "the form of KaehlerDifferential.tensorKaehlerEquivBase with the tensor product over A"
  KaehlerDifferential.isLocalizedModule_of_isLocalizedModule: "the case of KaehlerDifferential.tensorKaehlerEquivBase for a localization"
families: []
requires: [V07, V08, V10.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Derivations and the fundamental exact sequences

### Overview

The derivative of a polynomial obeys the product rule $(fg)' = fg' + gf'$. A derivation is a map that obeys this rule and nothing more. Derivations of the coordinate ring of a variety into the residue field at a point are the tangent vectors at that point, and derivations of a ring into itself are the vector fields. Section 1 defines the module of Kähler differentials $\Omega_{A/R}$ as the universal target of a derivation, so that $A$-linear maps $\Omega_{A/R} \to M$ are the same as derivations $A \to M$.

This section develops the tools that compute $\Omega_{A/R}$. The two fundamental exact sequences compare the differentials of the rings in a tower $R \to A \to B$, and of a ring and its quotient. Together with the polynomial case of Section 1, they compute $\Omega_{B/R}$ for every $R$-algebra $B$ of finite presentation: from a presentation $B = R[X_1, \dots, X_n]/J$, $\Omega_{B/R}$ is the quotient of the free module on the $dX_i$ by the differentials of the generators of $J$. The base change property says that differentials commute with extension of the base, and with localization.

The method of all the proofs is the same. A sequence $M_1 \to M_2 \to M_3 \to 0$ is exact when the sequence of $\operatorname{Hom}(-, N)$ is exact for every $N$. By the universal property, $\operatorname{Hom}(\Omega, N)$ is a module of derivations, and the statements about derivations are short computations with the product rule.

### Definitions

Let $R$ be a commutative ring, $A$ a commutative $R$-algebra and $M$ an $A$-module, with the $R$-module structure through $A$.

**Definition (Derivation).** An $R$-derivation of $A$ into $M$ is an $R$-linear map $D : A \to M$ with
$$D(ab) = a\,D(b) + b\,D(a) \quad \text{for all } a, b \in A.$$
The set of these maps is $\operatorname{Der}_R(A, M)$.

The first properties follow from the product rule. Since $D(1) = D(1 \cdot 1) = 2D(1)$, $D(1) = 0$, and so $D(r \cdot 1) = r\,D(1) = 0$ for $r \in R$. By induction, $D(a^n) = n a^{n-1} D(a)$. The sum of two derivations and the product of a derivation with an element of $A$ are derivations, so $\operatorname{Der}_R(A, M)$ is an $A$-module. Two derivations that agree on a set of generators of $A$ as an $R$-algebra are equal, by the product rule and linearity.

::: mathlib
`Derivation` · `Mathlib.RingTheory.Derivation.Basic`

`Derivation R A M` is a structure that extends `A →ₗ[R] M` by the field `map_one_eq_zero'` and the product rule `leibniz'`. It needs only a commutative semiring `A`, and for this reason it asks for `D 1 = 0` as a field. Over a ring with cancellation, `Derivation.mk'` builds a derivation from the product rule alone. Derivations form an `A`-module.

<?decl Derivation?>
:::

**Definition (Composition with a linear map).** For an $A$-linear map $\varphi : M \to N$ and a derivation $D : A \to M$, the composite $\varphi \circ D$ is a derivation $A \to N$. The map $(\varphi, D) \mapsto \varphi \circ D$ is $A$-bilinear.

It is the functoriality of $\operatorname{Der}_R(A, -)$ in the module. Under the universal property of $\Omega_{A/R}$, it is composition of linear maps.

**Definition (Presentation of the differentials).** Let $F$ be the free $A$-module with a basis element $[a]$ for each $a \in A$. Let $K \subseteq F$ be the submodule generated by the elements
$$[a + b] - [a] - [b], \qquad [ab] - a[b] - b[a], \qquad [r \cdot 1]$$
for $a, b \in A$ and $r \in R$.

So $F/K$ is the module generated by symbols $da$ with exactly the relations of a derivation. The proposition on the presentation below identifies it with $\Omega_{A/R}$.

**Definition (Functoriality of the differentials).** Consider a commutative square of rings: $R \to A$ and $S \to B$, with maps $R \to S$ and $A \to B$ that agree on $R$. The map $\Omega_{A/R} \to \Omega_{B/S}$ sends $da$ to $d(\bar a)$, where $\bar a$ is the image of $a$ in $B$.

It exists by the universal property: $a \mapsto d(\bar a)$ is an $R$-derivation of $A$ into $\Omega_{B/S}$, because $d$ kills the image of $S$ and so the image of $R$. Two cases are frequent. For a tower $R \to A \to B$ with $S = R$, it gives $B \otimes_A \Omega_{A/R} \to \Omega_{B/R}$, $b \otimes da \mapsto b\,da$. For a tower $R \to S \to B$ with $A = B$, it gives $\Omega_{B/R} \to \Omega_{B/S}$.

### Theorems and proofs

#### Derivations

**Proposition (The Lie algebra of derivations).** For $D_1, D_2 \in \operatorname{Der}_R(A, A)$, the commutator $[D_1, D_2] = D_1 \circ D_2 - D_2 \circ D_1$ is a derivation. With this bracket, $\operatorname{Der}_R(A, A)$ is a Lie algebra over $R$.

*Proof.* Expand with the product rule:
$$D_1(D_2(ab)) = D_1(a)D_2(b) + a\,D_1D_2(b) + D_1(b)D_2(a) + b\,D_1D_2(a).$$
The terms $D_1(a)D_2(b) + D_1(b)D_2(a)$ are symmetric in $D_1$ and $D_2$, so they cancel in the commutator, and $[D_1, D_2](ab) = a[D_1, D_2](b) + b[D_1, D_2](a)$. The bracket is bilinear, $[D, D] = 0$, and the Jacobi identity holds because it holds for commutators in the associative algebra of $R$-linear maps $A \to A$. $\square$

The next result explains why derivations appear in the theory of smooth and étale algebras of Section 2. A ring $B$ with an ideal $I$ such that $I^2 = 0$ is a square zero extension of $B/I$. Then $I$ is a module over $B/I$.

**Proposition (Derivations from lifts).** Let $B$ be an $A$-algebra through $g : A \to B$, let $I \subseteq B$ be an ideal with $I^2 = 0$, and let $f : A \to B$ be an $R$-algebra map with $f(a) \equiv g(a) \pmod I$ for all $a$. Then $D = f - g$ is an $R$-derivation of $A$ into $I$.

*Proof.* $D$ is $R$-linear with values in $I$. For $a, b \in A$,
$$f(ab) - g(ab) = f(a)\big(f(b) - g(b)\big) + \big(f(a) - g(a)\big)g(b) = \big(g(a) + D(a)\big)D(b) + D(a)\,g(b).$$
The term $D(a)D(b)$ lies in $I^2 = 0$, so $D(ab) = g(a)D(b) + g(b)D(a)$, which is the product rule for the $A$-module $I$. $\square$

Conversely, $g + D$ is a ring map for every derivation $D$, by the same computation. So the lifts of $A \to B/I$ to $B$ form a set on which $\operatorname{Der}_R(A, I)$ acts freely and transitively, when it is not empty. Section 4 states the bijection as `derivationToSquareZeroEquivLift`.

#### The presentation of the differentials

**Proposition (Presentation).** The map $F/K \to \Omega_{A/R}$, $[a] \mapsto da$, is an isomorphism of $A$-modules.

*Proof.* The map is well defined, since $d$ is a derivation and so kills $K$. The map $a \mapsto [a] \bmod K$ is an $R$-derivation of $A$ into $F/K$, by the choice of the relations. So the universal property gives an $A$-linear map $\Omega_{A/R} \to F/K$ with $da \mapsto [a]$. The two maps are inverse on the generators $da$ and $[a]$, so they are inverse. $\square$

The presentation shows that $\Omega_{A/R}$ is generated by the $da$, and that it is free on the $dX_i$ for a polynomial ring, since the relations then only express the product rule.

#### The first fundamental exact sequence

The proofs below use one lemma on modules.

**Lemma.** A sequence $M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3 \to 0$ of $B$-modules is exact if, for every $B$-module $N$, the sequence $0 \to \operatorname{Hom}(M_3, N) \to \operatorname{Hom}(M_2, N) \to \operatorname{Hom}(M_1, N)$, given by composition with $g$ and $f$, is exact.

*Proof.* For $N = M_3/g(M_2)$, the projection $M_3 \to N$ is $0$ after composition with $g$, so it is $0$, and $g$ is surjective. For $N = M_3$, exactness at $\operatorname{Hom}(M_2, N)$ gives $\operatorname{id} \circ g \circ f = 0$. For $N = M_2/f(M_1)$, the projection $p$ is $0$ after composition with $f$, so $p = q \circ g$ for some $q$, and $\ker g \subseteq \ker p = f(M_1)$. $\square$

**Theorem (First fundamental exact sequence).** Let $R \to A \to B$ be ring maps. Then the sequence of $B$-modules
$$B \otimes_A \Omega_{A/R} \xrightarrow{\ \alpha\ } \Omega_{B/R} \xrightarrow{\ \beta\ } \Omega_{B/A} \to 0$$
is exact, where $\alpha(b \otimes da) = b\,da$ and $\beta(db) = db$.

*Proof.* Let $N$ be a $B$-module. By the universal property, $\operatorname{Hom}_B(\Omega_{B/A}, N) = \operatorname{Der}_A(B, N)$ and $\operatorname{Hom}_B(\Omega_{B/R}, N) = \operatorname{Der}_R(B, N)$. By the adjunction of base change, $\operatorname{Hom}_B(B \otimes_A \Omega_{A/R}, N) = \operatorname{Hom}_A(\Omega_{A/R}, N) = \operatorname{Der}_R(A, N)$. Under these identifications, composition with $\beta$ is the inclusion $\operatorname{Der}_A(B, N) \subseteq \operatorname{Der}_R(B, N)$, and composition with $\alpha$ sends $D$ to $D \circ \varphi$, where $\varphi : A \to B$ is the structure map. So by the lemma it is enough to show that
$$0 \to \operatorname{Der}_A(B, N) \to \operatorname{Der}_R(B, N) \to \operatorname{Der}_R(A, N)$$
is exact. The first map is injective. An $R$-derivation $D$ of $B$ is $A$-linear if and only if $D(\varphi(a)b) = \varphi(a)D(b)$ for all $a$ and $b$. By the product rule, $D(\varphi(a)b) = \varphi(a)D(b) + b\,D(\varphi(a))$, so this holds if and only if $D(\varphi(a)) = 0$ for all $a$, that is, $D \circ \varphi = 0$. This is exactness at $\operatorname{Der}_R(B, N)$. $\square$

::: mathlib
`KaehlerDifferential.exact_mapBaseChange_map` · `Mathlib.RingTheory.Kaehler.Basic`

`Function.Exact (KaehlerDifferential.mapBaseChange R A B) (KaehlerDifferential.map R A B B)`, for a scalar tower `R → A → B`. The surjectivity at the right end is the separate lemma `KaehlerDifferential.map_surjective`.

<?decl KaehlerDifferential.exact_mapBaseChange_map?>
:::

**Proposition (The right end).** For ring maps $R \to S \to B$, the map $\Omega_{B/R} \to \Omega_{B/S}$ is surjective.

*Proof.* The image contains every $db$, and these generate $\Omega_{B/S}$. $\square$

#### The conormal sequence

**Theorem (Second fundamental exact sequence).** Let $A \to B$ be a surjective map of $R$-algebras with kernel $J$, so $B = A/J$. Then the sequence of $B$-modules
$$J/J^2 \xrightarrow{\ \delta\ } B \otimes_A \Omega_{A/R} \xrightarrow{\ \alpha\ } \Omega_{B/R} \to 0$$
is exact, where $\delta(j \bmod J^2) = 1 \otimes dj$.

*Proof.* First, $\delta$ is well defined: for $j, j' \in J$, $d(jj') = j\,dj' + j'\,dj$, and $1 \otimes j\,dj' = \bar j \otimes dj' = 0$ since $\bar j = 0$ in $B$. Let $N$ be a $B$-module. An $A$-linear map $J \to N$ kills $J^2$, because $J$ acts by $0$ on $N$, so $\operatorname{Hom}_B(J/J^2, N) = \operatorname{Hom}_A(J, N)$. With the identifications of the last proof, the lemma reduces the claim to the exactness of
$$0 \to \operatorname{Der}_R(B, N) \to \operatorname{Der}_R(A, N) \to \operatorname{Hom}_A(J, N),$$
where the first map is $D \mapsto D \circ \pi$ for the projection $\pi : A \to B$, and the second map is restriction to $J$. The restriction $E|_J$ of a derivation is $A$-linear, because $E(aj) = a\,E(j) + j\,E(a)$ and $jN = 0$. The first map is injective, because $\pi$ is surjective, and $D \circ \pi$ is $0$ on $J$. Conversely, let $E \in \operatorname{Der}_R(A, N)$ be $0$ on $J$. Then $E$ factors through an $R$-linear map $D : B \to N$, and $D$ satisfies the product rule because $E$ does. So $E = D \circ \pi$. $\square$

::: mathlib
`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` · `Mathlib.RingTheory.Kaehler.Basic`

For `algebraMap A B` surjective, `Function.Exact (KaehlerDifferential.kerCotangentToTensor R A B) (KaehlerDifferential.mapBaseChange R A B)`. The module $J/J^2$ is `(RingHom.ker (algebraMap A B)).Cotangent`. The surjectivity at the right end is `KaehlerDifferential.mapBaseChange_surjective`.

<?decl KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange?>
:::

**Proposition (The right end of the conormal sequence).** If $A \to B$ is surjective, then $B \otimes_A \Omega_{A/R} \to \Omega_{B/R}$ is surjective.

*Proof.* Each $b \in B$ is $\pi(a)$ for some $a$, so $db$ is the image of $1 \otimes da$. These elements generate $\Omega_{B/R}$. $\square$

#### Base change and localization

**Proposition (Base change).** Let $S$ and $A$ be $R$-algebras and $B = S \otimes_R A$. Then the map $S \otimes_R \Omega_{A/R} \to \Omega_{B/S}$, $s \otimes da \mapsto s\,d(1 \otimes a)$, is an isomorphism of $S$-modules. Equivalently, $B \otimes_A \Omega_{A/R} \cong \Omega_{B/S}$ as $B$-modules.

*Proof.* The two forms agree, because $B \otimes_A \Omega_{A/R} = (S \otimes_R A) \otimes_A \Omega_{A/R} \cong S \otimes_R \Omega_{A/R}$. For a $B$-module $N$, the $B$-linear maps $B \otimes_A \Omega_{A/R} \to N$ are the derivations $\operatorname{Der}_R(A, N)$, and the $B$-linear maps $\Omega_{B/S} \to N$ are the derivations $\operatorname{Der}_S(B, N)$. Restriction along $a \mapsto 1 \otimes a$ is a bijection between them: an $S$-derivation $D$ of $B$ is determined by its values on the generators $1 \otimes a$, and an $R$-derivation $E$ of $A$ extends by $D(s \otimes a) = s\,E(a)$, which is well defined since it is $R$-bilinear in $(s, a)$. Since the bijection holds for every $N$, the map is an isomorphism. $\square$

**Corollary (Localization).** Let $T \subseteq R$ be multiplicative. Then $\Omega_{T^{-1}A/T^{-1}R} \cong T^{-1}\Omega_{A/R}$, and the map $\Omega_{A/R} \to \Omega_{T^{-1}A/T^{-1}R}$ is a localization at $T$.

*Proof.* $T^{-1}A = T^{-1}R \otimes_R A$, so this is the base change with $S = T^{-1}R$, and $T^{-1}R \otimes_R \Omega_{A/R} = T^{-1}\Omega_{A/R}$. $\square$

### Examples

**Example (The derivative).** Let $k$ be a field and $A = k[X]$. The formal derivative $f \mapsto f'$ is a $k$-derivation of $A$ into $A$. Every derivation $D \in \operatorname{Der}_k(A, A)$ is $D(X)$ times it, since both agree on the generator $X$. So $\operatorname{Der}_k(k[X], k[X])$ is free of rank $1$ over $k[X]$.

**Example (Tangent vectors).** Let $A = k[X, Y]$, let $p = (x_0, y_0) \in k^2$, and let $k$ be an $A$-module through evaluation at $p$. For $(u, v) \in k^2$, the map $f \mapsto u\,\partial_X f(p) + v\,\partial_Y f(p)$ is a derivation $A \to k$. Every derivation $A \to k$ has this form, with $u = D(X)$ and $v = D(Y)$. So $\operatorname{Der}_k(A, k) \cong k^2$ is the tangent plane at $p$.

**Example (A Lie bracket).** On $k[X]$, let $D_1 = \partial_X$ and $D_2 = X\partial_X$. Then $[D_1, D_2](X) = D_1(X) - D_2(1) = 1$, so $[D_1, D_2] = \partial_X$. In characteristic $p > 0$, the binomial formula for $D^p(ab)$ shows that $D^p$ is a derivation for every derivation $D$. For $D = \partial_X$ it is $0$, because $\partial_X^p(X^n) = n(n-1)\cdots(n-p+1)X^{n-p}$, and a product of $p$ consecutive integers is a multiple of $p$.

**Example (Dual numbers).** Let $B = A[\varepsilon]/(\varepsilon^2)$ and $I = (\varepsilon)$, with $g : A \to B$ the inclusion. For a derivation $D : A \to A$, the map $a \mapsto a + D(a)\varepsilon$ is a ring map that lifts the identity of $A = B/I$. The proposition on lifts says that every lift has this form.

**Example (A tower).** Let $R = k$, $A = k[X]$ and $B = k[X, Y]$. The first fundamental sequence is
$$B\,dX \to B\,dX \oplus B\,dY \to \Omega_{B/A} \to 0,$$
and it gives $\Omega_{B/A} \cong B\,dY$, the differentials in the direction of $Y$ only. Here the first map is injective as well, which is a feature of smooth maps.

**Example (A conormal sequence).** Let $A = k[X]$, $J = (X^2)$ and $B = k[X]/(X^2)$. The sequence is $J/J^2 \to B\,dX \to \Omega_{B/k} \to 0$, and $X^2$ maps to $d(X^2) = 2X\,dX$. So $\Omega_{B/k} = B\,dX/(2X\,dX)$. If the characteristic of $k$ is not $2$, this is $k\,dX$, of dimension $1$. In characteristic $2$ it is $B\,dX$, of dimension $2$.

**Example (Base change).** Let $A = \mathbb{Z}[X]$ and $S = \mathbb{F}_p$. Then $B = \mathbb{F}_p[X]$, and the proposition gives $\Omega_{\mathbb{F}_p[X]/\mathbb{F}_p} \cong \mathbb{F}_p \otimes \Omega_{\mathbb{Z}[X]/\mathbb{Z}}$, free on $dX$, as the polynomial case of Section 1 predicts.

### The library around it

The names of this section, as Mathlib states them:

- `Derivation.llcomp`: the composition with linear maps as `(M →ₗ[A] N) →ₗ[A] Derivation R A M →ₗ[A] Derivation R A N`.
- `Derivation.instLieAlgebra`: the instance `LieAlgebra R (Derivation R A A)`, with the bracket given by `Derivation.commutator_apply`.
- `derivationToSquareZeroOfLift`: for an ideal `I` with `I ^ 2 = ⊥` and an algebra map `f` that lifts the structure map to `B ⧸ I`, the derivation `Derivation R A I` of the proposition on lifts.
- `KaehlerDifferential.kerTotal`: the submodule $K$ of the free module `S →₀ S` in the presentation.
- `KaehlerDifferential.quotKerTotalEquiv`: the isomorphism `((S →₀ S) ⧸ KaehlerDifferential.kerTotal R S) ≃ₗ[S] Ω[S⁄R]`.
- `KaehlerDifferential.map`: the map `Ω[A⁄R] →ₗ[A] Ω[B⁄S]` for a commutative square of algebras.
- `KaehlerDifferential.map_surjective`: the map `KaehlerDifferential.map R S B B` is surjective.
- `KaehlerDifferential.mapBaseChange_surjective`: for `algebraMap A B` surjective, `KaehlerDifferential.mapBaseChange R A B` is surjective.
- `KaehlerDifferential.tensorKaehlerEquivBase`: for `Algebra.IsPushout R S A B`, the isomorphism `TensorProduct R S Ω[A⁄R] ≃ₗ[S] Ω[B⁄S]`.
- `KaehlerDifferential.tensorKaehlerEquiv`: in the same situation, `TensorProduct A B Ω[A⁄R] ≃ₗ[B] Ω[B⁄S]`.
- `KaehlerDifferential.isLocalizedModule_of_isLocalizedModule`: if `S` is the localization of `R` at `p` and `A → B` is a localization at `p` as a map of modules, then `KaehlerDifferential.map R S A B` is a localization at `p`.

Section 1 of this chapter has the universal property, `KaehlerDifferential.linearMapEquivDerivation`, and the polynomial case. Section 4 has the computation rules for derivations, such as `Derivation.leibniz_pow`. The lemma `KaehlerDifferential.isBaseChange` states the base change property in the language of `IsBaseChange`, and `KaehlerDifferential.isLocalizedModule` is the form of the corollary on localization for a localization of rings. Section 6 extends the second fundamental sequence to the left with the naive cotangent complex.

### Exercises

1. (A) Show that $D(a^n) = n a^{n-1} D(a)$ for a derivation $D$ and $n \ge 1$.
2. (A) Show that $\operatorname{Der}_k(A, M) = 0$ when $A$ is a finite separable field extension of $k$.
3. (B) Let $A = k[X, Y]/(XY)$. Use the conormal sequence to compute $\Omega_{A/k}$, and find the dimension of $\Omega_{A/k} \otimes_A k$ at the origin.
4. (B) Show that the Jacobi identity holds for the bracket of derivations, from the Jacobi identity for commutators of linear maps.
5. (B) Let $L/K$ be a field extension and $K \subseteq E \subseteq L$. Write the first fundamental sequence for $K \to E \to L$, and show that $\Omega_{L/K} = 0$ when $L/E$ and $E/K$ are finite separable.
6. (B) Let $B = A[\varepsilon]/(\varepsilon^2)$. Show that the $A$-algebra maps $A[X] \to B$ correspond to the pairs $(x, y) \in A^2$, by $X \mapsto x + y\varepsilon$. Let $g$ and $f$ be the maps for $(x, 0)$ and $(x, y)$. Show that the derivation $f - g$ of the proposition on lifts is $h \mapsto y\,h'(x)\,\varepsilon$.
7. (C) Let $B = R[X_1, \dots, X_n]/(f_1, \dots, f_m)$. Show that $\Omega_{B/R}$ is the cokernel of the map $B^m \to B^n$ given by the Jacobian matrix $(\partial f_i/\partial X_j)$.

### Notes and history

The two fundamental exact sequences are in Matsumura, *Commutative Ring Theory*, Theorems 25.1 and 25.2, and in Eisenbud, *Commutative Algebra*, Section 16. The method of proof through $\operatorname{Hom}(-, N)$ and the universal property is the standard one. The Jacobian description of exercise 7 is the bridge from differentials to the Jacobian criterion of smoothness in Sections 7 and 8.

Mathlib constructs $\Omega_{A/R}$ as $I/I^2$ for the kernel $I$ of the multiplication $A \otimes_R A \to A$, and proves the presentation by generators and relations as a separate isomorphism. The exactness results are stated with `Function.Exact`, with the surjectivity at the right end as separate lemmas.

### Reference

<?reference?>
