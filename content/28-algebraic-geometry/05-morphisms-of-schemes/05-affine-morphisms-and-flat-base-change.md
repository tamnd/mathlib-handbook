---
title: Affine morphisms and flat base change
kind: theory
modules:
  - Mathlib.AlgebraicGeometry.Morphisms.Affine
  - Mathlib.AlgebraicGeometry.Morphisms.Descent
  - Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
explains:
  E3: [AlgebraicGeometry.isAffineOpen_of_isAffineOpen_basicOpen]
  E2: [AlgebraicGeometry.isAffineHom_isStableUnderBaseChange, AlgebraicGeometry.HasAffineProperty.descendsAlong_of_affineAnd, AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isPullback]
  E1: auto
lower:
  AlgebraicGeometry.isAffineHom_isStableUnderBaseChange: "a direct consequence of the affineness criterion and of HasAffineProperty.isStableUnderBaseChange"
  AlgebraicGeometry.HasAffineProperty.descendsAlong_of_affineAnd: "a general descent step for properties of the form affineAnd, with no instance in Mathlib yet"
  AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isPullback: "the IsPullback form of the instance IsSchemeTheoreticallyDominant.pullbackFst"
families: []
requires: [V09.C03, V10.C08, V28.C03, V28.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Affine morphisms and flat base change

### Overview

An affine scheme is determined by its ring of global sections, but it is not always easy to see that a given scheme is affine. This section proves the standard criterion: an open $U$ of a scheme is affine when elements $f_1, \dots, f_n$ of $\mathcal{O}_X(U)$ generate the unit ideal and each basic open $D(f_i)$ is affine. The criterion makes affineness a local property on the target, so that affine morphisms are stable under base change.

The section then treats two results on base change and descent. The first is a descent step for properties of the form $\operatorname{affineAnd}(Q)$ of Section 1, the variant of the theorem on descent from rings of Section 2. The second says that a quasi-compact scheme-theoretically dominant morphism stays scheme-theoretically dominant after a flat base change.

### Definitions

Let $X$ be a scheme, $U \subseteq X$ an open and $f \in \mathcal{O}_X(U)$. The *basic open* $D(f) \subseteq U$ is the set of points $x \in U$ at which the germ $f_x$ is a unit of the stalk $\mathcal{O}_{X,x}$. When $U = \operatorname{Spec} A$ is affine, $D(f)$ is the usual basic open of $\operatorname{Spec} A$ (Chapter 3).

For a scheme $X$ with $A = \mathcal{O}_X(X)$, let $\varphi_X : X \to \operatorname{Spec} A$ be the canonical morphism of Chapter 3. It is the unit of the adjunction between $\Gamma$ and $\operatorname{Spec}$, and $X$ is affine exactly when $\varphi_X$ is an isomorphism.

**Definition (Affine morphism).** As in Section 1, a morphism $f : X \to Y$ is *affine* when $f^{-1}(U)$ is affine for every affine open $U \subseteq Y$. For a property $Q$ of ring maps, the morphism $f$ has $\operatorname{affineAnd}(Q)$ when it is affine and $Q$ holds for $\mathcal{O}_Y(U) \to \mathcal{O}_X(f^{-1}U)$ for every affine open $U \subseteq Y$. Finite and integral morphisms of Section 2 are of this form.

**Definition (Descent).** As in Section 2, a property $P$ of morphisms *descends along* $P'$ when, for every $g : Y' \to Y$ with $P'$ and every $f : X \to Y$, the property $P$ of the base change $X \times_Y Y' \to Y'$ implies $P(f)$. A property $Q$ of ring maps *codescends along* $Q'$ when, for $A \to A'$ with $Q'$ and any $A \to B$, the property $Q$ of $A' \to B \otimes_A A'$ implies $Q$ of $A \to B$.

### Theorems and proofs

**Theorem (Affineness criterion).** Let $X$ be a scheme and $U \subseteq X$ an open. Let $s \subseteq \mathcal{O}_X(U)$ be a set that generates the unit ideal, such that $D(f)$ is affine for every $f \in s$. Then $U$ is affine.

*Proof.* The open subscheme $U$ has $\mathcal{O}_U(U) = \mathcal{O}_X(U)$, and the basic open of $f$ in $U$ is the basic open of $f$ in $X$. So it is enough to prove the claim for $U = X$. Write $A = \mathcal{O}_X(X)$.

Step 1: a finite cover. Since $s$ generates the unit ideal, there is an equation $1 = a_1 f_1 + \dots + a_n f_n$ with $a_i \in A$ and $f_i \in s$. Let $x \in X$. If no germ $(f_i)_x$ is a unit, then all of them lie in the maximal ideal of the local ring $\mathcal{O}_{X,x}$, and so does $1$. This is false, so $x \in D(f_i)$ for some $i$. Thus $X = D(f_1) \cup \dots \cup D(f_n)$.

Step 2: $X$ is quasi-compact. Each $D(f_i)$ is affine, so it is quasi-compact, and a finite union of quasi-compact sets is quasi-compact.

Step 3: $X$ is quasi-separated. Let $V, W \subseteq X$ be affine opens. Then
$$V \cap W = \bigcup_{i=1}^n \bigl(V \cap D(f_i)\bigr) \cap \bigl(W \cap D(f_i)\bigr).$$
The set $V \cap D(f_i)$ is the basic open of the restriction of $f_i$ to $V$, so it is a basic open of an affine scheme and is quasi-compact. The same is true for $W \cap D(f_i)$. These are two quasi-compact opens of the affine scheme $D(f_i)$. In $\operatorname{Spec} B$ a quasi-compact open is a finite union of basic opens, and $D(b) \cap D(c) = D(bc)$, so two quasi-compact opens meet in a quasi-compact open. Thus each term of the union is quasi-compact, and so is $V \cap W$. By Exercise 6 of Section 1, $X$ is quasi-separated.

Step 4: the cover of the target. For $a \in A$, a point $x \in X$ lies in $\varphi_X^{-1}(D(a))$ exactly when the prime $\varphi_X(x)$ does not contain $a$, that is, when $a_x$ is not in the maximal ideal of $\mathcal{O}_{X,x}$. So $\varphi_X^{-1}(D(a)) = D(a)$, the basic open of $a$ in $X$. The basic opens $D(f_1), \dots, D(f_n)$ of $\operatorname{Spec} A$ cover $\operatorname{Spec} A$, because a prime that contains every $f_i$ contains $1$.

Step 5: $\varphi_X$ is an isomorphism over each $D(f_i)$. By Steps 2 and 3, the proposition on sections over a basic open of Section 1 applies to $X$, and the restriction map $A \to \mathcal{O}_X(D(f_i))$ is the localization $A \to A_{f_i}$. By naturality of the canonical morphism, the restriction of $\varphi_X$ to $D(f_i) \to D(f_i) \subseteq \operatorname{Spec} A$ is the composite
$$D(f_i) \xrightarrow{\ \varphi_{D(f_i)}\ } \operatorname{Spec} \mathcal{O}_X(D(f_i)) = \operatorname{Spec} A_{f_i} \longrightarrow \operatorname{Spec} A.$$
The first map is an isomorphism because $D(f_i)$ is affine. The second map is the open immersion of $\operatorname{Spec} A_{f_i}$ onto $D(f_i) \subseteq \operatorname{Spec} A$. So $\varphi_X^{-1}(D(f_i)) \to D(f_i)$ is an isomorphism.

Step 6: conclusion. Being an isomorphism is local on the target (Section 1). By Steps 4 and 5, $\varphi_X$ is an isomorphism over each member of an open cover of $\operatorname{Spec} A$. So $\varphi_X$ is an isomorphism and $X$ is affine. $\square$

The hypothesis on the unit ideal cannot be weakened to the condition that the sets $D(f)$ for $f \in s$ cover $U$; see the counterexample below.

**Corollary (Affine morphisms are local on the target).** Let $f : X \to Y$ be a morphism with $Y$ affine, and let $r_1, \dots, r_n \in \mathcal{O}_Y(Y)$ generate the unit ideal. If every $f^{-1}(D(r_j))$ is affine, then $X$ is affine. So a morphism is affine if and only if $f^{-1}(U_j)$ is affine for the members $U_j$ of one affine open cover of $Y$.

*Proof.* Let $f^\sharp : \mathcal{O}_Y(Y) \to \mathcal{O}_X(X)$ be the map on global sections. The elements $f^\sharp(r_j)$ generate the unit ideal of $\mathcal{O}_X(X)$, since the image of the equation $1 = \sum_j b_j r_j$ is an equation of the same form. The preimage $f^{-1}(D(r_j))$ is the basic open $D(f^\sharp(r_j))$ of $X$. The affineness criterion with $U = X$ gives that $X$ is affine. Also, if $X$ is affine, then $f^{-1}(D(r)) = D(f^\sharp(r))$ is affine for each $r$. Thus the property that the source is affine is a local affine target property in the sense of Section 1, and the second claim is the statement that $\operatorname{targetAffineLocally}$ of a local property can be tested on one affine open cover. $\square$

**Proposition (Base change of affine morphisms).** Let $f : X \to Y$ be affine and $g : Y' \to Y$ any morphism. Then the base change $f' : X \times_Y Y' \to Y'$ is affine.

*Proof.* By the corollary, it is enough to show that $f'^{-1}(V)$ is affine for each affine open $V = \operatorname{Spec} A'$ of $Y'$ with $g(V) \subseteq U = \operatorname{Spec} A$ for an affine open $U$ of $Y$, because these $V$ cover $Y'$. Over such $V$ the base change is the base change of $f^{-1}(U) = \operatorname{Spec} B \to \operatorname{Spec} A$ along $\operatorname{Spec} A' \to \operatorname{Spec} A$, and its source is $\operatorname{Spec}(B \otimes_A A')$, which is affine. $\square$

**Theorem (Descent for affine properties).** Let $P$ be a property of morphisms, stable under base change, with the affine property $\operatorname{affineAnd}(Q)$, where $Q$ respects isomorphisms of rings. Let $P'$ be a property stable under base change and composition. Suppose that:

1. $P'$ holds for every surjective local isomorphism;
2. $P'(\operatorname{Spec} \psi)$ implies $Q'(\psi)$ for every ring map $\psi$;
3. affine morphisms descend along $P'$;
4. $Q$ codescends along $Q'$.

Then $P$ descends along the quasi-compact morphisms with $P'$.

*Proof idea.* Let $g : Y' \to Y$ be quasi-compact with $P'$, and let the base change $f' : X' \to Y'$ of $f : X \to Y$ have $P$. Condition 1 and the quasi-compactness of $g$ reduce the problem to an affine $Y'$ and an affine $Y = \operatorname{Spec} A$: a finite disjoint union of affine opens of $Y'$ maps to $Y'$ by a surjective local isomorphism. Then $f'$ is affine, so $f$ is affine by Condition 3, and $X = \operatorname{Spec} B$. Now $Y' = \operatorname{Spec} A'$ and $X' = \operatorname{Spec}(B \otimes_A A')$. By Condition 2, $A \to A'$ has $Q'$; the property $Q$ holds for $A' \to B \otimes_A A'$; so Condition 4 gives $Q$ for $A \to B$, which is $P(f)$. $\square$

Mathlib does not yet prove Condition 3 for faithfully flat morphisms, so the theorem has no instance in the library at the commit of this book.

**Proposition (Flat base change of scheme-theoretic dominance).** Consider a pullback square of schemes with $Z = X \times_S Y$, projections $p_X : Z \to X$ and $p_Y : Z \to Y$, and morphisms $f : X \to S$, $g : Y \to S$. If $f$ is quasi-compact and scheme-theoretically dominant and $g$ is flat, then $p_Y$ is scheme-theoretically dominant.

*Proof idea.* For a quasi-compact $f$, scheme-theoretic dominance says that $\mathcal{O}_S(U) \to \mathcal{O}_X(f^{-1}U)$ is injective for every affine open $U$. Let $V = \operatorname{Spec} A' \subseteq Y$ be affine with $g(V) \subseteq U = \operatorname{Spec} A$. The map $A \to A'$ is flat, so the injective map $A \to \mathcal{O}_X(f^{-1}U)$ stays injective after $- \otimes_A A'$. Since $f^{-1}(U)$ is quasi-compact and $A'$ is flat over $A$, the ring $\mathcal{O}_X(f^{-1}U) \otimes_A A'$ maps injectively into $\mathcal{O}_Z(p_Y^{-1}V)$. So $A' \to \mathcal{O}_Z(p_Y^{-1}V)$ is injective, and the kernel of $p_Y$ is zero over each such $V$. These $V$ cover $Y$. $\square$

### Examples

**Example (A disjoint union).** Let $X = \operatorname{Spec} A \sqcup \operatorname{Spec} B$. Then $\mathcal{O}_X(X) = A \times B$. Put $e = (1, 0)$. Then $e$ and $1 - e$ generate the unit ideal, $D(e) = \operatorname{Spec} A$ and $D(1 - e) = \operatorname{Spec} B$ are affine, so $X$ is affine by the criterion. Indeed $X \cong \operatorname{Spec}(A \times B)$.

**Counterexample (The punctured plane).** Let $X = \mathbb{A}^2_k \setminus \{0\} = D(x) \cup D(y)$. The basic opens $D(x) = \operatorname{Spec} k[x, x^{-1}, y]$ and $D(y)$ are affine and cover $X$. By the example of the punctured plane in Chapter 4, Section 1, $\mathcal{O}_X(X) = k[x, y]$, and the elements $x, y$ do not generate the unit ideal of $k[x, y]$. The scheme $X$ is not affine: otherwise the inclusion $X \to \mathbb{A}^2_k$ is an isomorphism on global sections and so an isomorphism, but it misses the origin. So the criterion needs the unit ideal and not only a cover.

**Example (Base change of a closed immersion).** The closed immersion $\operatorname{Spec} k \to \mathbb{A}^1_k$ at $x = 0$ is affine. Its base change along the projection $\mathbb{A}^2_k \to \mathbb{A}^1_k$ to the coordinate $x$ is $\operatorname{Spec}(k \otimes_{k[x]} k[x, y]) = \operatorname{Spec} k[y] \to \mathbb{A}^2_k$, the line $x = 0$. It is affine, as the proposition says.

**Example (Flat base change of an open immersion).** The open immersion $D(x) \to \mathbb{A}^1_k$ is quasi-compact and scheme-theoretically dominant, since $k[x] \to k[x, x^{-1}]$ is injective. The projection $\mathbb{A}^2_k \to \mathbb{A}^1_k$ is flat. The base change is $D(x) \to \mathbb{A}^2_k$, and $k[x, y] \to k[x, x^{-1}, y]$ is injective.

**Counterexample (Base change that is not flat).** Base change $D(x) \to \mathbb{A}^1_k$ along the closed point $\operatorname{Spec} k \to \mathbb{A}^1_k$ at $x = 0$. The ring is $k[x, x^{-1}] \otimes_{k[x]} k = 0$, so the base change is $\varnothing \to \operatorname{Spec} k$. Its kernel is all of $k$, so it is not scheme-theoretically dominant. The map $k[x] \to k$ is not flat, so the proposition does not apply.

### The library around it

::: mathlib
`AlgebraicGeometry.isAffineOpen_of_isAffineOpen_basicOpen` · `Mathlib.AlgebraicGeometry.Morphisms.Affine`

The arguments are the open `U`, a set `s : Set Γ(X, U)` with `Ideal.span s = ⊤`, and the proof that `X.basicOpen i` is affine for `i ∈ s`. The proof reduces to the form `isAffine_of_isAffineOpen_basicOpen` for `U = ⊤`. That proof shows quasi-separatedness with `quasiSeparatedSpace_iff_forall_affineOpens`, quasi-compactness with `iSup_basicOpen_of_span_eq_top`, and then that `X.toSpecΓ` is an isomorphism over each basic open, with `Scheme.toSpecΓ_preimage_basicOpen`, `isIso_ΓSpec_adjunction_unit_app_basicOpen` and `HasAffineProperty.of_iSup_eq_top` for the class of isomorphisms.

<?decl AlgebraicGeometry.isAffineOpen_of_isAffineOpen_basicOpen?>
:::

The same file proves the corollary as an instance `HasAffineProperty @IsAffineHom fun X _ _ _ ↦ IsAffine X`. Its third field is the affineness criterion applied to the images of the generators under `f.appTop`.

- `AlgebraicGeometry.isAffineHom_isStableUnderBaseChange`: the instance `MorphismProperty.IsStableUnderBaseChange @IsAffineHom`, proved by `HasAffineProperty.isStableUnderBaseChange` from the case of affine schemes.
- `AlgebraicGeometry.HasAffineProperty.descendsAlong_of_affineAnd`: from `HasAffineProperty P (affineAnd Q)`, an instance `MorphismProperty.DescendsAlong @IsAffineHom P'`, `RingHom.RespectsIso Q` and `RingHom.CodescendsAlong Q Q'`, it gives `P.DescendsAlong (P' ⊓ @QuasiCompact)`; Conditions 1 and 2 are section variables of the file.
- `AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isPullback`: for `H : IsPullback pX pY f g` with `IsSchemeTheoreticallyDominant f`, `QuasiCompact f` and `Flat g`, it gives `IsSchemeTheoreticallyDominant pY`.

The proof of the last statement is in the instance `IsSchemeTheoreticallyDominant.pullbackSnd`. It uses `Scheme.Hom.app_injective`, the injectivity of `f.app U` for a quasi-compact scheme-theoretically dominant `f`, together with `CommRingCat.inr_injective_of_flat` and `mono_pushoutSection_of_isCompact_of_flat_right`. The instance `IsSchemeTheoreticallyDominant.pullbackFst` is the mirror form.

Common errors of a learner: the criterion needs `Ideal.span s = ⊤` in `Γ(X, U)`, and a cover of `U` by affine basic opens is not enough. In `descendsAlong_of_affineAnd` the class `DescendsAlong @IsAffineHom P'` is a hypothesis; Mathlib does not yet supply it for faithfully flat `P'`.

### Exercises

1. (A) Let $X$ be a scheme and $a \in \mathcal{O}_X(X)$. Show that $\varphi_X^{-1}(D(a))$ is the basic open of $a$ in $X$. *Hint:* The prime $\varphi_X(x)$ is the preimage of the maximal ideal of $\mathcal{O}_{X,x}$.
2. (A) Show that a finite disjoint union of affine schemes is affine. *Hint:* Use the idempotents of $\prod_i A_i$, as in the first example.
3. (B) Let $X$ be a scheme and $f, g \in \mathcal{O}_X(X)$ with $f + g = 1$. Suppose that $D(f)$ and $D(g)$ are affine. Show that $X$ is affine and that $\mathcal{O}_X(X)$ is the fiber product of $\mathcal{O}_X(D(f))$ and $\mathcal{O}_X(D(g))$ over $\mathcal{O}_X(D(fg))$. *Hint:* Use the criterion, then the sheaf condition.
4. (B) Show that the base change of a closed immersion is a closed immersion. *Hint:* Use the proposition on base change, and the equality $B/IB = A/I \otimes_A B$ for a ring map $A \to B$.
5. (B) Show that the inclusion $\mathbb{A}^2_k \setminus \{0\} \to \mathbb{A}^2_k$ is quasi-compact and scheme-theoretically dominant but not affine. *Hint:* The preimage of the affine open $\mathbb{A}^2_k$ is the punctured plane.
6. (C) Let $k \subseteq K$ be a field extension and $f : X \to Y$ a quasi-compact scheme-theoretically dominant morphism of $k$-schemes. Show that $f_K : X_K \to Y_K$ is scheme-theoretically dominant. Deduce that the image of $X_K$ is dense in $Y_K$. *Hint:* Every $k$-vector space is flat over $k$; for the second part, use the proposition on dominant morphisms into reduced schemes of Section 1.

### Notes and history

The affineness criterion is Exercise II.2.17 of Hartshorne and Tag 01QF of the Stacks project. Vakil calls the proposition on sections over a basic open, which the proof uses, the qcqs lemma. Grothendieck treated affine morphisms and their base change in EGA II.

The Mathlib Author of `Morphisms.Affine` and `Morphisms.SchemeTheoreticallyDominant` is Andrew Yang. The Mathlib Author of `Morphisms.Descent` is Christian Merten.

### Reference

<?reference?>
