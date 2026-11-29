---
title: Adjunctions, mates and comonads in a bicategory
kind: api
modules:
  - Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
  - Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
  - Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
  - Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
  - Mathlib.CategoryTheory.Bicategory.Monad.Basic
explains:
  E2: [CategoryTheory.Bicategory.Adjunction, CategoryTheory.Bicategory.Adjunction.comp, CategoryTheory.Bicategory.Equivalence, CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit, CategoryTheory.Pseudofunctor.mapAdjunction, CategoryTheory.Adjunction.toCat, CategoryTheory.Bicategory.mateEquiv, CategoryTheory.Bicategory.Adj, CategoryTheory.Bicategory.Comonad, CategoryTheory.Bicategory.Comonad.toOplax]
  E1: auto
lower:
  CategoryTheory.Bicategory.Adjunction: "the bicategory form of the adjunction of functors CategoryTheory.Adjunction, which Chapter 5 treats in full"
  CategoryTheory.Bicategory.Equivalence: "an adjunction with invertible unit and counit, the bicategory form of CategoryTheory.Equivalence of Chapter 2"
  CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit: "a constructor that corrects the counit, the bicategory form of CategoryTheory.Equivalence.mk of Chapter 2"
  CategoryTheory.Pseudofunctor.mapAdjunction: "a transport of an adjunction along a pseudofunctor, built from the comparison isomorphisms with no new idea"
families: []
requires: [V24.C05, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Adjunctions, mates and comonads in a bicategory

### Overview

An adjunction between two functors $F : C \to D$ and $G : D \to C$ is given by a unit $1 \to G F$ and a counit $F G \to 1$ that satisfy the two triangle identities. This definition uses only composition of functors, natural transformations and their whiskerings. So it makes sense in each bicategory: an adjunction between 1-morphisms $f : a \to b$ and $g : b \to a$ is a pair of 2-morphisms $\eta : \mathbb{1}_a \to f \gg g$ and $\varepsilon : g \gg f \to \mathbb{1}_b$ with the triangle identities, up to the associator and the unitors.

The results of Chapter 5 that use only this structure hold in each bicategory: adjunctions compose, an equivalence can be made an adjoint equivalence, and the mates of a square of adjunctions correspond. In the bicategory `Cat` these are the usual results. A comonad in a bicategory is a comonoid in the monoidal category of endomorphisms of an object. This section is the API of these notions.

### The library around it

#### Adjunctions

**Definition (Adjunction in a bicategory).** An adjunction $f \dashv g$ between 1-morphisms $f : a \to b$ and $g : b \to a$ is a pair of 2-morphisms $\eta : \mathbb{1}_a \to f \gg g$ and $\varepsilon : g \gg f \to \mathbb{1}_b$ that satisfy the two triangle identities. In $\mathbf{Cat}$, this is an adjunction of functors.

The structure `Bicategory.Adjunction f g`, with the notation `f ⊣ g` in the namespace `Bicategory`, has the fields `unit : 𝟙 a ⟶ f ≫ g` and `counit : g ≫ f ⟶ 𝟙 b`. The two composites
$$f \cong \mathbb{1}_a \gg f \xrightarrow{\eta \triangleright f} (f \gg g) \gg f \cong f \gg (g \gg f) \xrightarrow{f \triangleleft \varepsilon} f \gg \mathbb{1}_b \cong f$$
and its dual for $g$ are `Bicategory.leftZigzag η ε` and `Bicategory.rightZigzag η ε`. The triangle identities `Bicategory.Adjunction.left_triangle` and `Bicategory.Adjunction.right_triangle` say that they are the unitors. The lemma `Bicategory.Adjunction.ext` says that two adjunctions are equal when their units and counits are equal.

The identity 1-morphism is adjoint to itself, `Bicategory.Adjunction.id a`, with the unitors as unit and counit.

**Proposition.** If $f_1 \dashv g_1$ with $f_1 : a \to b$ and $f_2 \dashv g_2$ with $f_2 : b \to c$, then $f_1 \gg f_2 \dashv g_2 \gg g_1$.

*Proof sketch.* The unit is $\mathbb{1}_a \to f_1 \gg g_1 \cong f_1 \gg \mathbb{1}_b \gg g_1 \to f_1 \gg (f_2 \gg g_2) \gg g_1$, with $\eta_1$ and then $\eta_2$ whiskered by $f_1$ and $g_1$. The counit is built in the same way from $\varepsilon_1$ and $\varepsilon_2$. Each triangle identity is the triangle identity for $f_2 \dashv g_2$, whiskered on both sides, followed by the triangle identity for $f_1 \dashv g_1$, up to coherence isomorphisms. $\square$

This is `Bicategory.Adjunction.comp`, with `Bicategory.Adjunction.compUnit` and `Bicategory.Adjunction.compCounit`. The classes `Bicategory.IsLeftAdjoint f` and `Bicategory.IsRightAdjoint g` state that an adjoint exists, `Bicategory.rightAdjoint f` and `Bicategory.leftAdjoint g` choose one, and `Bicategory.Adjunction.ofIsLeftAdjoint` gives the adjunction.

#### Adjoint equivalences

**Definition (Adjoint equivalence in a bicategory).** An adjoint equivalence between objects $a$ and $b$ is an adjunction $f \dashv g$ with $f : a \to b$ whose unit and counit are invertible 2-morphisms. It is the bicategory form of an adjoint equivalence of categories.

An adjoint equivalence `Bicategory.Equivalence a b`, with the notation `a ≌ b`, is a pair of 1-morphisms `hom` and `inv` with invertible unit and counit, `unit : 𝟙 a ≅ hom ≫ inv` and `counit : inv ≫ hom ≅ 𝟙 b`, and the left triangle identity `Bicategory.Equivalence.left_triangle`. The right triangle identity follows, `Bicategory.Equivalence.right_triangle`, by `Bicategory.right_triangle_of_left_triangle`. An adjoint equivalence gives an adjunction, `Bicategory.Equivalence.adj`.

**Proposition.** Let $\eta : \mathbb{1}_a \cong f \gg g$ and $\varepsilon : g \gg f \cong \mathbb{1}_b$ be invertible 2-morphisms. Then there is an invertible $\varepsilon' : g \gg f \cong \mathbb{1}_b$ such that $(f, g, \eta, \varepsilon')$ is an adjoint equivalence.

*Proof sketch.* The left zigzag of $\eta$ and $\varepsilon$ is an invertible 2-morphism $\zeta : f \to f$, up to the unitors. Change $\varepsilon$ by the inverse of $\zeta$ whiskered by $g$: the new counit $\varepsilon'$ has the identity as left zigzag. This is the same argument as for equivalences of categories in Chapter 2. $\square$

This is `Bicategory.Equivalence.mkOfAdjointifyCounit`, with the new counit `Bicategory.adjointifyCounit η ε` and the identity `Bicategory.adjointifyCounit_left_triangle`.

#### Adjunctions under pseudofunctors and in Cat

**Proposition.** A pseudofunctor $F$ sends an adjunction $f \dashv g$ to an adjunction $F(f) \dashv F(g)$.

*Proof idea.* The unit is $\mathbb{1} \cong F(\mathbb{1}) \xrightarrow{F(\eta)} F(f \gg g) \cong F(f) \gg F(g)$, with the comparison isomorphisms of $F$, and the counit is built in the same way. The triangle identities for $F(f) \dashv F(g)$ are the images under $F$ of the triangle identities for $f \dashv g$, together with the coherence axioms of $F$ for the comparison isomorphisms. $\square$

This is `Pseudofunctor.mapAdjunction`, and `StrictPseudofunctor.mapAdjunction` is the version for strict pseudofunctors, where the comparisons are identities.

In the bicategory `Cat`, an adjunction between 1-morphisms is an adjunction between functors in the sense of Chapter 5. The function `Adjunction.toCat` sends an adjunction `F ⊣ G` of functors to an adjunction of the 1-morphisms `F.toCatHom` and `G.toCatHom`, and `Adjunction.ofCat` goes back. The lemmas `Adjunction.toCat_ofCat` and `Adjunction.ofCat_toCat` say that these are inverse, and `Adjunction.toCat_comp_toCat` says that `Adjunction.toCat` keeps composites.

#### Mates

Let $l_1 \dashv r_1$ with $l_1 : c \to d$ and $l_2 \dashv r_2$ with $l_2 : e \to f$, and let $g : c \to e$ and $h : d \to f$. A 2-morphism $\alpha : g \gg l_2 \to l_1 \gg h$ fills the square of left adjoints. Its *mate* is the 2-morphism $r_1 \gg g \to h \gg r_2$ in the square of right adjoints:
$$r_1 \gg g \xrightarrow{\eta_2} r_1 \gg g \gg l_2 \gg r_2 \xrightarrow{\alpha} r_1 \gg l_1 \gg h \gg r_2 \xrightarrow{\varepsilon_1} h \gg r_2,$$
up to the associators and unitors.

**Proposition.** The map that sends $\alpha$ to its mate is a bijection
$$(g \gg l_2 \to l_1 \gg h) \cong (r_1 \gg g \to h \gg r_2).$$

*Proof sketch.* An adjunction $l \dashv r$ gives bijections $(x \to l \gg y) \cong (r \gg x \to y)$ and $(x \gg l \to y) \cong (x \to y \gg r)$, `Bicategory.Adjunction.homEquiv₁` and `Bicategory.Adjunction.homEquiv₂`, by whiskering with the unit or the counit, and the triangle identities show that these are inverse to the maps in the other direction. The mate bijection is the composite of `homEquiv₂` for $l_2 \dashv r_2$ and `homEquiv₁` for $l_1 \dashv r_1$. $\square$

This is `Bicategory.mateEquiv adj₁ adj₂`, with `Bicategory.mateEquiv_apply` for the formula. The lemmas `Bicategory.mateEquiv_vcomp` and `Bicategory.mateEquiv_hcomp` say that the mate of a pasting of two squares, `Bicategory.leftAdjointSquare.vcomp` or `Bicategory.leftAdjointSquare.hcomp`, is the pasting of the mates. When $g$ and $h$ are identities, the bijection is `Bicategory.conjugateEquiv adj₁ adj₂ : (l₂ ⟶ l₁) ≃ (r₁ ⟶ r₂)`, and a 2-morphism is invertible exactly when its conjugate is, `Bicategory.conjugateEquiv_iso` and `Bicategory.conjugateIsoEquiv`. In `Cat` these are the mates of Chapter 5 Section 4, by `Bicategory.toNatTrans_mateEquiv` and `Bicategory.toNatTrans_conjugateEquiv`.

#### The bicategory of adjunctions

For a bicategory $B$, `Bicategory.Adj B` has the objects of $B$. A 1-morphism from $a$ to $b$ is an adjunction $l \dashv r$ with $l : a \to b$, the structure `Bicategory.Adj.Hom a b` with fields `l`, `r` and `adj`. A 2-morphism from $(l, r)$ to $(l', r')$ is a pair of 2-morphisms $\tau_l : l \to l'$ and $\tau_r : r' \to r$ that are conjugate, the structure `Bicategory.Adj.Hom₂`, with the condition that `Bicategory.conjugateEquiv` sends $\tau_l$ to $\tau_r$. Composition of 1-morphisms is composition of adjunctions, and the associator and unitors come from those of $B$ on each side. The forgetful pseudofunctor `Bicategory.Adj.forget₁` keeps the left adjoint. The lemmas `Bicategory.Adj.lIso` and `Bicategory.Adj.rIso` extract the isomorphisms of left and right adjoints from an isomorphism in `Adj B`, and `Bicategory.Adj.iso₂Mk` builds one. Pseudofunctors to `Adj Cat` describe families of categories with pullback and pushforward functors that are adjoint.

#### Comonads

For a 1-morphism $t : a \to a$, a comonad structure on $t$ is a comonoid structure on $t$ in the monoidal category of 1-morphisms from $a$ to $a$ of Section 2: `Bicategory.Comonad t`, with the counit `Bicategory.Comonad.counit : t ⟶ 𝟙 a` and the comultiplication `Bicategory.Comonad.comul : t ⟶ t ≫ t`. The identity 1-morphism is a comonad, `Bicategory.Comonad.instId`. In `Cat`, a comonad on the object $C$ is a comonad on the category $C$ in the sense of Chapter 6.

**Proposition.** A comonad in $B$ is the same as an oplax functor from the bicategory with one object, one 1-morphism and one 2-morphism to $B$.

*Proof sketch.* Such an oplax functor $F$ picks an object $a = F(\ast)$ and a 1-morphism $t = F(\mathbb{1}_\ast) : a \to a$. Its comparison 2-morphisms are $t = F(\mathbb{1}) \to \mathbb{1}_a$ and $t = F(\mathbb{1} \gg \mathbb{1}) \to F(\mathbb{1}) \gg F(\mathbb{1}) = t \gg t$, a counit and a comultiplication. The axioms of an oplax functor for the associator and the unitors are the coassociativity and counit laws. $\square$

The two directions are `Bicategory.Comonad.toOplax` and `Bicategory.Comonad.ofOplaxFromUnit`, with the trivial bicategory `LocallyDiscrete (Discrete Unit)`. So the comonads in $B$ form a bicategory, the bicategory of oplax functors of Section 5: `Bicategory.OplaxTrans.ComonadBicat B`, with the scoped instance `Bicategory.OplaxTrans.ComonadBicat.inst`. The constructor `Bicategory.OplaxTrans.ComonadBicat.mkOfComonad` makes an object from a comonad. Mathlib has no bicategory of monads yet.

#### Common errors

1. With the order of composition of Mathlib, the unit of `f ⊣ g` is `𝟙 a ⟶ f ≫ g`, which is $g \circ f$ in the notation of functors. Do not reverse the composite when moving from Chapter 5.
2. The 1-morphisms of `Cat` are not functors on the nose. Use `F.toCatHom` and `Adjunction.toCat` to move an adjunction of functors to the bicategory `Cat`.
3. A 2-morphism of `Bicategory.Adj B` has its right component in the opposite direction, from $r'$ to $r$. The two components are not independent: each determines the other by `Bicategory.conjugateEquiv`.

### Exercises

1. (A) Show that in the one-object bicategory of a monoidal category $C$, an adjunction between two objects $X$ and $Y$ is a duality between them in the sense of rigid monoidal categories.
2. (A) Show that the adjunction `Bicategory.Adjunction.id a` composed with an adjunction $f \dashv g$ is the adjunction $\mathbb{1} \gg f \dashv g \gg \mathbb{1}$ with unit and counit changed by the unitors.
3. (B) Prove `Bicategory.right_triangle_of_left_triangle` for invertible unit and counit.
4. (B) Let $l_1 \dashv r_1$ and $l_2 \dashv r_2$. Show that a 2-morphism $l_2 \to l_1$ is invertible exactly when its conjugate $r_1 \to r_2$ is invertible.
5. (B) Show that a pseudofunctor sends an adjoint equivalence to an adjoint equivalence.
6. (C) Describe the bicategory `Bicategory.Adj Cat`: its 1-morphisms are adjunctions of functors, and its 2-morphisms are pairs of conjugate natural transformations. Show that an isomorphism of two 1-morphisms in it is an isomorphism of the left adjoints.

### Reference

<?reference?>
