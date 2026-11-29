---
title: Mates, adjoint triples and partial adjoints
kind: api
modules:
  - Mathlib.CategoryTheory.Adjunction.Mates
  - Mathlib.CategoryTheory.Adjunction.CompositionIso
  - Mathlib.CategoryTheory.Adjunction.Whiskering
  - Mathlib.CategoryTheory.Adjunction.Restrict
  - Mathlib.CategoryTheory.Adjunction.Opposites
  - Mathlib.CategoryTheory.Adjunction.Evaluation
  - Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
  - Mathlib.CategoryTheory.Adjunction.Triple
  - Mathlib.CategoryTheory.Adjunction.Quadruple
  - Mathlib.CategoryTheory.Adjunction.Parametrized
  - Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
  - Mathlib.CategoryTheory.Adjunction.PartialAdjoint
explains:
  E2: [CategoryTheory.mateEquiv, CategoryTheory.conjugateEquiv, CategoryTheory.conjugateEquiv_comp, CategoryTheory.Adjunction.Triple.isIso_unit_iff_isIso_counit, CategoryTheory.Adjunction.Triple.fullyFaithfulEquiv, CategoryTheory.Functor.leftAdjointObjIsDefined_iff, CategoryTheory.Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top, CategoryTheory.Functor.leftAdjointObjIsDefined_colimit, CategoryTheory.Adjunction.preservesColimitsOfShape_iff, CategoryTheory.Adjunction.Triple.rightToLeft, CategoryTheory.Adjunction.Triple.whiskerRight_rightToLeft, CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff, CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₁_unit_app, CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₂_counit_app, CategoryTheory.Adjunction.Triple.leftToRight, CategoryTheory.Adjunction.Triple.whiskerLeft_leftToRight, CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff, CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₁_counit_app, CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₂_unit_app]
  E1: auto
lower:
  CategoryTheory.Adjunction.Triple.fullyFaithfulEquiv: "the data form of isIso_unit_iff_isIso_counit, from the units and counits of the two adjunctions of the triple"
  CategoryTheory.Adjunction.Triple.rightToLeft: "the comparison map H to F of a triple with fully faithful middle functor, a preimage under whiskering with G"
  CategoryTheory.Adjunction.Triple.whiskerRight_rightToLeft: "the defining equation of rightToLeft after whiskering with G"
  CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff: "a criterion for epimorphic components of rightToLeft, by the left adjoint G that preserves and the faithful G that reflects epimorphisms"
  CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₁_unit_app: "a variant of epi_rightToLeft_app_iff through the unit of the first adjunction, up to an isomorphism"
  CategoryTheory.Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₂_counit_app: "a variant of epi_rightToLeft_app_iff through the counit of the second adjunction, up to an isomorphism"
  CategoryTheory.Adjunction.Triple.leftToRight: "the comparison map F to H of a triple with fully faithful ends, a composite of a unit and an inverse unit"
  CategoryTheory.Adjunction.Triple.whiskerLeft_leftToRight: "the formula for leftToRight at objects in the image of G, from the triangle identities"
  CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff: "a criterion for monomorphic components of leftToRight, from whiskerLeft_leftToRight"
  CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₁_counit_app: "a variant of mono_leftToRight_app_iff at one object through the counit of the first adjunction"
  CategoryTheory.Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₂_unit_app: "a variant of mono_leftToRight_app_iff at one object through the unit of the second adjunction"
families: []
requires: [V24.C01, V24.C02, V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Mates, adjoint triples and partial adjoints

### Overview

Sections 1 and 2 study one adjunction at a time. This section collects the tools of the library that compare several adjunctions. The first tool is the calculus of mates: a natural transformation between two left adjoints determines a natural transformation between their right adjoints in the other direction, and the correspondence is a bijection. Many identities of the library, such as the uniqueness of adjoints and the formulas for composite adjoints, are special cases of this bijection.

The section then describes the constructions that move an adjunction to a new setting: to functor categories, to opposite categories and to full subcategories. It studies adjoint triples $F \dashv G \dashv H$ and adjoint quadruples, which appear in geometry and in the theory of sheaves, and adjunctions with a parameter, such as the adjunction between the tensor product and the internal Hom. The last part treats partial adjoints: a left adjoint that is defined only on some objects. This form gives a clean statement of the fact that the objects where a left adjoint exists are closed under colimits.

### The library around it

#### Mates and conjugates

A *two-square* is a natural transformation in a square of functors. Let $G : C \to E$ be the top side, $L_1 : C \to D$ the left side, $L_2 : E \to F$ the right side and $H : D \to F$ the bottom side. The type `TwoSquare G L₁ L₂ H` holds the transformations $\alpha : L_2 \circ G \Rightarrow H \circ L_1$. Let $L_1 \dashv R_1$ and $L_2 \dashv R_2$. The *mate* of $\alpha$ is a transformation $G \circ R_1 \Rightarrow R_2 \circ H$ in the square of the right adjoints, the composite
$$G R_1 \xrightarrow{\eta_2} R_2 L_2 G R_1 \xrightarrow{R_2 \alpha R_1} R_2 H L_1 R_1 \xrightarrow{R_2 H \varepsilon_1} R_2 H.$$
The bijection is `mateEquiv adj₁ adj₂ : TwoSquare G L₁ L₂ H ≃ TwoSquare R₁ H G R₂`. Its inverse uses the unit $\eta_1$ and the counit $\varepsilon_2$ in the same way. The lemmas `mateEquiv_apply` and `mateEquiv_symm_apply` give these formulas, and `unit_mateEquiv` and `mateEquiv_counit` state them as equations between components, which is the form that `simp` uses.

Mates respect the two ways to paste squares. The lemma `mateEquiv_vcomp` says that the mate of a horizontal pasting $\alpha \cdot \beta$ is the vertical pasting of the mates, and `mateEquiv_hcomp` says the converse for the composite adjunctions `adj₁.comp adj₃`. The lemma `mateEquiv_square` combines the two for a grid of four squares.

When $G$ and $H$ are identities, a two-square is a transformation $L_2 \Rightarrow L_1$ between two left adjoints of the same shape. Its mate is a *conjugate* transformation $R_1 \Rightarrow R_2$. The bijection is `conjugateEquiv adj₁ adj₂ : (L₂ ⟶ L₁) ≃ (R₁ ⟶ R₂)`, and `conjugateEquiv_apply_app` gives its component
$$R_1 X \xrightarrow{\eta_2} R_2 L_2 R_1 X \xrightarrow{R_2 \alpha} R_2 L_1 R_1 X \xrightarrow{R_2 \varepsilon_1} R_2 X.$$

**Proposition.** Conjugation is a contravariant functor: `conjugateEquiv_id` sends the identity to the identity, and `conjugateEquiv_comp` says that the conjugate of $\beta \circ \alpha$ is the composite of the conjugates in the reverse order. So `conjugateEquiv` sends isomorphisms to isomorphisms, and it reflects them.

*Proof sketch.* By the Yoneda lemma, a transformation $\alpha : L_2 \Rightarrow L_1$ is the same as a family of maps $\operatorname{Hom}(L_1 X, Y) \to \operatorname{Hom}(L_2 X, Y)$, natural in $X$ and $Y$. The two adjunctions turn it into a natural family $\operatorname{Hom}(X, R_1 Y) \to \operatorname{Hom}(X, R_2 Y)$, which is a transformation $R_1 \Rightarrow R_2$, again by Yoneda. Each step is a bijection and respects composition, with the reversal of order in the first step. A functor sends isomorphisms to isomorphisms. The converse holds because the inverse bijection is also functorial. $\square$

The instances `conjugateEquiv_iso` and `conjugateEquiv_symm_iso` record the first half, and `conjugateEquiv_of_iso` the second. The bijection `conjugateIsoEquiv` is the restriction to isomorphisms: `(L₂ ≅ L₁) ≃ (R₁ ≅ R₂)`. The lemma `iterated_mateEquiv_conjugateEquiv` says that the mate of a mate is a conjugate for the composite adjunctions. The uniqueness of adjoints of Section 2 is the conjugate of the identity between two left adjoints of the same functor.

The module `Mathlib.CategoryTheory.Adjunction.CompositionIso` applies conjugation to composites. Let $F_{01} \dashv G_{10}$, $F_{12} \dashv G_{21}$ and $F_{02} \dashv G_{20}$. An isomorphism $G_{21} \circ G_{10} \cong G_{20}$ between right adjoints gives an isomorphism $F_{12} \circ F_{01} \cong F_{02}$ between left adjoints. This is `Adjunction.leftAdjointCompIso`, built from the transformation `Adjunction.leftAdjointCompNatTrans`. The special case `Adjunction.leftAdjointIdIso` says that a left adjoint of a functor isomorphic to the identity is isomorphic to the identity. The lemmas `Adjunction.leftAdjointCompIso_comp_id` and `Adjunction.leftAdjointCompIso_id_comp` are the unit laws.

#### Moving an adjunction

Four small modules transport an adjunction $F \dashv G$, with $F : D \to E$.

1. `Adjunction.whiskerRight C adj` is the adjunction between the functors of postcomposition with $F$ and with $G$ on the functor categories $C \to D$ and $C \to E$. `Adjunction.whiskerLeft C adj` is the adjunction between precomposition with $G$ and precomposition with $F$, on functors out of $E$ and out of $D$. Note the order: precomposition reverses the roles.
2. `Adjunction.op adj` turns $G \dashv F$ into $F^{\mathrm{op}} \dashv G^{\mathrm{op}}$, and `Adjunction.unop` goes back. The variants `Adjunction.leftOp` and `Adjunction.rightOp` handle functors of the form `F.leftOp` and `F.rightOp`. The instances `Functor.IsLeftAdjoint.op` and `Functor.IsRightAdjoint.op` say that the opposite of a left adjoint is a right adjoint, and the converse.
3. `Adjunction.restrictFullyFaithful` restricts an adjunction $L' \dashv R'$ along fully faithful functors $i_C$ and $i_D$: if $L'$ and $R'$ map the images into the images, up to the given isomorphisms, then the restrictions $L$ and $R$ are adjoint.
4. The module `Mathlib.CategoryTheory.Adjunction.Evaluation` studies the evaluation functor $\operatorname{ev}_c : (C \to D) \to D$ at an object $c$. If $D$ has the coproducts indexed by the Hom sets of $C$, then $\operatorname{ev}_c$ has a left adjoint `evaluationLeftAdjoint D c`, which sends $d$ to the functor $c' \mapsto \coprod_{c \to c'} d$. The adjunction is `evaluationAdjunctionRight`. Dually, products give a right adjoint `evaluationRightAdjoint D c` with the adjunction `evaluationAdjunctionLeft`. As a corollary, `NatTrans.mono_iff_mono_app'` and `NatTrans.epi_iff_epi_app'` say that a transformation is a monomorphism or an epimorphism exactly when each component is one, under these hypotheses.

The two-line module `Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits` holds a test for colimits. Let $F \dashv G$ with $G : D \to C$ fully faithful, so that $D$ is reflective in $C$, and let $C$ have colimits of shape $J$. Then a functor $H : D \to E$ preserves colimits of shape $J$ if and only if $H \circ F$ does. This is `Adjunction.preservesColimitsOfShape_iff`, and `Adjunction.preservesColimitsOfSize_iff` is the form for all small shapes. One direction holds because $F$ preserves colimits. For the other, a colimit in $D$ is $F$ of the colimit in $C$ of its image under $G$, since the counit $F G \to 1$ is an isomorphism.

#### Adjoint triples and quadruples

An *adjoint triple* is a chain $F \dashv G \dashv H$ with $F, H : C \to D$ and $G : D \to C$. The structure `Adjunction.Triple F G H` holds the two adjunctions `adj₁ : F ⊣ G` and `adj₂ : G ⊣ H`. A standard example is the triple $\pi_0 \dashv \mathrm{disc} \dashv \Gamma$ for locally connected spaces: the set of components, the discrete space on a set and the set of points. Here the middle functor is fully faithful.

**Proposition.** In an adjoint triple, $F$ is fully faithful if and only if $H$ is fully faithful. Equivalently, the unit of $F \dashv G$ is an isomorphism if and only if the counit of $G \dashv H$ is one.

*Proof.* By Section 2, $F$ is fully faithful exactly when the unit $\eta : 1 \Rightarrow G F$ of $F \dashv G$ is an isomorphism, and $H$ is fully faithful exactly when the counit $\varepsilon : G H \Rightarrow 1$ of $G \dashv H$ is one. The two adjunctions compose to $G F \dashv G H$. The identity functor is adjoint to itself. Under these two adjunctions, $\eta : 1 \Rightarrow G F$ is a transformation between left adjoints, and its conjugate is a transformation $G H \Rightarrow 1$ between the right adjoints. A computation with the triangle identities shows that this conjugate is $\varepsilon$. Conjugation preserves and reflects isomorphisms, so $\eta$ is an isomorphism if and only if $\varepsilon$ is one. $\square$

The library states the first form as the equivalence `Adjunction.Triple.fullyFaithfulEquiv : F.FullyFaithful ≃ H.FullyFaithful` and the second as `Adjunction.Triple.isIso_unit_iff_isIso_counit`. Write $\eta_1, \varepsilon_1$ for the unit and counit of $F \dashv G$, and $\eta_2, \varepsilon_2$ for those of $G \dashv H$. By Section 2, a left adjoint is fully faithful exactly when its unit is an isomorphism, and a right adjoint is fully faithful exactly when its counit is one. So $G$ is fully faithful exactly when $\varepsilon_1$ is an isomorphism, and also exactly when $\eta_2$ is one. The rest of the module compares $F$ and $H$ in the two special cases.

**Definition (Comparison map of a triple with fully faithful middle).** Let $G$ be fully faithful. The transformation $\rho : H \Rightarrow F$ is the unique transformation with $G \rho_X = \eta_{1,X} \circ \varepsilon_{2,X}$ for each object $X$ of $C$.

It exists and is unique because $G$ is full and faithful, so each map $G H X \to G F X$ is $G$ of exactly one map $H X \to F X$, and the naturality of $\rho$ follows from faithfulness. This is `Adjunction.Triple.rightToLeft`, and `Adjunction.Triple.whiskerRight_rightToLeft` is the defining equation $\rho G = \eta_1 \circ \varepsilon_2$ for whiskered transformations. The lemmas `Adjunction.Triple.rightToLeft_eq_units` and `Adjunction.Triple.rightToLeft_eq_counits` give $\rho$ through the units and through the counits.

**Proposition.** Let $G$ be fully faithful, and let $X$ be an object of $C$. The following are equivalent: (1) $\rho_X$ is an epimorphism; (2) $H \eta_{1,X}$ is an epimorphism; (3) $F \varepsilon_{2,X}$ is an epimorphism; (4) $\eta_{1,X} \circ \varepsilon_{2,X}$ is an epimorphism.

*Proof.* The equations $\eta_{2,FX} \circ \rho_X = H \eta_{1,X}$ and $\rho_X \circ \varepsilon_{1,HX} = F \varepsilon_{2,X}$ hold, because both sides have the same image under the faithful functor $G$. The maps $\eta_{2,FX}$ and $\varepsilon_{1,HX}$ are isomorphisms, since $G$ is fully faithful. This gives (1) if and only if (2), and (1) if and only if (3). The map in (4) is $G \rho_X$. A left adjoint preserves epimorphisms, and $G$ is the left adjoint of $H$, so (1) implies (4). A faithful functor reflects epimorphisms, so (4) implies (1). $\square$

The three equivalences with (1) are `Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₁_unit_app`, `Adjunction.Triple.epi_rightToLeft_app_iff_epi_map_adj₂_counit_app` and `Adjunction.Triple.epi_rightToLeft_app_iff`. The last one has the extra hypothesis that $H$ preserves epimorphisms, which the Mathlib proof uses. The proof above does not need it.

**Definition (Comparison map of a triple with fully faithful ends).** Let $F$ and $H$ be fully faithful. The transformation $\lambda : F \Rightarrow H$ has the components $\lambda_X = (H \eta_{1,X})^{-1} \circ \eta_{2,FX} : F X \to H G F X \to H X$.

The inverse exists because $\eta_1$ is an isomorphism when $F$ is fully faithful. This is `Adjunction.Triple.leftToRight`.

**Proposition.** Let $F$ and $H$ be fully faithful. (a) For each object $Y$ of $D$, $\lambda_{GY} = \eta_{2,Y} \circ \varepsilon_{1,Y}$. (b) For each object $X$ of $C$, $\lambda_X$ is a monomorphism if and only if $\eta_{2,FX}$ is one, if and only if $\varepsilon_{1,HX}$ is one. (c) All components of $\lambda$ are monomorphisms if and only if all the maps $\eta_{2,Y} \circ \varepsilon_{1,Y}$ are.

*Proof.* (a) Two maps $F G Y \to H G Y$ are equal when they correspond to the same map $G F G Y \to G Y$ under $G \dashv H$, that is, when $\varepsilon_{2,GY} \circ G(-)$ agrees on them. By naturality of $\varepsilon_2$ and the triangle identity $\varepsilon_{2,G} \circ G \eta_2 = 1$, the map $\lambda_{GY}$ gives $\eta_{1,GY}^{-1}$. By the triangle identity of $G \dashv H$, the map $\eta_{2,Y} \circ \varepsilon_{1,Y}$ gives $G \varepsilon_{1,Y}$, and this is $\eta_{1,GY}^{-1}$ by the triangle identity $G \varepsilon_1 \circ \eta_{1,G} = 1$. (b) The equations $H \eta_{1,X} \circ \lambda_X = \eta_{2,FX}$ and $\lambda_X \circ F \varepsilon_{2,X} = \varepsilon_{1,HX}$ hold, and $H \eta_{1,X}$ and $F \varepsilon_{2,X}$ are isomorphisms. (c) One direction is (a). For the other, take $Y = F X$: then $\varepsilon_{1,FX}$ is an isomorphism, by the triangle identity and since $F \eta_{1,X}$ is one, so $\eta_{2,FX}$ is a monomorphism, and (b) applies. $\square$

Part (a) is `Adjunction.Triple.whiskerLeft_leftToRight`, in the form $G \lambda = \eta_2 \circ \varepsilon_1$. Part (b) is `Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₂_unit_app` and `Adjunction.Triple.mono_leftToRight_app_iff_mono_adj₁_counit_app`, and part (c) is `Adjunction.Triple.mono_leftToRight_app_iff`. Part (c) has no form at one object, because the components of $\lambda$ and of $\eta_2 \circ \varepsilon_1$ are indexed by different categories.

**Example.** In the triple $\pi_0 \dashv \mathrm{disc} \dashv \Gamma$ above, the middle functor is fully faithful. The map $\eta_{1,X} \circ \varepsilon_{2,X}$ sends a point of the discrete space on the points of $X$ to its component, so $\rho_X : \Gamma X \to \pi_0 X$ sends a point to its component. Each component has a point, so each $\rho_X$ is surjective, an epimorphism. In the triple $\mathrm{disc} \dashv U \dashv \mathrm{indisc}$ of the discrete space, the set of points and the indiscrete space, the two ends are fully faithful. Here $\lambda_S : \mathrm{disc}(S) \to \mathrm{indisc}(S)$ is the identity on points, a monomorphism, and $U$ is not fully faithful.

The construction `Adjunction.Triple.op` gives the opposite triple $H^{\mathrm{op}} \dashv G^{\mathrm{op}} \dashv F^{\mathrm{op}}$. Its two comparison maps are the opposites of $\lambda$ and $\rho$, by `Adjunction.Triple.leftToRight_op` and `Adjunction.Triple.op_rightToLeft`.

An *adjoint quadruple* $L \dashv F \dashv G \dashv R$ is the structure `Adjunction.Quadruple L F G R`, with the two triples `Adjunction.Quadruple.leftTriple` and `Adjunction.Quadruple.rightTriple`. Its main result is `Adjunction.Quadruple.epi_leftTriple_leftToRight_iff_mono_rightTriple_rightToLeft`: the transformation $L \Rightarrow G$ of the left triple is an epimorphism if and only if the transformation $R \Rightarrow F$ of the right triple is a monomorphism. The proof is a conjugation argument of the same kind.

#### Adjunctions with a parameter

Let $F : C_1 \to (C_2 \to C_3)$ and $G : C_1^{\mathrm{op}} \to (C_3 \to C_2)$ be bifunctors. An *adjunction with a parameter*, written `F ⊣₂ G` and given by the structure `ParametrizedAdjunction F G`, is a family of adjunctions $F(X_1, -) \dashv G(X_1, -)$ that is natural in $X_1$. The field `ParametrizedAdjunction.adj` gives the adjunction at $X_1$, and `ParametrizedAdjunction.homEquiv` the bijection
$$\operatorname{Hom}(F(X_1, X_2), X_3) \cong \operatorname{Hom}(X_2, G(X_1, X_3)).$$
The lemmas `ParametrizedAdjunction.homEquiv_naturality_one`, `ParametrizedAdjunction.homEquiv_naturality_two` and `ParametrizedAdjunction.homEquiv_naturality_three` state the naturality in each variable. The constructor `ParametrizedAdjunction.mk'` builds the structure from the adjunctions and the naturality in $X_1$ only. The main example is the tensor product and the internal Hom of a closed monoidal category of Chapter 7.

The module `Mathlib.CategoryTheory.Adjunction.ParametrizedLimits` has two results: for fixed $X_3$, the functor $X_1 \mapsto G(X_1, X_3)$ from $C_1^{\mathrm{op}}$ sends colimits of $C_1$ to limits. In Lean this is `ParametrizedAdjunction.preservesLimit_flip_obj` and `ParametrizedAdjunction.preservesLimitsOfShape_flip_obj`. For the internal Hom, it says that $[\operatorname{colim} X_j, Y] \cong \lim [X_j, Y]$.

#### Partial adjoints

Let $F : D \to C$. A left adjoint of $F$ need not exist, but its value at one object $X$ of $C$ can exist: an object $L X$ of $D$ with a bijection $\operatorname{Hom}(L X, Y) \cong \operatorname{Hom}(X, F Y)$ natural in $Y$. The property `Functor.leftAdjointObjIsDefined F` of objects of $C$ says that such an object exists. By `Functor.leftAdjointObjIsDefined_iff`, it holds at $X$ exactly when the functor $Y \mapsto \operatorname{Hom}(X, F Y)$ is corepresentable, so this is the pointwise form of the criterion of Chapter 3.

The full subcategory of these objects is `Functor.PartialLeftAdjointSource F`, and the functor `Functor.partialLeftAdjoint F` is the left adjoint on it, with the bijection `Functor.partialLeftAdjointHomEquiv`. The dual names are `Functor.rightAdjointObjIsDefined`, `Functor.PartialRightAdjointSource`, `Functor.partialRightAdjoint` and `Functor.partialRightAdjointHomEquiv`.

| Lean name | Statement |
|---|---|
| `Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top` | $F$ is a right adjoint if and only if the partial left adjoint is defined at every object |
| `Functor.leftAdjointObjIsDefined_of_adjunction` | an adjunction $G \dashv F$ makes the partial left adjoint defined everywhere |
| `Functor.leftAdjointObjIsDefined_of_isColimit` | the property is closed under colimits, when $D$ has colimits of the shape |
| `Functor.leftAdjointObjIsDefined_colimit` | the same for the chosen colimit `colimit R` |
| `Functor.rightAdjointObjIsDefined_limit` | the dual statement for limits |

**Proposition.** Let $R : J \to C$ be a diagram such that $L(R j)$ is defined for each $j$, and let $D$ have colimits of shape $J$. Then $L$ is defined at $\operatorname{colim} R$, with value $\operatorname{colim}_j L(R j)$.

*Proof.* For $Y$ in $D$, the universal properties of the two colimits and the pointwise bijections give
$$\operatorname{Hom}(\operatorname{colim}_j L R j, Y) \cong \lim_j \operatorname{Hom}(L R j, Y) \cong \lim_j \operatorname{Hom}(R j, F Y) \cong \operatorname{Hom}(\operatorname{colim} R, F Y).$$
Each step is natural in $Y$, so the functor $Y \mapsto \operatorname{Hom}(\operatorname{colim} R, F Y)$ is corepresentable. $\square$

The Lean proof builds the corepresentation `Functor.corepresentableByCompCoyonedaObjOfIsColimit` from this chain. A typical use: to construct a left adjoint, prove that it is defined on a class of objects that generates $C$ under colimits.

#### Common errors

1. The arguments of `mateEquiv` and `conjugateEquiv` are adjunctions, and the direction of a conjugate is reversed: `conjugateEquiv adj₁ adj₂` takes `L₂ ⟶ L₁`, not `L₁ ⟶ L₂`. A wrong order gives a type error that names `TwoSquare`.
2. `Adjunction.op` takes an adjunction `G ⊣ F` and gives `F.op ⊣ G.op`, so the left adjoint changes side. To dualize a statement about `F ⊣ G`, first decide which of the two functors is the left adjoint of the opposite.
3. `Functor.leftAdjointObjIsDefined F` is an `ObjectProperty` of the target of `F`, not of its source. The partial left adjoint of `F : D ⥤ C` goes from a full subcategory of `C` to `D`.

### Exercises

1. (A) Write the component of `conjugateEquiv adj₁ adj₂ α` for $\alpha$ the identity of a functor $L$ with two right adjoints, and show that it is the comparison isomorphism of the uniqueness of adjoints.
2. (A) Use `Adjunction.whiskerRight` to show that a left adjoint $F : D \to E$ induces a left adjoint between the functor categories $C \to D$ and $C \to E$, and describe its unit.
3. (B) Let $F \dashv G \dashv H$ with $G$ fully faithful. Show that there is a unique transformation $\tau : H \Rightarrow F$ such that $G \tau$ is the composite $G H \Rightarrow 1 \Rightarrow G F$ of the counit of $G \dashv H$ and the unit of $F \dashv G$, and compute $\tau$ for the triple $\pi_0 \dashv \mathrm{disc} \dashv \Gamma$.
4. (B) Compute `evaluationLeftAdjoint` for $C$ a discrete category with two objects and $D$ the category of sets, and check the adjunction by hand.
5. (B) Let $F : D \to C$ be the inclusion of the abelian groups into the groups. Show that the partial left adjoint is defined at every group, and use `Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top` to recover that $F$ is a right adjoint.
6. (C) Prove `Adjunction.Quadruple.epi_leftTriple_leftToRight_iff_mono_rightTriple_rightToLeft` from the conjugation of transformations and the fact that a left adjoint preserves epimorphisms.

### Reference

<?reference?>
