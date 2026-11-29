---
title: The lattice of subobjects and the subobject classifier
kind: api
modules:
  - Mathlib.CategoryTheory.Subobject.Lattice
  - Mathlib.CategoryTheory.Subobject.Limits
  - Mathlib.CategoryTheory.Subobject.ArtinianObject
  - Mathlib.CategoryTheory.Subobject.NoetherianObject
  - Mathlib.CategoryTheory.Subobject.Classifier.Defs
  - Mathlib.CategoryTheory.Subterminal
explains:
  E2: [CategoryTheory.Subobject.inf_eq_map_pullback, CategoryTheory.Subobject.isIso_iff_mk_eq_top, CategoryTheory.Limits.kernelSubobject_factors_iff, CategoryTheory.IsArtinianObject, CategoryTheory.IsNoetherianObject, CategoryTheory.exists_simple_subobject, CategoryTheory.Subobject.Classifier, CategoryTheory.hasSubobjectClassifier_iff_isRepresentable, CategoryTheory.IsSubterminal, CategoryTheory.subterminalsEquivMonoOverTerminal, CategoryTheory.Subobject.Classifier.representableBy, CategoryTheory.SubobjectRepresentableBy.classifier]
  E1: auto
lower:
  CategoryTheory.Subobject.Classifier.representableBy: "the first direction of hasSubobjectClassifier_iff_isRepresentable, given as data"
  CategoryTheory.SubobjectRepresentableBy.classifier: "the second direction of hasSubobjectClassifier_iff_isRepresentable, given as data"
families: []
requires: [V24.C03, V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The lattice of subobjects and the subobject classifier

### Overview

Section 1 makes the subobjects of an object $X$ into a partial order $\mathrm{Sub}(X)$. In the category of sets, this order is the power set, which is a complete lattice. In a general category, the lattice operations exist when some limits and colimits exist. The meet of two subobjects is their pullback, the top is the identity, and the bottom is the map from an initial object. The join needs images and coproducts.

This section gives these operations and the subobjects that come from the limits of Chapter 4: the equalizer, the kernel and the image. Then it gives three uses of the order. Chain conditions on $\mathrm{Sub}(X)$ define the Artinian and Noetherian objects. A *subobject classifier* is an object $\Omega$ that represents the functor $X \mapsto \mathrm{Sub}(X)$, as the two-element set does in the category of sets. A *subterminal* object is a subobject of the terminal object.

### The library around it

#### Meets, joins, top and bottom

The order on `Subobject X` is defined for each category. The other operations need instances.

| Operation | Hypothesis | Lean instance |
|---|---|---|
| top $\top = \mathrm{mk}(\mathrm{id}_X)$ | none | `CategoryTheory.Subobject.orderTop` |
| meet $P \sqcap Q$ by pullback | `HasPullbacks C` | `CategoryTheory.Subobject.semilatticeInf` |
| bottom by the initial object | `HasInitial C`, `CategoryTheory.Limits.InitialMonoClass C` | `CategoryTheory.Subobject.orderBot` |
| join $P \sqcup Q$ by the image of a coproduct | `HasImages C`, `HasBinaryCoproducts C` | `CategoryTheory.Subobject.semilatticeSup` |
| lattice | all of the above for meets and joins | `CategoryTheory.Subobject.instLattice` |
| complete lattice | `CategoryTheory.LocallySmall`, `CategoryTheory.WellPowered`, wide pullbacks, images, coproducts, `CategoryTheory.Limits.InitialMonoClass` | `CategoryTheory.Subobject.instCompleteLattice` |

The class `CategoryTheory.Limits.InitialMonoClass C` says that each map out of the initial object is a monomorphism, so that this map is a subobject. The lemmas `CategoryTheory.Subobject.inf_le_left`, `CategoryTheory.Subobject.inf_le_right` and `CategoryTheory.Subobject.le_inf` give the universal property of the meet. The infimum of a set of subobjects is a wide pullback, `CategoryTheory.Subobject.widePullback`, and its supremum is the image of a coproduct, so the complete lattice needs the subobjects to form a small set, which is the condition `CategoryTheory.WellPowered` of Section 1.

**Proposition.** Let $C$ have pullbacks, and let $P$ and $Q$ be subobjects of $A$. Then $P \sqcap Q$ is the image of $Q$ under the pullback along the arrow of $P$, followed by the composite with this arrow: $P \sqcap Q = \mathrm{map}_P(P^*(Q))$.

*Proof.* Let $p : P \to A$ and $q : Q \to A$ be the arrows. The pullback $P^*(Q)$ is the projection $P \times_A Q \to P$, a monomorphism because $q$ is one. Its composite with $p$ is the diagonal map $P \times_A Q \to A$. A subobject $R$ is below this map if and only if its arrow factors through both $p$ and $q$, by the universal property of the pullback. So it is the meet. $\square$

The statement is `CategoryTheory.Subobject.inf_eq_map_pullback`, and the square of the meet is `CategoryTheory.Subobject.inf_isPullback`. With images, `CategoryTheory.Subobject.exists_pullback_eq_inf_of_mono` says that $\exists_f(f^*(Q)) = Q \sqcap \mathrm{mk}(f)$ for a monomorphism $f$. In terms of factorization, `CategoryTheory.Subobject.inf_factors` says that a morphism factors through $P \sqcap Q$ if and only if it factors through both, and `CategoryTheory.Subobject.sup_factors_of_factors_left` gives one direction for the join. The subobjects of a subobject $Y$ of $X$ are the subobjects of $X$ below $Y$, by the order isomorphism `CategoryTheory.Subobject.subobjectOrderIso`.

**Proposition.** Let $f$ be a monomorphism. Then $f$ is an isomorphism if and only if $\mathrm{mk}(f) = \top$.

*Proof.* If $f : A \to X$ is an isomorphism, then $f$ is an isomorphism over $X$ from $f$ to $\mathrm{id}_X$, so $\mathrm{mk}(f) = \mathrm{mk}(\mathrm{id}_X)$ by Section 1. Conversely, if $\mathrm{mk}(f) = \mathrm{mk}(\mathrm{id}_X)$, there is an isomorphism $i : A \cong X$ with $i \gg \mathrm{id}_X = f$, so $f = i$. $\square$

The statement is `CategoryTheory.Subobject.isIso_iff_mk_eq_top`, with the form `CategoryTheory.Subobject.isIso_arrow_iff_eq_top` for the arrow of a subobject. In a balanced category, `CategoryTheory.Subobject.epi_iff_mk_eq_top` replaces the isomorphism by an epimorphism. With a zero object, `CategoryTheory.Subobject.bot_eq_zero` says that the bottom is the class of $0 \to X$, `CategoryTheory.Subobject.mk_eq_bot_iff_zero` says that $\mathrm{mk}(f) = \bot$ if and only if $f = 0$, and `CategoryTheory.Subobject.nontrivial_of_not_isZero` says that a nonzero object has two different subobjects.

The pullbacks make the subobjects into a functor $C^{\mathrm{op}} \to \mathbf{Type}$, `CategoryTheory.Subobject.functor C`, which is the presheaf `CategoryTheory.Subobject.presheaf C` of Section 1 in another form.

#### Equalizer, kernel and image subobjects

An equalizer is a monomorphism, so it gives a subobject. The module `Mathlib.CategoryTheory.Subobject.Limits` names these subobjects and states when a morphism factors through them.

| Lean name | Subobject | Factorization criterion |
|---|---|---|
| `CategoryTheory.Limits.equalizerSubobject f g` | the equalizer of $f, g : X \to Y$ | `CategoryTheory.Limits.equalizerSubobject_factors_iff`: $h$ factors if and only if $h \gg f = h \gg g$ |
| `CategoryTheory.Limits.kernelSubobject f` | the kernel of $f$ | `CategoryTheory.Limits.kernelSubobject_factors_iff`: $h$ factors if and only if $h \gg f = 0$ |
| `CategoryTheory.Limits.imageSubobject f` | the image of $f$ | `CategoryTheory.Limits.imageSubobject_le_mk`: the image is below each monomorphism that $f$ factors through |

The isomorphisms `CategoryTheory.Limits.kernelSubobjectIso` and `CategoryTheory.Limits.imageSubobjectIso` compare the chosen representatives with the objects `kernel f` and `image f` of Chapter 4. The morphism `CategoryTheory.Limits.factorThruImageSubobject f` is the first factor of $f$ through its image, and `CategoryTheory.Limits.imageSubobject_arrow_comp` says that its composite with the arrow is $f$. The map `CategoryTheory.Limits.kernelSubobjectMap` is the map of kernels given by a commutative square, and `CategoryTheory.Limits.kernelOrderHom X` makes the passage to the kernel an order-reversing map from the quotient objects of $X$, that is, the subobjects of $X$ in $C^{\mathrm{op}}$, to the subobjects of $X$.

#### Artinian and Noetherian objects

An object $X$ is *Noetherian* if each increasing chain of subobjects $P_0 \le P_1 \le \cdots$ is constant after some index, and *Artinian* if each decreasing chain is. The library states these as properties of the order: `CategoryTheory.IsNoetherianObject X` says that `Subobject X` is well-founded for $>$, and `CategoryTheory.IsArtinianObject X` that it is well-founded for $<$. The lemmas `CategoryTheory.isNoetherianObject_iff_monotone_chain_condition` and `CategoryTheory.isArtinianObject_iff_antitone_chain_condition` give the chain forms. The properties of objects are `CategoryTheory.isNoetherianObject` and `CategoryTheory.isArtinianObject`, both closed under subobjects by `CategoryTheory.isNoetherianObject_of_mono` and `CategoryTheory.isArtinianObject_of_mono`.

**Theorem.** Let $C$ have a zero object and zero morphisms, and let $X$ be a nonzero Artinian object. Then $X$ has a simple subobject.

*Proof.* The subobjects of $X$ form a nontrivial order with a bottom, because $X$ is not zero. The order is well-founded for $<$, so the set of subobjects other than $\bot$ has a minimal element $Y$. This $Y$ is an atom of $\mathrm{Sub}(X)$: the only subobject below it is $\bot$. A subobject of $Y$ is a subobject of $X$ below $Y$, by `CategoryTheory.Subobject.subobjectOrderIso`, so $Y$ has exactly two subobjects, $0$ and $Y$. This is the definition of a simple object. $\square$

The statement is `CategoryTheory.exists_simple_subobject`, and `CategoryTheory.simpleSubobject` chooses such a subobject. The category classes `Noetherian C` and `Artinian C`, which ask for this property at each object, are in Volume 25.

#### The subobject classifier

In the category of sets, a subset $U \subseteq X$ is the same as its characteristic map $\chi_U : X \to \{0, 1\}$, and $U$ is the pullback of the point $1$ along $\chi_U$. A *subobject classifier* in a category $C$ is an object $\Omega$ with a monomorphism $\top : \Omega_0 \to \Omega$, where $\Omega_0$ is terminal, such that each monomorphism $m : U \to X$ is the pullback of $\top$ along exactly one map $\chi_m : X \to \Omega$.

The structure `CategoryTheory.Subobject.Classifier C` has the fields `CategoryTheory.Subobject.Classifier.Ω₀`, `CategoryTheory.Subobject.Classifier.Ω`, `CategoryTheory.Subobject.Classifier.truth`, `CategoryTheory.Subobject.Classifier.χ₀`, `CategoryTheory.Subobject.Classifier.χ`, `CategoryTheory.Subobject.Classifier.isPullback` and `CategoryTheory.Subobject.Classifier.uniq`. The field `CategoryTheory.Subobject.Classifier.isPullback` says that the square with sides $m$, $\chi_0(U)$, $\chi_m$ and $\top$ is a pullback, and the last field says that $\chi_m$ is the only map with this property. The object $\Omega_0$ is terminal, by `CategoryTheory.Subobject.Classifier.isTerminalΩ₀`, and `CategoryTheory.Subobject.Classifier.mkOfTerminalΩ₀` is the constructor for a known terminal object. The class `CategoryTheory.HasSubobjectClassifier C` says that a classifier exists, and then `HasSubobjectClassifier.Ω C`, `HasSubobjectClassifier.truth C` and `HasSubobjectClassifier.χ m` are the chosen data, with `CategoryTheory.HasSubobjectClassifier.isPullback_χ` and `CategoryTheory.HasSubobjectClassifier.unique`.

**Theorem.** A category $C$ with pullbacks has a subobject classifier if and only if the presheaf $X \mapsto \mathrm{Sub}(X)$ is representable.

*Proof.* Let $\Omega$ be a classifier. The map $\mathrm{Hom}(X, \Omega) \to \mathrm{Sub}(X)$, $\varphi \mapsto \varphi^*(\top)$, is natural in $X$, because a pullback of a pullback is a pullback. It is surjective, because each subobject is the pullback along its characteristic map, and injective by the uniqueness of the characteristic map. Conversely, let $\Omega$ represent the presheaf, and let $\top \in \mathrm{Sub}(\Omega)$ be the subobject that corresponds to $\mathrm{id}_\Omega$, as in the Yoneda lemma of Chapter 3. Naturality says that each subobject $P$ of $X$ is the pullback of $\top$ along the map that corresponds to $P$, and this map is unique. The source $\Omega_0$ of $\top$ is terminal. A map $X \to \Omega_0$ exists, because the top subobject $\mathrm{id}_X$ is a pullback of $\top$. It is unique, because for each $\pi : X \to \Omega_0$ the square with sides $\mathrm{id}_X$, $\pi$, $\pi \gg \top$ and $\top$ is a pullback, as $\top$ is a monomorphism. So $\pi \gg \top$ is the unique map that classifies $\mathrm{id}_X$, and $\pi$ is determined because $\top$ is a monomorphism. $\square$

::: mathlib
`CategoryTheory.Subobject.Classifier.representableBy` · `Mathlib.CategoryTheory.Subobject.Classifier.Defs`

The first direction of the proof, as data. For a classifier `h` in a category with pullbacks, it gives a `RepresentableBy` structure on the presheaf of subobjects with the object `h.Ω`, that is, a bijection of `X ⟶ h.Ω` with the subobjects of `X`, natural in `X`.

<?decl CategoryTheory.Subobject.Classifier.representableBy?>
:::

::: mathlib
`CategoryTheory.SubobjectRepresentableBy.classifier` · `Mathlib.CategoryTheory.Subobject.Classifier.Defs`

The second direction. The abbreviation `CategoryTheory.SubobjectRepresentableBy Ω` is the type of representations of the presheaf of subobjects by `Ω`, and the definition builds a `Subobject.Classifier C` from one of them. It asks for `HasTerminal C` as well as `HasPullbacks C`.

<?decl CategoryTheory.SubobjectRepresentableBy.classifier?>
:::

The two directions are `CategoryTheory.Subobject.Classifier.representableBy` and `CategoryTheory.SubobjectRepresentableBy.classifier`, and the statement is `CategoryTheory.hasSubobjectClassifier_iff_isRepresentable`. Since a representing object is unique up to isomorphism, two classifiers have isomorphic objects $\Omega$, by `CategoryTheory.Subobject.Classifier.uniqueUpToIso`. An equivalence of categories transports a classifier, by `CategoryTheory.Subobject.Classifier.ofEquivalence`.

A category with a classifier has more structure. Each monomorphism is the pullback of $\top$, which is a split monomorphism because its source is terminal. So each monomorphism is regular, by the instance `CategoryTheory.HasSubobjectClassifier.isRegularMonoCategory`, and a faithful functor out of $C$ reflects isomorphisms, by `CategoryTheory.HasSubobjectClassifier.reflectsIsomorphisms`. The classifier of presheaves and of sheaves on a site is in Volume 25.

#### Subterminal objects

An object $A$ is *subterminal* if for each object $Z$ there is at most one morphism $Z \to A$. The predicate is `CategoryTheory.IsSubterminal A`, and `CategoryTheory.IsSubterminal.def` unfolds it. With a terminal object, $A$ is subterminal if and only if the map $A \to \top$ is a monomorphism, by `CategoryTheory.IsSubterminal.mono_terminal_from` and `CategoryTheory.isSubterminal_of_mono_terminal_from`. With binary products, it is subterminal if and only if the diagonal $A \to A \times A$ is an isomorphism, by `CategoryTheory.IsSubterminal.isIso_diag` and `CategoryTheory.isSubterminal_of_isIso_diag`.

The full subcategory of subterminal objects is `CategoryTheory.Subterminals C`. It is thin, by `CategoryTheory.subterminals_thin`, and `CategoryTheory.subterminalsEquivMonoOverTerminal` is the equivalence with $\mathrm{Mono}(\top)$ of Section 1. So the subterminal objects, up to isomorphism, are the subobjects of the terminal object. In the category of sheaves on a topological space, they are the open sets.

#### Common errors

1. The meet `P ⊓ Q` needs `HasPullbacks C`, and the join needs `HasImages C` and `HasBinaryCoproducts C`. Without these instances, the lattice notation does not elaborate.
2. `CategoryTheory.IsArtinianObject X` is a condition on decreasing chains, so `Subobject X` is well-founded for $<$, and `CategoryTheory.IsNoetherianObject X` is a condition on increasing chains. The two names are easy to exchange.
3. The field `Ω₀` of a classifier is a terminal object, but it is not the chosen object `⊤_ C`. Use `CategoryTheory.Subobject.Classifier.isTerminalΩ₀` to compare them.

### Exercises

1. (A) Show that in the category of types, the meet of two subobjects corresponds to the intersection of the two subsets.
2. (A) Prove that a terminal object is subterminal.
3. (B) Show that in the category of types, the type `Prop` with the map `fun _ => True` from the type with one element is a subobject classifier.
4. (B) Prove that the kernel subobject of $0 : X \to Y$ is $\top$.
5. (B) Prove that a subobject of a Noetherian object is Noetherian.
6. (C) Prove that in a category with a subobject classifier, each monomorphism is an equalizer of two maps into $\Omega$.

### Reference

<?reference?>
