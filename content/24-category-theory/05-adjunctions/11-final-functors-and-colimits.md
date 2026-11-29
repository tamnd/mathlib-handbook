---
title: Final functors, connected limits and sifted categories
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Final
  - Mathlib.CategoryTheory.Limits.Final.Connected
  - Mathlib.CategoryTheory.Limits.Final.ParallelPair
  - Mathlib.CategoryTheory.Limits.Final.Type
  - Mathlib.CategoryTheory.Limits.FinallySmall
  - Mathlib.CategoryTheory.Limits.IsConnected
  - Mathlib.CategoryTheory.Limits.Connected
  - Mathlib.CategoryTheory.Limits.Shapes.Connected
  - Mathlib.CategoryTheory.Limits.Sifted
explains:
  E2: [CategoryTheory.Functor.Final, CategoryTheory.Functor.Final.colimitIso, CategoryTheory.Functor.Final.coconesEquiv, CategoryTheory.Functor.final_of_isRightAdjoint, CategoryTheory.isConnected_iff_final_of_unique, CategoryTheory.Functor.bijective_colimitTypePrecomp, CategoryTheory.FinallySmall, CategoryTheory.prod_preservesConnectedLimits, CategoryTheory.IsSifted, CategoryTheory.IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty, CategoryTheory.IsSifted.of_final_functor_from_sifted]
  E1: auto
lower:
  CategoryTheory.IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty: "the main example of the class IsSifted, a criterion and not the characterization IsSifted.colim_preservesFiniteProducts_of_isSifted that the module exists to prove"
  CategoryTheory.IsSifted.of_final_functor_from_sifted: "a closure property of IsSifted along final functors, a corollary of IsSifted.of_colim_preservesFiniteProducts and Functor.Final.colimIso"
families: []
requires: [V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Final functors, connected limits and sifted categories

### Overview

A colimit over $D$ can often be computed over a smaller category $C$ with a functor $F : C \to D$. The condition is that $F$ is *final*: for each object $d$ of $D$, the category of pairs $(c, d \to F(c))$ is nonempty and connected. Then for each diagram $G : D \to E$, the colimit of $G$ is the colimit of $G \circ F$. A cofinal sequence in a directed set is the main example. The dual notion, an *initial* functor, computes limits.

Section 9 treats final functors between filtered categories and their relation to connected categories. This section gives the general API: the class `Functor.Final`, the transfer of colimits, cocones and preservation along a final functor, and the criteria for finality. It then explains finally small categories, limits of constant diagrams over a connected category, the preservation of connected limits by products, and sifted categories, whose colimits commute with finite products in the category of types.

### The library around it

#### The definition and the main theorem

Let $F : C \to D$. The class `Functor.Final F` asks that, for each `d : D`, the category `StructuredArrow d F` is connected. Its objects are pairs of an object $c$ and a map $d \to F(c)$. The dual class `Functor.Initial F` asks that each `CostructuredArrow F d` is connected.

**Theorem.** Let $F : C \to D$ be final and $G : D \to E$. A cocone over $G$ restricts to a cocone over $G \circ F$, and this gives an equivalence of the categories of cocones. So $G$ has a colimit if and only if $G \circ F$ has one, and then the canonical map $\mathrm{colim}(G \circ F) \to \mathrm{colim}(G)$ is an isomorphism.

*Proof sketch.* Let $s$ be a cocone over $G \circ F$ with point $X$. For an object $d$, choose $c$ and $u : d \to F(c)$, and define the leg at $d$ as $G(u)$ followed by $s_c$. Two choices are joined by a zigzag in `StructuredArrow d F`, and the cocone condition of $s$ shows that each step of the zigzag gives the same map. This is `Functor.Final.induction`. The legs are natural, so $s$ extends to a cocone over $G$, the cocone `Functor.Final.extendCocone`. The extension and the restriction are inverse up to isomorphism. $\square$

The equivalence is `Functor.Final.coconesEquiv F G`, and `Functor.Final.isColimitWhiskerEquiv` compares the limit properties. The isomorphism of chosen colimits is `Functor.Final.colimitIso F G : colimit (F ⋙ G) ≅ colimit G`, with `Functor.Final.ι_colimitIso_hom` for its legs. The existence statements are `Functor.Final.hasColimit_of_comp` and `Functor.Final.hasColimitsOfShape_of_final`, and the instance `Functor.Final.comp_hasColimit` goes the other way. A functor preserves the colimit of $G$ if and only if it preserves the colimit of $G \circ F$, `Functor.Final.preservesColimit_comp_iff`, and `Functor.Final.createsColimitOfComp` does the same for creation. The initial forms are `Functor.Initial.limitIso`, `Functor.Initial.conesEquiv` and `Functor.Initial.hasLimit_of_comp`.

#### Criteria for finality

| Lean name | Statement |
|---|---|
| `Functor.final_of_isRightAdjoint` | a right adjoint is final |
| `Functor.final_of_adjunction` | the same, with a given adjunction |
| `Functor.final_comp` | a composite of final functors is final |
| `Functor.final_of_final_comp` | if $F \circ G$ and $F$ are final, then $G$ is final |
| `Functor.final_of_natIso` | finality passes along a natural isomorphism |
| `Functor.final_fromPUnit_of_isTerminal` | the inclusion of a terminal object is final |
| `Functor.final_iff_isIso_colimit_pre` | $F$ is final if and only if `colimit.pre` is an isomorphism for each diagram of types |
| `Functor.final_of_colimit_comp_coyoneda_iso_pUnit` | finality from the colimits of the functors $\mathrm{Hom}(d, F(-))$ |

The last criterion is the definition read through the category of types. The colimit of $\mathrm{Hom}(d, F(-))$ is the set of connected components of `StructuredArrow d F`, so it is a point if and only if that category is connected. The duality is `Functor.final_of_initial_op`.

The module `Mathlib.CategoryTheory.Limits.Final.Connected` gives the extreme cases. A functor to a category with one object and one map is final if and only if its source is connected, `isConnected_iff_final_of_unique`. For a connected category $C$, the projections `Prod.fst` and `Prod.snd` from $C \times D$ are final, the instances `final_fst` and `final_snd`. The module `Mathlib.CategoryTheory.Limits.Final.ParallelPair` gives a test for the inclusion of a parallel pair $f, g : X \to Y$: if each object has a map from $X$, and each pair of maps $i, j$ from $X$ factors as $i = f a$ and $j = g a$ through one map $a$, then the pair is initial, `parallelPair_initial_mk`.

#### Colimits of types along a final functor

In the category of types, a colimit is a quotient of a disjoint union. For a final functor $F$ and a diagram $P : D \to$ `Type`, the map `Functor.colimitTypePrecomp F P` from the colimit type of $P \circ F$ to the colimit type of $P$ is a bijection, `Functor.bijective_colimitTypePrecomp`. The dual statement for sections is `Functor.bijective_sectionsPrecomp`, and `Functor.sectionsEquivOfInitial` is the equivalence of the sets of sections for an initial functor.

#### Finally small categories

A category $J$ is *finally small* if there is a small category $S$ with a final functor $S \to J$. The class is `FinallySmall J`, the model is `FinalModel J`, and the functor is `fromFinalModel J`. A category with a terminal object is finally small, by `instFinallySmallOfHasTerminal`, and an essentially small category is finally small, `finallySmall_of_essentiallySmall`. The main criterion is a weakly terminal set: $J$ is finally small if it is locally small and has a small set of objects such that each object has a map to one of them, `finallySmall_iff_exists_small_weakly_terminal_set`.

The point of the class is that colimits over a finally small $J$ exist in each cocomplete category, `hasColimitsOfShape_of_finallySmall`, even when $J$ is large. The dual notions are `InitiallySmall J`, `InitialModel J` and `hasLimitsOfShape_of_initiallySmall`.

#### Connected limits

The module `Mathlib.CategoryTheory.Limits.IsConnected` relates connectedness to colimits in the category of types. A category $J$ is connected if and only if the colimit of the constant diagram with value the one-point type is a point, `Types.isConnected_iff_colimit_constPUnitFunctor_iso_pUnit`. A category with a terminal or an initial object is connected, `isConnected_of_hasTerminal` and `isConnected_of_hasInitial`, and connectedness passes along final functors, `Functor.isConnected_iff_of_final`.

For a connected category $J$, the limit of the constant diagram with value $X$ is $X$ itself, `isLimitConstCone`, with the cone `constCone`. The shapes of equalizers and of wide pullbacks are connected, the instances `parallel_pair_connected` and `widePullbackShape_connected`, and `Mathlib.CategoryTheory.Limits.Shapes.Connected` adds `instIsConnectedWidePullbackShape`. A product shape is not connected, and the functor $X \times -$ does not preserve products in general. It does preserve each connected limit:

**Proposition.** Let $C$ have binary products and let $J$ be connected. Then the functor $X \times - : C \to C$ preserves limits of shape $J$.

*Proof sketch.* Let $c$ be a limit cone over $K : J \to C$. A cone over $X \times K$ with point $W$ has maps $W \to X \times K(j)$. Their first components $W \to X$ are equal for all $j$: the cone condition gives equality along each map of $J$, and $J$ is connected. So the cone is a map $W \to X$ and a cone over $K$, and the universal property of $c$ gives a unique map to $X \times c.\mathrm{pt}$. $\square$

The Lean statement is `prod_preservesConnectedLimits`. In the category of types, it says that $X \times -$ commutes with equalizers and pullbacks.

#### Sifted categories

A category $J$ is *sifted* if it is nonempty and the diagonal functor $J \to J \times J$ is final. The class is `IsSifted J`, and `IsSiftedOrEmpty J` drops the condition of being nonempty. A filtered category is sifted, and a nonempty category with binary coproducts is sifted, `IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty`. A sifted category is connected, the instance `IsSifted.instIsConnected`, and a product of sifted categories is sifted, `IsSifted.prod_isSifted`.

**Proposition.** Let $J$ be a nonempty category with binary coproducts. Then $J$ is sifted.

*Proof.* Let $(a, b)$ be an object of $J \times J$. An object of `StructuredArrow (a, b) (Functor.diag J)` is an object $c$ with maps $f : a \to c$ and $g : b \to c$. The object $(a \sqcup b, \iota_1, \iota_2)$ has a map to each object $(c, f, g)$, namely the map $[f, g] : a \sqcup b \to c$. So each object is joined to $(a \sqcup b, \iota_1, \iota_2)$ by one map, and the category is nonempty and connected. Thus the diagonal is final, and $J$ is nonempty by hypothesis. $\square$

::: mathlib
`CategoryTheory.IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty` · `Mathlib.CategoryTheory.Limits.Sifted`

An instance with the hypotheses `Nonempty C` and `HasBinaryCoproducts C`. The library first proves the instance `IsSiftedOrEmpty C` from binary coproducts alone, with the zigzag through the coproduct, and then adds the nonempty condition.

<?decl CategoryTheory.IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty?>
:::

**Proposition.** Let $C$ be sifted and let $F : C \to D$ be a final functor. Then $D$ is sifted.

*Proof idea.* The category $D$ is nonempty, because it contains $F(c)$ for an object $c$ of $C$. By `Functor.Final.colimIso`, the functor `colim` on `D ⥤ Type` is isomorphic to restriction along $F$ followed by `colim` on `C ⥤ Type`. Restriction preserves products, because products of functors are computed objectwise, and `colim` on `C ⥤ Type` preserves finite products because $C$ is sifted. So `colim` on `D ⥤ Type` preserves finite products, and the converse `IsSifted.of_colim_preservesFiniteProducts` shows that $D$ is sifted. $\square$

::: mathlib
`CategoryTheory.IsSifted.of_final_functor_from_sifted` · `Mathlib.CategoryTheory.Limits.Sifted`

The categories $C$ and $D$ can live in different universes. The proof replaces them by the small categories `AsSmall C` and `AsSmall D`, so that the characterization by colimits of types applies.

<?decl CategoryTheory.IsSifted.of_final_functor_from_sifted?>
:::

The main property is that sifted colimits commute with finite products of types. For a sifted $J$, the functor `colim` from `J ⥤ Type` preserves binary products, `IsSifted.colim_preservesBinaryProducts_of_isSifted`, and finite products, `IsSifted.colim_preservesFiniteProducts_of_isSifted`. The converse also holds: if `colim` preserves finite products, then $J$ is sifted, `IsSifted.of_colim_preservesFiniteProducts`. A final functor from a sifted category has a sifted target, `IsSifted.of_final_functor_from_sifted`. Reflexive coequalizers are the main example of sifted colimits that are not filtered.

#### Common errors

1. `Functor.Final F` is about `StructuredArrow d F`, maps from $d$ into the image of $F$. `Functor.Initial F` uses `CostructuredArrow F d`. Mixing the two gives the wrong notion for limits and colimits.
2. `Functor.Final.colimitIso F G` has the direction `colimit (F ⋙ G) ≅ colimit G`, with $F$ applied first. In Lean, `F ⋙ G` means first $F$, then $G$.
3. `FinallySmall J` does not make $J$ small. Instances that need `SmallCategory J` do not apply; use `hasColimitsOfShape_of_finallySmall`.

### Exercises

1. (A) Show that the inclusion of a terminal object of $D$ is a final functor.
2. (A) Prove that the inclusion of the even numbers into $\mathbb{N}$, as preorder categories, is final.
3. (B) Show that a right adjoint is final, by computing the categories `StructuredArrow d F` with the unit of the adjunction.
4. (B) Prove that a nonempty category with binary coproducts is sifted.
5. (B) Show that the functor $X \times -$ on the category of types does not preserve the coproduct of two sets when $X$ is empty, and explain why this does not contradict `prod_preservesConnectedLimits`.
6. (C) Prove that a final functor $F : C \to D$ with $C$ connected has a connected target $D$.

### Reference

<?reference?>
