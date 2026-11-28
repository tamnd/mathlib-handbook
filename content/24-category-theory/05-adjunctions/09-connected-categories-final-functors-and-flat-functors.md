---
title: Connected categories, final functors and flat functors
kind: api
modules:
  - Mathlib.CategoryTheory.IsConnected
  - Mathlib.CategoryTheory.Filtered.Connected
  - Mathlib.CategoryTheory.Filtered.CostructuredArrow
  - Mathlib.CategoryTheory.Filtered.Final
  - Mathlib.CategoryTheory.Filtered.FinallySmall
  - Mathlib.CategoryTheory.Filtered.Flat
  - Mathlib.CategoryTheory.Filtered.Grothendieck
  - Mathlib.CategoryTheory.Filtered.OfColimitCommutesFiniteLimit
  - Mathlib.CategoryTheory.Filtered.Small
  - Mathlib.CategoryTheory.Functor.Flat
  - Mathlib.CategoryTheory.Functor.TypeValuedFlat
explains:
  E2: [CategoryTheory.IsConnected, CategoryTheory.IsPreconnected, CategoryTheory.Zigzag, CategoryTheory.constant_of_preserves_morphisms, CategoryTheory.Functor.final_iff_of_isFiltered, CategoryTheory.Functor.final_iff_isFiltered_structuredArrow, CategoryTheory.IsFiltered.SmallFilteredIntermediate, CategoryTheory.RepresentablyFlat, CategoryTheory.preservesFiniteLimits_iff_flat, CategoryTheory.isFiltered_of_nonempty_limit_colimit_to_colimit_limit]
  E1: auto
families: []
requires: [V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Connected categories, final functors and flat functors

### Overview

A colimit over a category $J$ depends on the shape of $J$, and two properties of the shape appear again and again. A category is *connected* when any two objects are joined by a zigzag of morphisms. A colimit of a constant diagram over a connected category is the constant value, and limits of connected shape commute with many functors. A category is *filtered* when each finite diagram in it has a cocone, as in a directed set. Chapter 4 defined filtered categories and showed that filtered colimits of sets are simple to compute.

This section collects the library around these two notions. It defines connected categories by their zigzags, gives the criteria for a functor between filtered categories to be *final*, so that it does not change colimits, and replaces a large filtered category by a small one with the same colimits. It ends with *flat* functors, the functors $F$ whose comma categories $d \downarrow F$ are cofiltered. A functor between categories with finite limits is flat exactly when it preserves finite limits. The section needs filtered categories from Chapter 4 and the comma categories of Section 3.

### The library around it

#### Connected categories

The class `IsPreconnected J` says that each functor from $J$ to a discrete category is constant up to isomorphism, by its field `IsPreconnected.iso_constant`. The class `IsConnected J` adds that $J$ is nonempty. The definition by functors to discrete categories is convenient for the theory, and the library proves the equivalent forms:

| Lean name | Statement |
|---|---|
| `constant_of_preserves_morphisms` | a function on objects that is equal on the ends of each morphism is constant |
| `IsConnected.of_induct` | a set of objects that contains $j_0$ and is closed along morphisms in both directions contains all objects |
| `isPreconnected_induction` | a family of types that can be moved along morphisms in both directions is nonempty everywhere |
| `isPreconnected_zigzag` | any two objects are joined by a zigzag |
| `zigzag_isConnected` | a nonempty category in which any two objects are joined by a zigzag is connected |
| `nat_trans_from_is_connected` | a natural transformation between constant functors on a connected category has equal components |

A *zag* from $j_1$ to $j_2$, `Zag j₁ j₂`, is a morphism in one of the two directions, and `Zigzag` is the reflexive transitive closure of `Zag`. It is an equivalence relation, by `zigzag_equivalence`, and `Zigzag.setoid J` is the setoid. Its classes are the connected components of $J$. The proof of `isPreconnected_zigzag` applies the definition to the functor from $J$ to the discrete category on these classes: the functor is constant, so all objects are in one class.

The connected categories are closed under the usual constructions. The opposite is connected, by `isConnected_op`. A product of two connected categories is connected, by `IsConnected.prod`. An equivalence preserves the property, by `isConnected_of_equivalent`. A filtered category is connected, by `IsFiltered.isConnected`, because two objects have a common object under them. For a connected $J$, the constant functor `Functor.const J : C ⥤ J ⥤ C` is full, by `instFullFunctorConstOfIsConnected`. This is the reason that a colimit of a constant diagram over a connected category is the constant value. The module `Mathlib.CategoryTheory.Filtered.Connected` adds `IsFilteredOrEmpty.isPreconnected`, the form for a filtered category that may be empty.

#### Final functors between filtered categories

A functor $F : C \to D$ is final, `Functor.Final F`, when for each $d$ the comma category $d \downarrow F$ is connected. Then restriction along $F$ does not change colimits: a colimit over $D$ is the colimit of its restriction to $C$. A cofinal subsequence of a sequence has the same limit for this reason. Over a filtered source the condition is simpler, and the module `Mathlib.CategoryTheory.Filtered.Final` states it.

**Theorem.** Let $C$ be filtered and $F : C \to D$ a functor. Then $F$ is final if and only if

1. each object $d$ has a morphism $d \to F(c)$ for some $c$, and
2. for any two morphisms $s, s' : d \to F(c)$ there is a morphism $t : c \to c'$ with $s \gg F(t) = s' \gg F(t)$.

This is `Functor.final_iff_of_isFiltered`. The proof sketch: the two conditions say that $d \downarrow F$ is nonempty and that any two of its objects with the same target have a common object under them. With the filteredness of $C$, they make $d \downarrow F$ filtered, so connected. The converse reads the conditions off from the connectedness of $d \downarrow F$ and a filtered argument along a zigzag. The theorem `Functor.final_iff_isFiltered_structuredArrow` gives a third form: for a filtered source, $F$ is final if and only if each $d \downarrow F$ is filtered. The dual statements for initial functors and cofiltered sources are `Functor.initial_iff_of_isCofiltered` and `Functor.initial_iff_isCofiltered_costructuredArrow`.

Some consequences:

- A monotone map $f$ of directed orders is final if and only if its image is cofinal, by `Monotone.final_functor_iff`.
- The diagonal functor $C \to C \times C$ of a filtered category is final, by `Functor.final_diag_of_isFiltered`.
- The forgetful functor `Under.forget c` is final, by `Under.final_forget`, so a colimit over a filtered category is a colimit over the objects under any one object.
- A fully faithful functor into a filtered category, whose image meets each object from below, is final, by `Functor.final_of_exists_of_isFiltered_of_fullyFaithful`.
- A category with a final functor from a filtered category, and with filtered comma categories, is filtered, by `isFiltered_of_isFiltered_costructuredArrow` in `Mathlib.CategoryTheory.Filtered.CostructuredArrow`.

The Grothendieck construction of a functor $F : C \to \mathbf{Cat}$ is filtered when $C$ and all the fibers $F(c)$ are filtered, by `instIsFilteredGrothendieckOfαCategoryObjCat` in `Mathlib.CategoryTheory.Filtered.Grothendieck`. A filtered category is sifted, by `IsFiltered.isSifted` in `Mathlib.CategoryTheory.Filtered.Flat`.

#### Small filtered categories

A filtered category can be large, while the colimit theorems of the library need a small index category. The module `Mathlib.CategoryTheory.Filtered.Small` gives a small replacement. For a function $f : \alpha \to C$ into a filtered category, the property `IsFiltered.filteredClosure f` is the smallest set of objects that contains the image of $f$ and is closed under the choice of a common object over two objects and of a coequalizing object for two morphisms. It is an inductive definition with the constructors `IsFiltered.filteredClosure.base`, `IsFiltered.filteredClosure.max` and `IsFiltered.filteredClosure.coeq`. Its full subcategory is filtered or empty, and it is small: `IsFiltered.small_fullSubcategory_filteredClosure` bounds its size by the sizes of $\alpha$ and of the morphisms of $C$.

The category `IsFiltered.SmallFilteredIntermediate F` uses this closure for a functor $F : D \to C$ from a small category. It is a small filtered category with a factorization of $F$ through a fully faithful functor, `IsFiltered.SmallFilteredIntermediate.factoring` followed by `IsFiltered.SmallFilteredIntermediate.inclusion`. So each small diagram in a filtered category lies in a small filtered full subcategory. The module `Mathlib.CategoryTheory.Filtered.FinallySmall` builds on it: a locally small filtered category that is finally small has a small filtered category with a final functor into it, by `FinallySmall.exists_of_isFiltered`, with the model `FinallySmall.FilteredFinalModel C` and the functor `FinallySmall.fromFilteredFinalModel C`. Then a functor that preserves the small filtered colimits preserves the colimits of shape $C$, by `FinallySmall.preservesColimitsOfShape_of_isFiltered`.

#### Filtered colimits commute with finite limits

Chapter 4 shows that in the category of types, filtered colimits commute with finite limits. The module `Mathlib.CategoryTheory.Filtered.OfColimitCommutesFiniteLimit` proves a converse. If for each finite category $J$ and each functor $F : J \to (K \to \mathbf{Type})$ there is a map from the limit of the colimits to the colimit of the limits, then $K$ is filtered. This is `isFiltered_of_nonempty_limit_colimit_to_colimit_limit`. The proof applies the hypothesis to the diagrams of representable functors indexed by the finite diagrams in $K$. An element of the colimit of their limit is a cocone over the finite diagram.

#### Flat functors

A functor $F : C \to D$ is *representably flat*, `RepresentablyFlat F`, when for each object $X$ of $D$ the category `StructuredArrow X F` of morphisms $X \to F(c)$ is cofiltered. The dual `RepresentablyCoflat F` asks that each `CostructuredArrow F X` be filtered. A right adjoint is flat, by `RepresentablyFlat.of_isRightAdjoint`, because each comma category has an initial object. The flat functors contain the identity and are closed under composition, by `RepresentablyFlat.id` and `RepresentablyFlat.comp`.

**Theorem.** Let $C$ have finite limits. A functor $F : C \to D$ is representably flat if and only if it preserves finite limits.

This is `preservesFiniteLimits_iff_flat`. The proof sketch for one direction, `preservesFiniteLimits_of_flat`: let $c$ be a limit cone over a finite diagram $K$ in $C$, and let $s$ be a cone over $F \circ K$ with vertex $X$. Its legs are objects of the cofiltered category $X \downarrow F$, together with morphisms between them. A cone over this finite diagram in $X \downarrow F$ gives a morphism $X \to F(c')$ and a cone over $K$ with vertex $c'$, which factors through the limit. This gives the lift `PreservesFiniteLimitsOfFlat.lift`, and cofilteredness again gives its uniqueness, `PreservesFiniteLimitsOfFlat.uniq`. For the other direction, `flat_of_preservesFiniteLimits`, a finite diagram in $X \downarrow F$ has a limit in $C$ that $F$ preserves, and this gives the cone.

A flat functor is final, by `final_of_representablyFlat`, and its left Kan extension along the Yoneda embedding preserves finite limits, by `lan_preservesFiniteLimits_of_flat`. Chapter 11 defines Kan extensions. The module `Mathlib.CategoryTheory.Functor.TypeValuedFlat` treats a functor $F : C \to \mathbf{Type}$ into types. When $C$ has finite limits and $F$ preserves them, the category of elements of $F$ is cofiltered, by `Functor.isCofiltered_elements`. For an element $x \in F(X)$, the functor `FunctorToTypes.fromOverFunctor F x` restricts $F$ to the objects over $X$, and `FunctorToTypes.fromOverFunctorElementsEquivalence` identifies its category of elements with a slice of the category of elements of $F$.

#### Common errors

1. `IsPreconnected J` allows the empty category, and `IsConnected J` does not. A theorem that needs an object, such as `constant_of_preserves_morphisms'`, needs the second class.
2. `RepresentablyFlat F` asks for cofiltered categories of structured arrows, and `RepresentablyCoflat F` for filtered categories of costructured arrows. The first one is about finite limits, the second one about finite colimits.
3. The criteria of `Functor.final_iff_of_isFiltered` need a filtered source. For a general source, a final functor is one whose comma categories are connected, which is weaker than filtered.

### Exercises

1. (A) Show that the category with two objects and two parallel morphisms between them is connected, and that the discrete category on two objects is not.
2. (A) Show that the inclusion of the even numbers into $\mathbb{N}$, as orders, is a final functor.
3. (B) Prove that a colimit of a constant functor over a connected category is the constant value.
4. (B) Show that a functor with a left adjoint is representably flat, by finding an initial object of each category $X \downarrow F$.
5. (B) Let $C$ be filtered. Show that `Under.forget c` is final for each object $c$, from `Functor.final_iff_of_isFiltered`.
6. (C) Prove that a functor $F : C \to \mathbf{Type}$ on a category with finite limits preserves finite limits if and only if its category of elements is cofiltered.

### Reference

<?reference?>
