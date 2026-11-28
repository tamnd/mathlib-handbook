---
title: Binary, finite and countable products
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
  - Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
  - Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
  - Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
  - Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
  - Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
  - Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
  - Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
  - Mathlib.CategoryTheory.Limits.Shapes.PiProd
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
  - Mathlib.CategoryTheory.Limits.Shapes.Countable
  - Mathlib.CategoryTheory.Limits.Shapes.SequentialProduct
explains:
  E2: [CategoryTheory.Limits.BinaryFan.IsLimit.mk, CategoryTheory.Limits.BinaryFan.isLimit_iff_isIso_fst, CategoryTheory.Limits.prodComparison, CategoryTheory.Limits.preservesBinaryProducts_of_isIso_prodComparison, CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal, hasBinaryProducts_of_hasTerminal_and_pullbacks, CategoryTheory.Limits.HasCountableProducts]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Binary, finite and countable products

### Overview

Section 2 defines the product of a family and the binary product `prod X Y`. This section collects the rest of the library about products. It explains the index type `WalkingPair` and the diagram `pair X Y`, the cones `BinaryFan X Y` with their tools, and the comparison map $F(X \times Y) \to F(X) \times F(Y)$ of a functor. It then gives the constructions of products from other limits: binary products from a terminal object and pullbacks, and finite products from binary products and a terminal object. It ends with the preservation of products and terminal objects, the classes of finite and countable products, and the description of a product indexed by $\mathbb{N}$ as a sequential limit.

The module `Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts` has no declarations of its own. It imports the modules of this section and the module of Section 2, so that one import gives the whole API of binary products.

### The library around it

#### The walking pair

The type `WalkingPair` has two terms `WalkingPair.left` and `WalkingPair.right`. As a discrete category, `Discrete WalkingPair` indexes binary products. The equivalence `WalkingPair.equivBool` identifies it with `Bool`, and `WalkingPair.swap` exchanges the two terms. The diagram `pair X Y` sends `left` to $X$ and `right` to $Y$, with the simp lemmas `pair_obj_left` and `pair_obj_right`. The functor `mapPair` builds a natural transformation between two such diagrams from its two components, and `diagramIsoPair` identifies each functor from `Discrete WalkingPair` with the pair of its values.

#### Binary fans

A cone over `pair X Y` is a `BinaryFan X Y`. The constructor is `BinaryFan.mk fst snd`, the legs are `BinaryFan.fst` and `BinaryFan.snd`, and the lemmas `BinaryFan.mk_fst` and `BinaryFan.mk_snd` compute them. The tools to prove and use the limit property have the same shape as for pullback cones.

| Lean name | Statement |
|---|---|
| `BinaryFan.IsLimit.mk` | a limit from a lift of each pair of maps, its two equations, and uniqueness |
| `BinaryFan.isLimitMk` | the same, with the lift given for each cone |
| `BinaryFan.IsLimit.lift` | the map $\langle f, g \rangle : W \to P$ |
| `BinaryFan.IsLimit.hom_ext` | two maps into $P$ agree when they agree after the two projections |
| `BinaryFan.isLimitFlip` | the swapped fan is a limit fan of `pair Y X` |
| `BinaryFan.swap` | the fan with the two legs exchanged |
| `BinaryFan.braiding` | two limit fans of $X, Y$ and $Y, X$ have isomorphic points |
| `BinaryFan.assoc` | a fan over $X$ and $Y \times Z$ from a fan over $X \times Y$ and $Z$ |
| `BinaryFan.leftUnitor` | $T \times X \cong X$ for a terminal object $T$ |

The braiding, the associator and the unitors are the data of the cartesian monoidal structure of Chapter 7. The dual cones are `BinaryCofan X Y` with `BinaryCofan.inl`, `BinaryCofan.inr` and `BinaryCofan.IsColimit.desc`.

**Proposition.** Let $Y$ be a terminal object and let $c$ be a binary fan over $X$ and $Y$. Then $c$ is a limit fan if and only if its first leg $c.\mathrm{fst} : P \to X$ is an isomorphism.

*Proof.* The fan $(X, 1_X, !)$ is a limit fan: a pair $(f, g)$ with $g : W \to Y$ is determined by $f$, since there is only one map to $Y$. A fan is a limit if and only if its comparison map to a given limit fan is an isomorphism. The comparison map from $c$ to $(X, 1_X, !)$ is $c.\mathrm{fst}$. $\square$

The Lean statement is `BinaryFan.isLimit_iff_isIso_fst`, and `BinaryFan.isLimit_iff_isIso_snd` is the form with a terminal object on the left. The dual for cofans is `BinaryCofan.isColimit_iff_isIso_inl`.

#### The comparison map of a functor

Let $F : C \to D$ and let $X \times Y$ and $F(X) \times F(Y)$ exist. The map `prodComparison F X Y : F.obj (X ⨯ Y) ⟶ F.obj X ⨯ F.obj Y` is $\langle F(p_1), F(p_2) \rangle$. Its components are `prodComparison_fst` and `prodComparison_snd`. It is natural in both variables, `prodComparison_natural`, and compatible with composition of functors, `prodComparison_comp`. When it is an isomorphism for each $Y$, the isomorphism `prodComparisonNatIso` identifies the functor $F(A \times -)$ with $F(A) \times F(-)$. The dual is `coprodComparison`.

A functor preserves binary products if and only if each comparison map is an isomorphism. The module `Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts` proves both directions: the instance `instIsIsoProdComparison` gives the isomorphism from `PreservesLimit (pair X Y) G`, and `preservesBinaryProducts_of_isIso_prodComparison` gives preservation from the isomorphisms. The isomorphism itself is `PreservesLimitPair.iso`. The equivalence `isLimitMapConeBinaryFanEquiv` translates a limit of the image cone into a limit of the fan `BinaryFan.mk (G.map f) (G.map g)`. The modules `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products` and `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal` give the same API for products of a family, with `PreservesProduct.iso` and `PreservesProduct.of_iso_comparison`, and for terminal objects, with `PreservesTerminal.iso` and `IsTerminal.isTerminalObj`. Initial objects and coproducts have the dual names.

#### Products from other limits

A terminal object $T$ and pullbacks give binary products: the product of $X$ and $Y$ is the pullback of $X \to T \leftarrow Y$, because every pair of maps $W \to X$ and $W \to Y$ agrees after the map to $T$. The module `Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts` proves this with `isBinaryProductOfIsTerminalIsPullback`, and the class statement is `hasBinaryProducts_of_hasTerminal_and_pullbacks`. The isomorphism `prodIsoPullback` identifies the chosen product with the chosen pullback, and `preservesBinaryProducts_of_preservesTerminal_and_pullbacks` gives the preservation statement.

Binary products and a terminal object give all finite products. The proof is an induction on the size of the index type. A product over `Fin (n + 1)` is the binary product of the first factor with the product over `Fin n`, and the empty product is the terminal object. The fan `extendFan` adds one factor to a fan, and `extendFanIsLimit` proves that it stays a limit. The results are `hasFiniteProducts_of_has_binary_and_terminal` and `PreservesFiniteProducts.of_preserves_binary_and_terminal`. The class `HasFiniteProducts C` asks for products of each family indexed by a finite type, and it follows from finite limits by the instance `hasFiniteProducts_of_hasFiniteLimits`.

Two small modules handle products of a split index set. If $\iota = \iota_1 \sqcup \iota_2$, a product over $\iota$ is the binary product of the products over $\iota_1$ and $\iota_2$: `Fan.combPairIsLimit` in `Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts`. For a predicate $P$ on the index type, `Pi.binaryFanOfProp` splits a product into the factors where $P$ holds and the factors where it fails, and `Pi.binaryFanOfPropIsLimit` proves the limit property.

#### Countable limits and sequential products

The classes `HasCountableProducts`, `HasCountableLimits`, `HasCountableCoproducts` and `HasCountableColimits` ask for limits of shapes with countably many objects and morphisms. They lie between the finite classes and the classes for all small shapes, and the module gives the instances in both directions, such as `hasFiniteLimits_of_hasCountableLimits`. A countable directed set has a cofinal sequence, so a filtered colimit over a countable preorder is a sequential colimit. The functor `IsFiltered.sequentialFunctor` picks the sequence, and the instance `IsFiltered.sequentialFunctor_final` says that it is final in the sense of the section on final functors. The dual for cofiltered limits uses `IsCofiltered.sequentialFunctor`.

The module `Mathlib.CategoryTheory.Limits.Shapes.SequentialProduct` writes a product $\prod_n M_n$ as a limit of a tower. Given maps $f_n : M_n \to N_n$, the stage $m$ of the tower is $\prod_{n < m} M_n \times \prod_{n \ge m} N_n$, and the map from stage $m + 1$ to stage $m$ applies $f_m$ in the factor $m$. The cone is `SequentialProduct.cone f` and its limit property is `SequentialProduct.isLimit`. When each $f_n$ is an epimorphism and $C$ has finite biproducts, the transition maps are epimorphisms, `SequentialProduct.functorMap_epi`. This is the input of a Mittag-Leffler argument for products.

#### Common errors

1. `prod X Y` is the chosen product, and `BinaryFan X Y` is any cone. A lemma about `prod.lift` does not apply to the lift of a general limit fan. Use `BinaryFan.IsLimit.lift` there.
2. `prodComparison F X Y` needs both products as instances, `HasBinaryProduct X Y` and `HasBinaryProduct (F.obj X) (F.obj Y)`. A statement with only one of them does not elaborate.
3. `HasFiniteProducts C` is stated with `Fin n` in its field `HasFiniteProducts.out`. A product over another finite type comes from it by an instance, but an explicit equivalence with `Fin n` may be needed in a proof by hand.

### Exercises

1. (A) Prove with `BinaryFan.IsLimit.mk` that the cartesian product of two sets is a product in the category of types.
2. (A) Use `BinaryFan.isLimit_iff_isIso_fst` to show that $X \times T \cong X$ for a terminal object $T$.
3. (B) Prove that the forgetful functor from groups to sets preserves binary products, by computing `prodComparison`.
4. (B) Prove that a category with a terminal object and pullbacks has binary products.
5. (B) Prove by induction that binary products and a terminal object give products indexed by `Fin n` for each $n$.
6. (C) Show that a category with countable products and binary products has all finite products, and give an example of a category with finite products but not countable products.

### Reference

<?reference?>
