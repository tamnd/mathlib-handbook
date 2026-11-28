---
title: Biproducts of families, and functors that preserve zero, kernels and biproducts
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.Biproducts
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
  - Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
  - Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
  - Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Images
explains:
  E2: [CategoryTheory.Limits.Bicone, CategoryTheory.Limits.biproduct, CategoryTheory.Limits.biproduct.isoProduct, CategoryTheory.Limits.biproduct.matrix, CategoryTheory.Limits.HasFiniteBiproducts, CategoryTheory.Functor.biproductComparison, CategoryTheory.Functor.mapBiproduct, CategoryTheory.Functor.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesKernel.iso, CategoryTheory.Limits.prodZeroIso]
  E1: auto
families: []
requires: [V24.C01, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Biproducts of families, and functors that preserve zero, kernels and biproducts

### Overview

Section 1 defines binary biproducts $X \oplus Y$: an object that is both a product and a coproduct, with compatible maps. This section gives the same notion for a family $(f_j)_{j \in J}$ of objects. A *bicone* over $f$ has a point $P$, maps $\pi_j : P \to f_j$ and $\iota_j : f_j \to P$, and the relation $\iota_j \pi_{j'} = \delta_{j j'}$: the identity when $j = j'$ and zero otherwise. A *biproduct* is a bicone that is both a limit cone and a colimit cocone. Over a finite index type, a biproduct turns a family of maps into a matrix.

The section then treats functors between categories with zero morphisms. It explains the class `Functor.PreservesZeroMorphisms`, the API for kernels and cokernels that a functor preserves, the comparison map `Functor.biproductComparison` and the preservation of biproducts. It ends with small modules: products with a zero object, preservation of images, and kernels and images in functor categories.

### The library around it

#### Bicones and biproducts

Let $C$ have zero morphisms and let `f : J → C`. A structure `Bicone f` has the point `Bicone.pt`, the maps `Bicone.π` and `Bicone.ι`, and the field `Bicone.ι_π`, which says that `ι j ≫ π j'` is `eqToHom` when $j = j'$ and $0$ otherwise. The cone and cocone of a bicone are `Bicone.toCone` and `Bicone.toCocone`. The structure `Bicone.IsBilimit` holds the two limit properties, `Bicone.IsBilimit.isLimit` and `Bicone.IsBilimit.isColimit`. A `LimitBicone f` is a bicone with this structure, and the class `HasBiproduct f` says that one exists.

The chosen biproduct is `biproduct f`, with the notation `⨁ f`. Its maps are `biproduct.π f j` and `biproduct.ι f j`, and the relation is `biproduct.ι_π`. A map into the biproduct is `biproduct.lift`, a map out of it is `biproduct.desc`, and a family of maps $f_j \to g_j$ gives `biproduct.map`. Two maps into the biproduct are equal when their components are equal, `biproduct.hom_ext`, and the dual is `biproduct.hom_ext'`. The isomorphisms `biproduct.isoProduct f` and `biproduct.isoCoproduct f` identify `⨁ f` with the product `∏ᶜ f` and the coproduct `∐ f`.

The classes `HasBiproductsOfShape J C` and `HasFiniteBiproducts C` ask for biproducts of each family over $J$, and over each finite type. A category with finite biproducts has finite products and finite coproducts, `hasFiniteProducts_of_hasFiniteBiproducts` and `hasFiniteCoproducts_of_hasFiniteBiproducts`, and a zero object, `hasZeroObject_of_hasFiniteBiproducts`, since the empty biproduct is both terminal and initial. Over a type with one element, `limitBiconeOfUnique` makes $f_j$ itself the biproduct, and `biproductUniqueIso` is the isomorphism.

In a preadditive category there is a simpler test. A bicone over a finite family with $\sum_j \pi_j \iota_j = 1_P$ is a bilimit, by `isBilimitOfTotal` in `Mathlib.CategoryTheory.Preadditive.Biproducts`. In a category with only zero morphisms, a bicone that is a limit need not be a colimit, and both properties must be checked.

#### Matrices, subfamilies and kernels

Let $J$ and $K$ be finite and let $C$ have finite biproducts. A family of maps $m_{jk} : f_j \to g_k$ gives a map `biproduct.matrix m` from `⨁ f` to `⨁ g`, and `biproduct.components` recovers the family from a map. The equivalence `biproduct.matrixEquiv` says that maps between finite biproducts are the same as matrices of maps. Composition of such maps is multiplication of matrices only in a preadditive category, where sums are defined.

For a predicate $p$ on $J$, the subfamily on the terms that satisfy $p$ has the maps `biproduct.toSubtype` and `biproduct.fromSubtype` to and from the biproduct of all of $f$. The composite `biproduct.fromSubtype_toSubtype` is the identity of the subfamily. The biproduct of the other terms is the kernel of `biproduct.toSubtype`, `kernelForkBiproductToSubtype`, and the dual statement is `cokernelCoforkBiproductFromSubtype`. In the case of one index $i$, the kernel of `biproduct.π f i` is the biproduct of the $f_j$ with $j \ne i$, `kernelBiproductπIso`. A biproduct of biproducts is a biproduct over the sigma type, `biproductBiproductIso`.

#### Functors that preserve zero morphisms

A functor $F$ between categories with zero morphisms has the class `Functor.PreservesZeroMorphisms F` when $F(0) = 0$, the lemma `Functor.map_zero`. The main instances are:

| Lean name | Statement |
|---|---|
| `Functor.preservesZeroMorphisms_of_isLeftAdjoint` | a left adjoint preserves zero morphisms |
| `Functor.preservesZeroMorphisms_of_isRightAdjoint` | a right adjoint preserves zero morphisms |
| `Functor.preservesZeroMorphisms_of_preserves_terminal_object` | so does a functor that preserves the terminal object |
| `Functor.preservesZeroMorphisms_of_full` | a full functor preserves zero morphisms |
| `Functor.preservesZeroMorphisms_comp` | the class is closed under composition |

With zero objects, a functor that preserves zero morphisms sends a zero object to a zero object, `Functor.map_isZero`, and `Functor.mapZeroObject` is the isomorphism $F(0) \cong 0$. Conversely, `Functor.preservesZeroMorphisms_of_map_zero_object` gives the class from this isomorphism. A functor out of a zero category preserves all limits, `Functor.preservesLimitsOfSize_of_isZero`.

#### Preserved kernels and cokernels

Let $G$ preserve zero morphisms. A kernel fork $c$ of $f$ gives the kernel fork `KernelFork.map c` of $G f$, and `KernelFork.isLimitMapConeEquiv` compares its limit property with the limit property of the image cone. `KernelFork.mapIsLimit` gives the limit when $G$ preserves the kernel. With chosen kernels, `PreservesKernel.iso G f` identifies $G(\ker f)$ with $\ker(G f)$, `PreservesKernel.iso_inv_ι` computes it, and `PreservesKernel.of_iso_comparison` gives preservation from the comparison map. The duals are `CokernelCofork.map`, `PreservesCokernel.iso` and `PreservesCokernel.of_iso_comparison`. Each functor preserves the kernel of a zero map, `preservesKernel_zero'`.

The module `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images` gives `PreservesImage.iso`, the isomorphism $\mathrm{im}(G f) \cong G(\mathrm{im} f)$ for a functor that preserves the image factorization. In the abelian setting, the module `Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages` does the same for the image as a kernel of a cokernel, `Abelian.PreservesImage.iso`, the coimage, `Abelian.PreservesCoimage.iso`, and the comparison map between them, `Abelian.PreservesCoimageImageComparison.iso`. A functor that preserves kernels and cokernels preserves all three.

#### Preserved biproducts

Let $F$ preserve zero morphisms. A bicone $b$ over $f$ gives the bicone `Functor.mapBicone F b` over $F \circ f$. The class `PreservesBiproduct f F` says that $F$ sends bilimit bicones over $f$ to bilimit bicones, and `PreservesBiproductsOfShape J F`, `PreservesFiniteBiproducts F` and `PreservesBiproducts F` quantify over the families. The binary forms are `PreservesBinaryBiproduct X Y F` and `PreservesBinaryBiproducts F`.

The comparison map `Functor.biproductComparison F f` goes from $F(\bigoplus f)$ to $\bigoplus (F \circ f)$, with components $F(\pi_j)$. The map `Functor.biproductComparison'` goes the other way, with components $F(\iota_j)$. The lemma `Functor.biproductComparison'_comp_biproductComparison` says that the composite in one order is the identity. So the first map is a split epimorphism and the second a split monomorphism, the instances `Functor.instIsSplitEpiBiproductComparison` and `Functor.instIsSplitMonoBiproductComparison'`. When $F$ preserves the biproduct, `Functor.mapBiproduct F f` is the isomorphism $F(\bigoplus f) \cong \bigoplus (F \circ f)$, and `Functor.mapBiprod F X Y` is the binary form. A functor that preserves all biproducts preserves the finite ones, `preservesFiniteBiproductsOfPreservesBiproducts`, and the binary ones, `preservesBinaryBiproducts_of_preservesBiproducts`.

#### Small constructions

In a category with a zero object, the product with a zero object is the other factor. The module `Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects` gives `prodZeroIso X : X ⨯ 0 ≅ X`, `zeroProdIso`, `coprodZeroIso` and `zeroCoprodIso`, with the limit fans `binaryFanZeroLeft` and `binaryFanZeroRight`. The pullback of two zero maps to $0$ is the product, `pullbackZeroZeroIso X Y : pullback 0 0 ≅ X ⨯ Y`, and the dual is `pushoutZeroZeroIso`.

In a functor category `D ⥤ C`, binary biproducts are computed objectwise. The bicone `pointwiseBinaryBicone F G` has the point $d \mapsto F(d) \oplus G(d)$, `pointwiseBinaryBicone.isBilimit` proves that it is a bilimit, and the instance `functorCategoryHasBinaryBiproducts` follows. The module `Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels` proves that a natural transformation has a kernel when each component has one, `hasKernel_of_hasKernel_app`, and that evaluation preserves it, `evaluation_preservesLimit_of_hasKernel_app`. The functor `ker C` on the arrow category has its inclusion as a kernel, `kerIsKernel`. Finally, `Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Images` builds the image of a natural transformation of functors to types objectwise, `FunctorToTypes.monoFactorisation`, and gives the instance `FunctorToTypes.instHasImagesFunctorType`.

#### Common errors

1. `HasBiproduct f` needs `HasZeroMorphisms C`, because the relation `Bicone.ι_π` uses the zero map. A category with products and coproducts but no zero morphisms has no biproducts in this sense.
2. `biproduct.matrix` needs finite index types and finite biproducts. For an infinite family, `biproduct.lift` and `biproduct.desc` still exist, but a map is not determined by a matrix of components in both directions.
3. `PreservesBiproduct f F` needs the instance `F.PreservesZeroMorphisms` before it typechecks, because a bicone has zero maps. Add this instance first when a statement does not elaborate.

### Exercises

1. (A) Show that in a category with zero morphisms, the biproduct over the empty type is a zero object.
2. (A) Prove that a functor that preserves the terminal object of a category with a zero object preserves zero morphisms.
3. (B) Show that `Functor.biproductComparison'` followed by `Functor.biproductComparison` is the identity, from the relation `Bicone.ι_π`.
4. (B) Prove `prodZeroIso` from the universal property of the binary product.
5. (B) Show that a natural transformation of functors to an abelian group category has a kernel computed objectwise.
6. (C) Prove that an additive functor between preadditive categories with finite biproducts preserves finite biproducts.

### Reference

<?reference?>
