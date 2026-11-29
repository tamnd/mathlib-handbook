---
title: Filtered colimits and the interchange of limits
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Filtered
  - Mathlib.CategoryTheory.Limits.Constructions.Filtered
  - Mathlib.CategoryTheory.Limits.ColimitLimit
  - Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
  - Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
  - Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
  - Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
  - Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
  - Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
  - Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
  - Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
explains:
  E2: [CategoryTheory.Limits.HasFilteredColimitsOfSize, CategoryTheory.Limits.has_colimits_of_finite_and_filtered, CategoryTheory.Limits.colimitLimitToLimitColimit, CategoryTheory.Limits.colimitLimitToLimitColimit_injective, CategoryTheory.Limits.colimitLimitToLimitColimit_surjective, CategoryTheory.Limits.filtered_colim_preservesFiniteLimits_of_types, CategoryTheory.Limits.IsIPC, CategoryTheory.Limits.Concrete.colimit_rep_eq_iff_exists, CategoryTheory.Limits.IsIPCOfShape, CategoryTheory.Limits.Concrete.colimit_rep_eq_zero, CategoryTheory.Limits.Concrete.colimit_no_zero_smul_divisor]
  E1: auto
lower:
  CategoryTheory.Limits.IsIPC: "the form of CategoryTheory.Limits.IsIPCOfShape for all small index types at once; the content is in the instance for types, CategoryTheory.Limits.Types.isIso_colimitPointwiseProductToProductColimit"
  CategoryTheory.Limits.IsIPCOfShape: "the property for one index type behind CategoryTheory.Limits.IsIPC; its content for types is CategoryTheory.Limits.Types.isIso_colimitPointwiseProductToProductColimit"
  CategoryTheory.Limits.Concrete.colimit_rep_eq_zero: "the case of the zero element of CategoryTheory.Limits.Concrete.colimit_rep_eq_iff_exists, for module categories"
  CategoryTheory.Limits.Concrete.colimit_no_zero_smul_divisor: "a consequence for torsion of CategoryTheory.Limits.Concrete.colimit_rep_eq_zero, used only for modules"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Filtered colimits and the interchange of limits

### Overview

A filtered colimit of sets has a simple description. Each element comes from one object of the diagram, and two elements are equal when they become equal at a later object. Section 3 gives this description in the category of types. This section uses it for three results. First, filtered colimits and finite colimits together give all colimits. Second, in the category of types, filtered colimits commute with finite limits. Third, filtered colimits of types also commute with products. The section also gives the classes of categories with filtered colimits, the comparison map between a colimit of limits and a limit of colimits, and the description of filtered colimits in a concrete category whose forgetful functor preserves them.

### The library around it

#### Categories with filtered colimits

The class `HasFilteredColimitsOfSize C` asks that $C$ has colimits of each filtered shape in given universes. The field `HasFilteredColimitsOfSize.HasColimitsOfShape` gives the colimits, and the instance `hasColimitsOfShape_of_has_filtered_colimits` makes them available to type class search. The abbreviation `HasFilteredColimits C` is the case of small shapes. The duals are `HasCofilteredLimitsOfSize` and `HasCofilteredLimits`. A cocomplete category has filtered colimits, by `hasFilteredColimitsOfSize_of_hasColimitsOfSize`, and `hasFilteredColimitsOfSize_shrink` moves the class to smaller universes. A functor category inherits the class, the instance `instHasFilteredColimitsOfSizeFunctor` in `Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered`, because colimits in a functor category are computed at each object.

The module `Mathlib.CategoryTheory.Limits.Filtered` also gives a test for being filtered. A category $C$ is filtered if and only if, for each finite diagram $F : J \to C$, there is an object $X$ such that the limit of the sets $\mathrm{Hom}(F(j), X)$ is nonempty, `IsFiltered.iff_nonempty_limit`. An element of this limit is a cocone over $F$ with point $X$, so the statement says that each finite diagram has a cocone.

#### Colimits from finite colimits and filtered colimits

**Theorem.** A category with finite colimits and filtered colimits of size $w$ has all colimits of size $w$.

*Proof sketch.* Colimits come from coproducts and coequalizers, so it is enough to build the coproduct of a family $(X_a)_{a \in \alpha}$. For each finite subset $S$ of $\alpha$, take the finite coproduct $\coprod_{a \in S} X_a$. An inclusion $S \subseteq T$ gives a map between these coproducts. The finite subsets of $\alpha$ are a directed set, so this is a filtered diagram. Its colimit has the universal property of the coproduct of the whole family. $\square$

The Lean statements are `hasCoproducts_of_finite_and_filtered` and `has_colimits_of_finite_and_filtered`. The diagram of finite subcoproducts is `CoproductsFromFiniteFiltered.liftToFinset`, a functor from families to diagrams indexed by `Finset (Discrete α)`. The cocone `CoproductsFromFiniteFiltered.finiteSubcoproductsCocone` has the coproduct as its point, and `CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone` proves that it is a colimit. The duals are `hasProducts_of_finite_and_cofiltered` and `has_limits_of_finite_and_cofiltered`, proved in the opposite category.

#### The comparison of a colimit of limits with a limit of colimits

Let $F : J \times K \to C$, and assume that $C$ has limits of shape $J$ and colimits of shape $K$. There is a canonical map
$$\mathrm{colim}_k \lim_j F(j, k) \to \lim_j \mathrm{colim}_k F(j, k).$$
It is `colimitLimitToLimitColimit F`. To define it, take for each $k$ the map from $\lim_j F(j, k)$ to $F(j, k)$, then the colimit leg to $\mathrm{colim}_k F(j, k)$. These maps form a cone over the diagram in $j$ and a cocone over the diagram in $k$. The lemma `ι_colimitLimitToLimitColimit_π` characterizes the map by its composites with the colimit legs and the limit projections. The form for a functor $F : J \to (K \to C)$ is `colimitLimToLimitColim F`, with `colimitLimToLimitColim_eq_limit_lift` and `colimitLimToLimitColim_eq_colimit_desc` as two descriptions.

The comparison map is an isomorphism exactly when `colim` preserves the limit, `isIso_colimitLimToLimitColim_iff_preservesLimit`, or when `lim` preserves the colimit, the companion statement `isIso_colimitLimToLimitColim_iff_preservesColimit`. So the two preservation conditions agree, `preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim`. The module also gives the cocone `colim.coconeFlip F` with the limit property `colim.isColimitCoconeFlip`, and the cone `lim.cone F` with `lim.isLimitCone`. They compute the colimit and the limit of a diagram of functors at each object.

#### Filtered colimits commute with finite limits

**Theorem.** Let $J$ be finite and let $K$ be small and filtered. For each $F : J \times K \to$ `Type`, the comparison map `colimitLimitToLimitColimit F` is a bijection.

*Proof sketch.* For injectivity, take two elements of $\mathrm{colim}_k \lim_j F(j, k)$ with the same image. Represent them at one object $k$ as families $(x_j)$ and $(y_j)$. For each $j$, the elements $x_j$ and $y_j$ become equal at some later object $k_j$. There are finitely many $j$, so one object $k'$ after all $k_j$ makes all of them equal, and the two families are equal at $k'$. For surjectivity, an element of the limit of the colimits is a family of elements $z_j$, each represented at some $k_j$, and compatible along the maps of $J$. Move all of them to one object $k'$. Each compatibility condition holds at some later object, and there are finitely many maps in $J$. So one object $k''$ makes all the conditions hold, and the family is an element of $\lim_j F(j, k'')$. $\square$

The Lean statements are `colimitLimitToLimitColimit_injective` and `colimitLimitToLimitColimit_surjective`. Injectivity uses only that $J$ has finitely many objects. The instances `colimitLimitToLimitColimit_isIso` and `colimitLimitToLimitColimitCone_iso` give the isomorphism, and `filtered_colim_preservesFiniteLimits_of_types` restates the result: for a filtered $K$, the functor `colim` on `K ⥤ Type` preserves finite limits. In the language of Section 13, the category of types has exact colimits of each filtered shape.

The result passes to a concrete category $C$ whose forgetful functor preserves the limits and the colimits and reflects the limits. The instance is `filtered_colim_preservesFiniteLimits`. For example, the forgetful functor of groups or of modules satisfies these conditions. The curried isomorphism `colimitLimitIso F : colimit (limit F) ≅ limit (colimit F.flip)` holds when `colim` preserves the limit, and `ι_colimitLimitIso_limit_π` computes it.

#### Filtered colimits commute with products

Filtered colimits do not commute with infinite limits in general. They do commute with products in the category of types, in this form. Let $(I_a)_{a \in \alpha}$ be filtered categories and $F_a : I_a \to C$. The diagram `pointwiseProduct F` on the product category $\prod_a I_a$ sends $(i_a)_a$ to $\prod_a F_a(i_a)$. The cocone `coconePointwiseProduct c` has the product of the colimits as its point, and the map `colimitPointwiseProductToProductColimit F` compares the two objects.

**Definition (IPC property).** Let $C$ have products indexed by $\alpha$. The category $C$ has the *IPC property for $\alpha$* if, for each family of small filtered categories $I_a$, each family $F_a : I_a \to C$ and each family of colimit cocones $c_a$ of $F_a$, the cocone `coconePointwiseProduct c` is a colimit cocone. The category $C$ has the *IPC property* if it has it for each small index type $\alpha$.

The name IPC stands for the interchange of filtered colimits with products. The property makes it possible to compute a product of filtered colimits as one filtered colimit. The class for one $\alpha$ is `IsIPCOfShape α C`, and the class for all small $\alpha$ is `IsIPC C`. The category of types has the property, the instance `instIsIPCType`, and the map is an isomorphism there, `Types.isIso_colimitPointwiseProductToProductColimit`. A functor category `D ⥤ C` has the property when $C$ has it, the instance `instIsIPCFunctor`. The criterion `IsIPCOfShape.of_isIso` reduces the class to the comparison map. The point is that the product category $\prod_a I_a$ is again filtered, so the left side is a filtered colimit.

#### Filtered colimits in concrete categories

Let $C$ be a concrete category and let $F : J \to C$ have a colimit that the forgetful functor preserves. The module `Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic` gives the facts that follow from the description in types:

| Lean name | Statement |
|---|---|
| `Concrete.colimit_exists_rep` | each element of the colimit is the image of an element of some $F(j)$ |
| `Concrete.from_union_surjective_of_isColimit` | the map from the disjoint union of the $F(j)$ to the colimit is surjective |
| `Concrete.colimit_rep_eq_iff_exists` | for filtered $J$, two images are equal if and only if the elements become equal at a later object |
| `Concrete.colimit_rep_eq_of_exists` | the direction from a later object to equality |
| `Concrete.limit_ext` | two elements of a limit that the forgetful functor preserves are equal if their projections are equal |
| `Concrete.to_product_injective_of_isLimit` | the map from a limit to the product of the $F(j)$ is injective |

The forms with `isColimit` and `isLimit` in the name take a cocone or a cone with a limit property instead of the chosen colimit or limit. The lemma `colimit_eq_iff` in `Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered` states the equality criterion with the weaker hypothesis `IsFilteredOrEmpty J`. For modules there are two more facts. In them, $R$ is a ring, $J$ is filtered and $F : J \to$ `ModuleCat R` has a colimit that the forgetful functor preserves.

**Proposition.** Let $x \in F(j)$ have image $0$ in $\mathrm{colim}\, F$. Then there is a map $i : j \to j'$ with $F(i)(x) = 0$.

*Proof.* The element $0 \in F(j)$ also has image $0$. By `Concrete.colimit_rep_eq_iff_exists`, there is a map $i : j \to j'$ with $F(i)(x) = F(i)(0)$. Since $F(i)$ is linear, $F(i)(0) = 0$. $\square$

**Proposition.** Let $r \in R$, and let $j_0 \in J$ be such that for each map $j_0 \to j$ and each $c \in F(j)$, $r \cdot c = 0$ implies $c = 0$. Then for each $x \in \mathrm{colim}\, F$, $r \cdot x = 0$ implies $x = 0$.

*Proof.* By `Concrete.colimit_exists_rep`, $x$ is the image of some $y \in F(j)$. The image of $r \cdot y$ is $r \cdot x = 0$, so by the proposition above there is $i : j \to j'$ with $r \cdot F(i)(y) = 0$. Since $J$ is filtered, there is an object $k$ with maps $g : j' \to k$ and $h : j_0 \to k$. Then $r \cdot F(g i)(y) = 0$, and the hypothesis at $h$ gives $F(g i)(y) = 0$. So $x$, the image of $F(g i)(y)$, is $0$. $\square$

The Lean statements are `Concrete.colimit_rep_eq_zero` and `Concrete.colimit_no_zero_smul_divisor`, in the module `Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures`.

Two more facts in `Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic` are about limits. A sequential limit indexed by $\mathbb{N}^{\mathrm{op}}$ with surjective transition maps has a surjective projection to the first object, `Concrete.surjective_π_app_zero_of_surjective_map`. If the forgetful functor is corepresentable, the sections of a diagram with a limit form a small type, `Concrete.small_sections_of_hasLimit`. The forgetful functor of the category of types is an equivalence, the instance `Types.instIsEquivalenceForgetTypeFun`, so all these statements apply to types.

#### Filtered colimits as explicit types

The module `Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered` states the description for the explicit colimit type `F.ColimitType` of a functor to types. For filtered $J$, two classes `F.ιColimitType j x` and `F.ιColimitType j' y` are equal if and only if $x$ and $y$ have equal images at some later object, `Functor.ιColimitType_eq_iff_of_isFiltered`. The lemma `Functor.CoconeTypes.descColimitType_injective_iff_of_isFiltered` gives a test for a cocone of types to be injective on the colimit.

The module `Mathlib.CategoryTheory.Limits.Types.CardinalFiltered` strengthens the description for a $\kappa$-filtered category with a regular cardinal $\kappa$, the class `IsCardinalFiltered J κ`. A family of fewer than $\kappa$ elements of a colimit comes from one object, `Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT`. Families of fewer than $\kappa$ equalities hold at one later object, `Types.FilteredColimit.isColimit_eq_iff'_of_hasCardinalLT`.

#### Common errors

1. `colimitLimitToLimitColimit F` takes $F : J \times K \to C$ with $J$ the limit index and $K$ the colimit index. The order of the factors in the product is fixed. For a curried diagram use `colimitLimToLimitColim`.
2. `Concrete.colimit_rep_eq_iff_exists` needs `IsFiltered J` and a forgetful functor that preserves the colimit. Without filtered $J$ only `Concrete.colimit_exists_rep` holds.
3. `filtered_colim_preservesFiniteLimits` needs the forgetful functor to reflect the limits, and not only to preserve them. A forgetful functor that reflects isomorphisms gives this with finite limits in $C$.

### Exercises

1. (A) Prove that the category of types has filtered colimits, from the instance for cocomplete categories.
2. (A) Show that each map $X_n \to \mathrm{colim}\, X$ is injective for a sequence $X_0 \to X_1 \to \cdots$ of injective maps of sets, with `Concrete.colimit_rep_eq_iff_exists`.
3. (B) Prove the dual theorem: a category with finite limits and cofiltered limits of size $w$ has all limits of size $w$.
4. (B) Prove directly that filtered colimits of sets commute with binary products, the case of `colimitLimitToLimitColimit_injective` and `colimitLimitToLimitColimit_surjective` for a discrete $J$ with two objects.
5. (B) For $a, n \in \mathbb{N}$, let $F(a, n)$ be empty for $n < a$ and a point for $n \ge a$. Show that $\mathrm{colim}_n \prod_a F(a, n)$ is empty and $\prod_a \mathrm{colim}_n F(a, n)$ is a point, and explain why this does not contradict `IsIPC`.
6. (C) Prove that a directed union of subgroups of a group is a subgroup, with `Concrete.colimit_rep_eq_iff_exists` for groups.

### Reference

<?reference?>
