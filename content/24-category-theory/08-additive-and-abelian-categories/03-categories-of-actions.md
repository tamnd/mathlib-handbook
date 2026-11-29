---
title: Categories of actions
kind: api
modules:
  - Mathlib.CategoryTheory.Action
  - Mathlib.CategoryTheory.Action.Basic
  - Mathlib.CategoryTheory.Action.Concrete
  - Mathlib.CategoryTheory.Action.Limits
  - Mathlib.CategoryTheory.Action.Monoidal
  - Mathlib.CategoryTheory.Action.Continuous
explains:
  E2: [Action, Action.functorCategoryEquivalence, Action.res, CategoryTheory.Functor.mapAction, Action.ofMulAction, Action.instAbelian, Action.instMonoidalCategory, Action.diagonalSuccIsoTensorTrivial, ContAction, CategoryTheory.ActionCategory]
  E1: auto
lower:
  Action: "a structure of an object of V with a monoid map to its endomorphisms, which reduces to SingleObj G functors into V by Action.functorCategoryEquivalence"
families: []
requires: [V05, V24.C01, V24.C02, V24.C04, V24.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Categories of actions

### Overview

Let $G$ be a monoid and $V$ a category. An *action* of $G$ on an object $X$ of $V$ is a monoid homomorphism $\rho : G \to \operatorname{End}(X)$. For $V$ the category of sets this is a $G$-set, for $V$ the category of $k$-modules it is a representation of $G$, and for $V$ the category of abelian groups it is a $G$-module in the sense of group cohomology. The structure `Action V G` of Mathlib is the category of these objects, with the maps that commute with the actions.

This section is the API of `Action V G`. The main fact is that `Action V G` is equivalent to the category of functors from the one-object category of $G$ to $V$. Through this equivalence, limits, colimits, the additive structure and the monoidal structure of $V$ pass to `Action V G`. The section also covers the action groupoid of a $G$-set, the change of the monoid, the $G$-sets of Mathlib's group cohomology, and actions of topological monoids.

The section is in this chapter because the abelian structure of `Action V G` needs abelian categories. It uses the monoidal categories of Chapter 7 and the one-object category `SingleObj G` of Chapter 1.

### The library around it

#### Objects and maps

**Definition (Category of actions).** Let $G$ be a monoid and $V$ a category. The category $\mathrm{Action}(V, G)$ has as objects the pairs $(X, \rho)$ of an object $X$ of $V$ and a monoid homomorphism $\rho : G \to \operatorname{End}(X)$, and as maps $(X, \rho) \to (Y, \sigma)$ the maps $f : X \to Y$ with $f \circ \rho(g) = \sigma(g) \circ f$ for each $g$. This one definition contains $G$-sets, representations and $G$-modules as special cases.

In Lean, an object `M : Action V G` has an underlying object `M.V` of $V$ and an action `M.ρ : G →* End M.V`. A map `f : M ⟶ N` is a structure `Action.Hom` with a map `f.hom : M.V ⟶ N.V` and the condition `Action.Hom.comm`: for each $g$, the action of $g$ on $M$ followed by `f.hom` is `f.hom` followed by the action of $g$ on $N$. The lemma `Action.hom_ext` says that two maps are equal when their underlying maps are equal, and the functor `Action.forget V G` to $V$ is faithful, `Action.instFaithfulForget`.

A map of actions is an isomorphism when its underlying map is an isomorphism: the inverse automatically commutes with the actions. The instance `Action.isIso_of_hom_isIso` records this, and `Action.mkIso` builds an isomorphism from an isomorphism in $V$ and the condition. The *trivial* action `Action.trivial G X` has $\rho(g) = 1$ for each $g$, and `Action.ρAut` sends $g$ to an automorphism when $G$ is a group.

**Proposition.** The category `Action V G` is equivalent to the functor category `SingleObj G ⥤ V`.

*Proof.* A functor $F$ from `SingleObj G` to $V$ is an object $X = F(\ast)$ and a map $F(g) : X \to X$ for each element $g$, with $F(1) = \mathrm{id}$ and $F(gh) = F(g) \circ F(h)$ up to the order convention. This is an action of $G$ on $X$. A natural transformation $F \Rightarrow F'$ is one map $X \to X'$ with a naturality square for each $g$, and this is the condition `Action.Hom.comm`. These identifications are inverse to each other and compatible with composition. $\square$

The equivalence is `Action.functorCategoryEquivalence V G`, with the functors `Action.FunctorCategoryEquivalence.functor` and `Action.FunctorCategoryEquivalence.inverse`. A homomorphism $f : G \to H$ gives the restriction functor `Action.res V f : Action V H ⥤ Action V G`, with `Action.resId`, `Action.resComp` and `Action.resEquiv` for identities, composites and isomorphisms. A functor $F : V \to W$ acts on each object and gives `Functor.mapAction F G : Action V G ⥤ Action W G`, and an equivalence gives `Equivalence.mapAction`. For $G$ trivial, `Action.actionPUnitEquivalence` identifies `Action V PUnit` with $V$.

#### Limits, colimits and the abelian structure

Limits and colimits in a functor category are computed objectwise (Chapter 4), and `Action V G` is equivalent to a functor category. So `Action V G` has the limits and colimits of each shape that $V$ has: `Action.hasLimitsOfShape`, `Action.hasColimitsOfShape`, `Action.instHasLimits` and `Action.instHasColimits`. The forgetful functor preserves and reflects them, `Action.preservesLimits_forget` and `Action.instReflectsLimitsForget`, so a limit of actions has as underlying object the limit of the underlying objects. The functor `Functor.mapAction F G` preserves the limits and colimits that $F$ preserves.

When $V$ is preadditive, the sum of two maps of actions is a map of actions: `Action.instPreadditive`, with `Action.add_hom` and `Action.zero_hom`. When $V$ is $R$-linear, so is `Action V G`, `Action.instLinear`. When $V$ is abelian, `Action V G` is abelian, `Action.instAbelian`, because the functor category `SingleObj G ⥤ V` is abelian. The forgetful functor and the restriction functors are additive and linear, `Action.forget_additive` and `Action.res_additive`. This is the setting of group cohomology in Mathlib: for a ring $k$, the representations of $G$ over $k$ are the objects of `Action (ModuleCat k) G`.

#### Monoidal structure

If $V$ is monoidal, then `Action V G` is monoidal, `Action.instMonoidalCategory`. The tensor product of $M$ and $N$ has underlying object $M.V \otimes N.V$, and $g$ acts by $\rho_M(g) \otimes \rho_N(g)$, `Action.tensor_ρ`. The unit has the trivial action, `Action.tensorUnit_ρ`. The forgetful functor is monoidal, `Action.instMonoidalForget`. A braiding or a symmetry of $V$ gives one of `Action V G`, `Action.instBraidedCategory` and `Action.instSymmetricCategory`. When $G$ is a group and $V$ is rigid, `Action V G` is rigid, `Action.instRigidCategory`: the dual of $M$ has the action $g \mapsto \rho(g^{-1})^\vee$. A monoidal functor $F$ gives a monoidal functor `Functor.mapAction F G`.

#### Sets with an action

For a type $X$ with `MulAction G X`, `Action.ofMulAction G X` is the object of `Action (Type u) G`, and `Action.ρ_apply_eq_smul` connects its action to the scalar action. Conversely each object $X$ of `Action V G` over a concrete category $V$ gives a `MulAction` on its elements, `Action.instMulAction`. The two basic $G$-sets are `Action.leftRegular G`, the action of $G$ on itself by left multiplication, and `Action.diagonal G n`, the action of $G$ on $G^n$ by left multiplication in each coordinate.

**Proposition.** For a group $G$, there is an isomorphism of $G$-sets $G^{n+1} \cong G \times G^n_{\mathrm{triv}}$, where $G$ acts on the left factor by left multiplication and trivially on $G^n$.

*Proof.* Send $(g_0, g_1, \ldots, g_n)$ to $(g_0, (g_0^{-1} g_1, \ldots, g_0^{-1} g_n))$. For $h \in G$, the image of $(h g_0, \ldots, h g_n)$ is $(h g_0, (g_0^{-1} g_1, \ldots, g_0^{-1} g_n))$, so the map commutes with the actions. The inverse sends $(g, (x_1, \ldots, x_n))$ to $(g, g x_1, \ldots, g x_n)$. $\square$

This is `Action.diagonalSuccIsoTensorTrivial G n`. It is the step that shows that the standard resolution of group cohomology is made of free modules. The variant `Action.diagonalSuccIsoTensorDiagonal` keeps the diagonal action on the second factor, and `Action.leftRegularTensorIso` gives the general case $G \otimes X \cong G \otimes X_{\mathrm{triv}}$. Finite $G$-sets are objects of `Action FintypeCat G`, built by `Action.FintypeCat.ofMulAction`, and `Action.FintypeCat.toEndHom` sends $G$ to the endomorphisms of $G/N$ for a normal subgroup $N$ of finite index.

#### The action groupoid

A $G$-set $X$ also gives a category with objects the elements of $X$: a map $x \to y$ is an element $m$ with $m \cdot x = y$. This is `ActionCategory G X`, built as the category of elements of the functor `actionAsFunctor G X : SingleObj G ⥤ Type u`. For a group $G$ it is a groupoid, `ActionCategory.instGroupoid`, and it is connected when the action is transitive. The endomorphisms of $x$ form the stabilizer of $x$, `ActionCategory.stabilizerIsoEnd`, and the functor `ActionCategory.π` to `SingleObj G` forgets the objects. The functors `ActionCategory.curry` and `ActionCategory.uncurry` describe the functors from the action groupoid to a group by maps into a semidirect product.

#### Continuous actions

For a topological monoid $G$ and a concrete category $V$ whose forgetful functor factors through topological spaces, `Action.IsContinuous X` says that the action map $G \times X \to X$ is continuous. The full subcategory of continuous actions is `ContAction V G`, and `DiscreteContAction V G` is the full subcategory of continuous actions on discrete spaces. The functors `ContAction.res` and `Functor.mapContAction` are the restriction and the change of $V$, with the condition that they keep actions continuous.

#### Common errors

1. In Mathlib, `Action` is a top-level name, not `CategoryTheory.Action`. The same holds for `ContAction`, while `ActionCategory` and `Functor.mapAction` are in the namespace `CategoryTheory`.
2. A map `f : M ⟶ N` is not a map of $V$. Use `f.hom` for the underlying map, and `Action.hom_ext` to prove that two maps are equal.
3. The tensor product of actions uses the diagonal action. The left regular action on $G \times X$ with trivial action on $X$ is a different object, and `Action.leftRegularTensorIso` is needed to compare the two.

### Exercises

1. (A) Show that an object of `Action (Type u) G` with $G$ the trivial group is the same as a type, and compare with `Action.actionPUnitEquivalence`.
2. (A) Let $f : M \to N$ be a map of $G$-sets that is a bijection. Show directly that its inverse commutes with the actions, as in `Action.isIso_of_hom_isIso`.
3. (B) Compute the product of two $G$-sets in `Action (Type u) G` and check that the action on the product is the diagonal action.
4. (B) For a group $G$ and a $G$-set $X$, show that the isomorphism class of the object $x$ of `ActionCategory G X` is the orbit of $x$, and that the group of automorphisms of $x$ is its stabilizer.
5. (B) Verify the inverse map in the proof of `Action.diagonalSuccIsoTensorTrivial` and check that it commutes with the actions.
6. (C) Let $k$ be a field and $G$ a finite group. Use `Action.instAbelian` and the equivalence with `SingleObj G ⥤ ModuleCat k` to show that the kernel of a map of representations is the kernel of the underlying linear map with the restricted action.

### Reference

<?reference?>
