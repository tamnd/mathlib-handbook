---
title: Strict initial objects, disjoint coproducts and formal coproducts
kind: api
modules:
  - Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
  - Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
  - Mathlib.CategoryTheory.Limits.MonoCoprod
  - Mathlib.CategoryTheory.Limits.VanKampen
  - Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
  - Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
  - Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
  - Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy
explains:
  E2: [CategoryTheory.Limits.HasStrictInitialObjects, CategoryTheory.Limits.mulIsInitial, CategoryTheory.Limits.CoproductDisjoint, CategoryTheory.Limits.MonoCoprod, CategoryTheory.Limits.MonoCoprod.mono_of_injective, CategoryTheory.IsUniversalColimit, CategoryTheory.IsVanKampenColimit, CategoryTheory.Limits.FormalCoproduct, CategoryTheory.Limits.FormalCoproduct.eval, CategoryTheory.Limits.FormalCoproduct.cech, CategoryTheory.BinaryCofan.isPullback_initial_to_of_isVanKampen]
  E1: auto
lower:
  CategoryTheory.IsUniversalColimit: "the pullback stability half of IsVanKampenColimit, used here only for the disjointness of coproducts; the theory of extensive and adhesive categories that rests on it is outside a first course"
  CategoryTheory.IsVanKampenColimit: "the descent condition of adhesive and extensive categories, which Volume 25 takes up with FinitaryExtensive; this section needs only its consequences for coproducts"
  CategoryTheory.BinaryCofan.isPullback_initial_to_of_isVanKampen: "the binary case of isPullback_initial_to_of_cofan_isVanKampen, a step toward the disjointness of van Kampen coproducts"
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Strict initial objects, disjoint coproducts and formal coproducts

### Overview

In the category of sets, coproducts have three properties that are not true in every category. The empty set is strict: each function into it is a bijection. Coproducts are disjoint: the two copies in $A \sqcup B$ have an empty intersection, and the inclusions are injective. Coproducts are stable under pullback: the pullback of $A \sqcup B \to S$ along a map $T \to S$ is the coproduct of the two pullbacks. This section gives the classes that state these properties in a general category, and the results that connect them.

The last part of the section constructs the category of formal coproducts of a category $C$. Its objects are families of objects of $C$, and it is the free category with coproducts on $C$ in a sense that `FormalCoproduct.eval` makes precise. Over it, a family of objects has a Čech simplicial object, used for the descent of sheaves.

### The library around it

#### Strict initial objects

An initial object $I$ is strict if each map $A \to I$ is an isomorphism. The class `HasStrictInitialObjects C` says that each initial object of $C$ is strict, with the field `HasStrictInitialObjects.out`. A thin category has strict initial objects, the instance `instHasStrictInitialObjectsOfIsThin`. To prove the class it is enough to test the chosen initial object, `hasStrictInitialObjects_of_initial_is_strict`.

**Proposition.** Let $C$ have strict initial objects, and let $I$ be initial. Then $X \times I \cong I$ for each $X$ such that the product exists.

*Proof sketch.* The projection $X \times I \to I$ is a map into an initial object, so it is an isomorphism. $\square$

The Lean form is `mulIsInitial X h`, and `isInitialMul` is the version with the factors exchanged. The other consequences are `IsInitial.isIso_to`, a map into $I$ is an isomorphism, `IsInitial.subsingleton_to`, there is at most one map from $A$ to $I$, and the instance `initial_mono_of_strict_initial_objects`, maps out of $I$ are monomorphisms. The dual class `HasStrictTerminalObjects` has `IsTerminal.isIso_from` and `limit_π_isIso_of_is_strict_terminal`.

#### Disjoint coproducts and mono inclusions

The class `CoproductDisjoint X`, for a family `X : ι → C`, says two things about each colimit cofan $c$. The inclusions are monomorphisms, `CoproductDisjoint.mono_inj`, and for $i \ne j$ the pullback of the inclusions of $X_i$ and $X_j$ is initial, `CoproductDisjoint.nonempty_isInitial_of_ne`. The class `CoproductsOfShapeDisjoint C ι` asks this for each family of shape $\iota$, and `BinaryCoproductDisjoint X Y` and `BinaryCoproductsDisjoint C` are the binary forms. When binary coproducts are disjoint, maps out of an initial object are monomorphisms, `initialMonoClass_of_coproductsDisjoint`. The definitions `IsInitial.ofCoproductDisjoint` and `IsInitial.ofBinaryCoproductDisjoint` give the initial object from a pullback square.

The weaker class `MonoCoprod C` only asks that the left inclusion $A \to A \sqcup B$ of each binary coproduct is a monomorphism. The right inclusion follows by symmetry, the instance `MonoCoprod.instMonoInr`. A category with zero morphisms is in the class, `monoCoprodOfHasZeroMorphisms`, because the inclusion has a retraction, and so is the category of types, `MonoCoprod.monoCoprodType`.

**Proposition.** Let $C$ be in `MonoCoprod`, let `X : I → C`, and let $\iota : J \to I$ be injective. Then the map $\coprod_j X_{\iota(j)} \to \coprod_i X_i$ is a monomorphism, when the coproducts exist.

*Proof sketch.* Let $K$ be the complement of the image of $\iota$. The coproduct over $I$ is the binary coproduct of the coproduct over the image and the coproduct over $K$. The coproduct over the image is the coproduct over $J$, because $\iota$ is a bijection onto its image. So the map is the left inclusion of a binary coproduct, a monomorphism. $\square$

The Lean statement is `MonoCoprod.mono_of_injective`, and the inclusion of one object is the instance `MonoCoprod.mono_ι`. The class transfers along a functor that preserves binary coproducts and reflects monomorphisms, `MonoCoprod.monoCoprod_of_preservesCoprod_of_reflectsMono`.

#### Copowers of an object

For an object $R$ of a category with coproducts, the functor `sigmaConst.obj R` sends a type $T$ to the coproduct of $T$ copies of $R$. It preserves all colimits, the instance `instPreservesColimitsOfSizeObjFunctorTypeSigmaConst`. A functor that preserves coproducts commutes with it, `sigmaConstObjCompIso F X`. With zero morphisms, a map $f : \alpha \to \beta$ of types gives a cokernel cofork of the copowers, `sigmaConstCokernelCofork R f`, and `isColimitSigmaConstCokernelCofork` proves that it is a cokernel.

#### Universal and van Kampen colimits

A natural transformation $\alpha : F' \to F$ is equifibered when each naturality square is a pullback, `NatTrans.Equifibered α`. Let $c$ be a cocone over $F$, $c'$ a cocone over $F'$, and $f : c'.\mathrm{pt} \to c.\mathrm{pt}$ a map compatible with $\alpha$.

**Definition.** The cocone $c$ is universal, `IsUniversalColimit c`, if $c'$ is a colimit whenever each square from $F'(j)$ to $c.\mathrm{pt}$ is a pullback. It is van Kampen, `IsVanKampenColimit c`, if $c'$ is a colimit exactly when each of these squares is a pullback.

So a universal colimit is stable under pullback, and a van Kampen colimit has also the converse property of descent. A van Kampen cocone is universal, `IsVanKampenColimit.isUniversal`. The results for coproducts connect this section:

| Lean name | Statement |
|---|---|
| `mono_of_cofan_isVanKampen` | the inclusions of a van Kampen coproduct are monomorphisms |
| `isPullback_initial_to_of_cofan_isVanKampen` | two different inclusions have an initial pullback |
| `hasStrictInitial_of_isUniversal` | if the coproduct of two initial objects is universal, initial objects are strict |
| `IsInitial.isVanKampenColimit` | with strict initial objects, the empty cocone on an initial object is van Kampen |
| `BinaryCofan.isVanKampen_iff` | the binary form of the definition |
| `isVanKampenColimit_of_evaluation` | in a functor category, van Kampen can be tested at each object |

So a van Kampen coproduct is disjoint. These are the conditions in the definition of an extensive category, which is in Volume 25.

The binary form of the second row has its own name, and its proof shows how the definition is used.

**Proposition.** Let $C$ have an initial object $0$, and let $c$ be a van Kampen binary cofan on $X$ and $Y$, with point $P$ and inclusions $i_X$ and $i_Y$. Then the square with the maps $0 \to X$, $0 \to Y$, $i_X$ and $i_Y$ is a pullback.

*Proof.* Take the pair $(0, Y)$ with the cofan $c'$ that has point $Y$ and the inclusions $0 \to Y$ and $\mathrm{id}_Y$. Map it to the pair $(X, Y)$ by $0 \to X$ and $\mathrm{id}_Y$, and map the point $Y$ to $P$ by $i_Y$. A transformation between diagrams on a discrete shape is equifibered, and the two squares commute. The cofan $c'$ is a colimit, because $0$ is initial and its second inclusion is an isomorphism. So the van Kampen property says that both squares are pullbacks. The square at the left object is the square of the statement, with its sides exchanged. $\square$

::: mathlib
`CategoryTheory.BinaryCofan.isPullback_initial_to_of_isVanKampen` · `Mathlib.CategoryTheory.Limits.VanKampen`

The conclusion is `IsPullback (initial.to X) (initial.to Y) c.inl c.inr`, so the pullback of the two inclusions is the chosen initial object. The colimit step is `Limits.BinaryCofan.isColimit_iff_isIso_inr`.

<?decl CategoryTheory.BinaryCofan.isPullback_initial_to_of_isVanKampen?>
:::

#### Formal coproducts

An object of `FormalCoproduct C` is a type `X.I` and a family `X.obj : X.I → C`. It stands for the coproduct $\coprod_{i} X_i$, which need not exist in $C$. A map $X \to Y$ is a function $f : X.I \to Y.I$ and maps $\varphi_i : X_i \to Y_{f(i)}$, the structure `FormalCoproduct.Hom` with the fields `f` and `φ`. This is the form of a map out of a coproduct into a coproduct, where each summand goes to one summand.

The functor `FormalCoproduct.incl C` sends $X$ to the family with one object. It is fully faithful, `FormalCoproduct.fullyFaithfulIncl`, and it sends a terminal object to a terminal object, `FormalCoproduct.isTerminalIncl`. The category has all coproducts of the universe of the index types, the instance `FormalCoproduct.instHasCoproducts`, with the cofan `FormalCoproduct.cofan` and the colimit proof `FormalCoproduct.isColimitCofan`. Each object is the coproduct of its summands, `FormalCoproduct.coproductIsoSelf`. The category has a terminal object and pullbacks when $C$ has them, the instances `FormalCoproduct.instHasTerminal` and `FormalCoproduct.instHasPullbacks`.

**Theorem.** Let $A$ have coproducts. Each functor $G : C \to A$ extends to a functor $\mathrm{FormalCoproduct}(C) \to A$ that preserves coproducts, and the composite with `incl` is $G$ again.

The extension sends $X$ to $\coprod_i G(X_i)$. In Lean it is `FormalCoproduct.eval C A`, a functor from `C ⥤ A` to `FormalCoproduct C ⥤ A`, with `FormalCoproduct.evalCompInclIsoId` for the composite. For presheaves the form is `FormalCoproduct.evalOp`, which uses products in $A$ and turns coproducts into products.

#### The Čech object

Let $C$ have finite products and let $U$ be a formal coproduct, for example a cover $(U_j)_{j}$. For a type $\alpha$ such that $C$ has products of shape $\alpha$, `FormalCoproduct.power U α` is the formal coproduct, indexed by functions $i : \alpha \to U.I$, of the products $\prod_a U_{i(a)}$. The simplicial object `U.cech` sends $[n]$ to the power over `Fin (n + 1)`, so its objects are the formal coproducts of the finite intersections $U_{i_0} \times \dots \times U_{i_n}$. The functor `FormalCoproduct.cechFunctor` makes it functorial in $U$.

With a terminal object $T$ of $C$, the module `Mathlib.CategoryTheory.Limits.FormalCoproducts.ExtraDegeneracy` identifies `U.cech` with the Čech nerve of the map from $U$ to $T$, `FormalCoproduct.cechIsoCechNerve`. If some $U_{i_0}$ has a map from $T$, the augmented Čech object has an extra degeneracy, `FormalCoproduct.extraDegeneracyCech`, so it is contractible.

#### Common errors

1. `HasStrictInitialObjects C` is about each initial object, but it does not give an initial object. Use it together with `HasInitial C`.
2. `MonoCoprod C` does not say that coproducts are disjoint, because it says nothing about the pullback of two inclusions. For disjointness, use `CoproductDisjoint` or `BinaryCoproductsDisjoint C`.
3. A map in `FormalCoproduct C` sends each summand into one summand. A map $X \to Y$ in $C$ from one object into a coproduct that exists in $C$ need not come from a map of formal coproducts.

### Exercises

1. (A) Show that the empty set is a strict initial object of the category of sets.
2. (A) Show that the initial object of the category of groups is not strict.
3. (B) Prove that in a category with strict initial objects, $X \times I \cong I$ for an initial $I$.
4. (B) Prove that the inclusions of a binary coproduct in the category of types are monomorphisms with an empty pullback.
5. (B) Describe the maps from a formal coproduct with one summand to a formal coproduct with two summands.
6. (C) In a category with an initial object, prove that the inclusions of a van Kampen binary coproduct are monomorphisms.

### Reference

<?reference?>
