---
title: Arrows, commutative squares and composable arrows
kind: api
modules:
  - Mathlib.CategoryTheory.Comma.Arrow
  - Mathlib.CategoryTheory.Comma.CardinalArrow
  - Mathlib.CategoryTheory.Comma.CatCommSq
  - Mathlib.CategoryTheory.CommSq
  - Mathlib.CategoryTheory.CatCommSq
  - Mathlib.CategoryTheory.Category.Factorisation
  - Mathlib.CategoryTheory.ComposableArrows.Basic
  - Mathlib.CategoryTheory.ComposableArrows.One
  - Mathlib.CategoryTheory.ComposableArrows.Two
  - Mathlib.CategoryTheory.ComposableArrows.Three
  - Mathlib.CategoryTheory.ComposableArrows.Four
explains:
  E2: [CategoryTheory.Arrow, CategoryTheory.Arrow.isIso_of_isIso_left_of_isIso_right, CategoryTheory.Arrow.finite_iff, CategoryTheory.CommSq, CategoryTheory.CommSq.horiz_comp, CategoryTheory.CommSq.LiftStruct, CategoryTheory.CatCommSq, CategoryTheory.Factorisation, CategoryTheory.ComposableArrows, CategoryTheory.ComposableArrows.mkOfObjOfMapSucc]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Arrows, commutative squares and composable arrows

### Overview

Much of category theory is about diagrams: a morphism, a commutative square, a chain of composable morphisms. The library has a type for each of these shapes. A morphism of $C$ is an object of the arrow category `Arrow C`, and a morphism of arrows is a commutative square. A commutative square of four given morphisms is the proposition `CommSq f g h i`. A square of functors that commutes up to a chosen isomorphism is the class `CatCommSq T L R B`. A chain $X_0 \to X_1 \to \cdots \to X_n$ is a functor from the ordered set $\{0, \ldots, n\}$, of type `ComposableArrows C n`.

These types are the language of the later volumes. Lifting properties, factorization systems and model structures are stated with `CommSq` and `Arrow`. Exact sequences and the long exact sequence of homology in Volume 26 are stated with `ComposableArrows`. The arrow category is a comma category of Section 3, and the category of factorizations of a morphism is a close relative of the slice categories.

### The library around it

#### The arrow category

The arrow category `Arrow C` is the comma category `Comma (𝟭 C) (𝟭 C)`. An object `f : Arrow C` has a source `f.left`, a target `f.right` and a morphism `f.hom : f.left ⟶ f.right`. The constructor `Arrow.mk` makes an arrow from a morphism, and a coercion `Arrow.instCoeOutHom` does the same silently. A morphism `sq : f ⟶ g` of arrows is a pair of morphisms $u = $ `sq.left` and $v = $ `sq.right` that make the square
$$u \gg g = f \gg v$$
commute, where $\gg$ is the order of composition of the library. The equation is `Arrow.w`, and `Arrow.w_mk` is its form for arrows built by `Arrow.mk`. The constructors `Arrow.homMk` and `Arrow.homMk'` build a morphism from the two sides and a proof of the equation, and `Arrow.isoMk` and `Arrow.isoMk'` build an isomorphism from two isomorphisms. The lemmas `Arrow.comp_left`, `Arrow.comp_right`, `Arrow.id_left` and `Arrow.id_right` compute composites and identities side by side, and `Arrow.hom_ext` says that two morphisms with the same sides are equal.

**Proposition.** A morphism of arrows is an isomorphism if and only if both of its sides are isomorphisms.

*Proof.* The functors `Arrow.leftFunc` and `Arrow.rightFunc`, which take the source and the target, send isomorphisms to isomorphisms. Conversely, let $u$ and $v$ be invertible with $u g = f v$ in diagram order. Then $u^{-1} f = g v^{-1}$, so the pair $(u^{-1}, v^{-1})$ is a morphism $g \to f$. It is inverse to $(u, v)$ because composition is computed side by side. $\square$

The converse direction is `Arrow.isIso_of_isIso_left_of_isIso_right`, and the instances `Arrow.isIso_left` and `Arrow.isIso_right` give the first direction. The lemma `Arrow.isIso_iff_isIso_of_isIso` says that if two arrows are connected by an isomorphism of arrows, then one is an isomorphism exactly when the other is one. A functor $F$ acts on arrows by `Functor.mapArrow`, and `Functor.mapArrowEquivalence` lifts an equivalence $C \simeq D$ to an equivalence of arrow categories. The equivalence `Arrow.equivSigma` identifies the type of arrows with the dependent sum of the Hom sets.

The module `Mathlib.CategoryTheory.Comma.CardinalArrow` compares the size of `Arrow C` with the size of `C`. The lemma `Arrow.finite_iff` says that `Arrow C` is finite exactly when `C` is a finite category, and `hasCardinalLT_of_hasCardinalLT_arrow` says that a bound on the arrows bounds the objects, since each object has an identity arrow. For a thin category and an infinite cardinal the two bounds agree: `hasCardinalLT_arrow_iff_of_isThin`. The lemmas `small_of_small_arrow` and `locallySmall_of_small_arrow` deduce smallness from the smallness of the arrows. The module `Mathlib.CategoryTheory.Comma.CatCommSq` has the instance `Arrow.catCommSq`: a commutative square of functors gives a commutative square of the functors `Functor.mapArrow`.

#### Commutative squares

The proposition `CommSq f g h i` says that the square with top `f : W ⟶ X`, left side `g : W ⟶ Y`, right side `h : X ⟶ Z` and bottom `i : Y ⟶ Z` commutes: `f ≫ h = g ≫ i`. The field is `CommSq.w`. It is a structure with one field, so it can carry more information in its extensions: the pullback squares `IsPullback` of Chapter 4 extend it.

| Lean name | Statement |
|---|---|
| `CommSq.flip` | a square commutes if and only if its transpose commutes |
| `CommSq.horiz_comp` | two squares side by side compose to a square |
| `CommSq.vert_comp` | two squares one above the other compose to a square |
| `CommSq.horiz_inv` | a square with invertible top and bottom gives a square with the inverses |
| `CommSq.of_arrow` | a morphism of arrows is a commutative square |
| `Functor.map_commSq` | a functor sends commutative squares to commutative squares |
| `CommSq.op` | a square commutes in $C^{\mathrm{op}}$ if it commutes in $C$ |

**Proposition (pasting).** If the squares $(f, g, h, i)$ and $(f', h, h', i')$ commute, then the outer rectangle $(f \gg f', g, h', i \gg i')$ commutes.

*Proof.* In diagram order, $f f' h' = f h i' = g i i'$, by the second square and then by the first. $\square$

A square $(f, i, p, g)$ with top $f : A \to X$, left side $i : A \to B$, right side $p : X \to Y$ and bottom $g : B \to Y$ may have a *lift*: a diagonal $l : B \to X$ with $i l = f$ and $l p = g$. The structure `CommSq.LiftStruct` holds a lift with the two equations `CommSq.LiftStruct.fac_left` and `CommSq.LiftStruct.fac_right`. The class `CommSq.HasLift` says that a lift exists, by `CommSq.HasLift.iff`, and `CommSq.lift` chooses one. This is the language of the lifting properties of the later volumes, such as the classes of cofibrations and fibrations of a model category. A lift is unique when $i$ is an epimorphism or $p$ is a monomorphism: these are the instances `CommSq.subsingleton_liftStruct_of_epi` and `CommSq.subsingleton_liftStruct_of_mono`. The equivalence `CommSq.LiftStruct.opEquiv` matches the lifts of a square with the lifts of the opposite square.

#### Squares of functors

The class `CatCommSq T L R B` holds an isomorphism `CatCommSq.iso T L R B : T ⋙ R ≅ L ⋙ B` for a square of functors with top `T`, left side `L`, right side `R` and bottom `B`. It is a class, not a proposition, because the isomorphism is data, and different isomorphisms give different squares. The constructions follow the pattern of `CommSq`: `CatCommSq.hComp` and `CatCommSq.vComp` paste squares, `CatCommSq.hId` and `CatCommSq.vId` are the identity squares, and `CatCommSq.hInv` and `CatCommSq.vInv` invert the horizontal or the vertical sides when they are equivalences. The lemmas `CatCommSq.hInv_hInv` and `CatCommSq.vInv_vInv` say that inverting twice gives the square back, and the equivalences `CatCommSq.hInvEquiv` and `CatCommSq.vInvEquiv` record this. Such squares appear where a construction is compatible with an equivalence, for example in localization.

#### Factorisations

For a morphism $f : X \to Y$, a *factorisation* is an object $Z$ with $\iota : X \to Z$ and $\pi : Z \to Y$ such that $\iota \gg \pi = f$. The structure `Factorisation f` has the fields `Factorisation.mid`, `Factorisation.ι`, `Factorisation.π` and the equation `Factorisation.ι_π`. A morphism of factorisations is a map of the middle objects that commutes with both $\iota$ and $\pi$. The category of factorisations has an initial object `Factorisation.initial`, the factorisation $X \xrightarrow{1} X \xrightarrow{f} Y$, and a terminal object `Factorisation.terminal`, the factorisation $X \xrightarrow{f} Y \xrightarrow{1} Y$. The proofs are `Factorisation.IsInitial_initial` and `Factorisation.IsTerminal_terminal`. The unique map from the initial object to $(Z, \iota, \pi)$ is $\iota$ itself, and the unique map to the terminal object is $\pi$. The functor `Factorisation.forget` takes the middle object.

#### Composable arrows

The type `ComposableArrows C n` is the type of functors `Fin (n + 1) ⥤ C`, where `Fin (n + 1)` is the ordered set $\{0, \ldots, n\}$ seen as a category. Such a functor is a chain of $n$ composable morphisms $X_0 \to X_1 \to \cdots \to X_n$, together with all the composites. For `F : ComposableArrows C n`, the object `F.obj' i` is $X_i$ for a natural number $i \le n$, and `F.map' i j` is the composite $X_i \to X_j$ for $i \le j \le n$. The inequalities are side goals that a tactic proves, so that `F.map' 0 2` needs no proof term in a concrete case. The endpoints are `ComposableArrows.left` and `ComposableArrows.right`, and `ComposableArrows.hom` is the composite from one to the other. The lemmas `ComposableArrows.map'_self` and `ComposableArrows.map'_comp` are the functor laws in this notation.

**Proposition.** A chain of $n$ composable morphisms determines a unique object of `ComposableArrows C n`, up to the obvious identifications: the functor from $\{0, \ldots, n\}$ is determined by its values on the steps $i \to i + 1$.

*Proof sketch.* The category $\{0, \ldots, n\}$ has at most one morphism $i \to j$, and it is the composite of the steps $i \to i + 1 \to \cdots \to j$. So a functor must send $i \to j$ to the composite of the images of the steps, and this rule defines a functor. $\square$

The general constructor is `ComposableArrows.mkOfObjOfMapSucc`, from the objects and the maps of the steps. For small $n$ the library has the constructors `ComposableArrows.mk₀` to `ComposableArrows.mk₅`, so that `ComposableArrows.mk₂ f g` is the chain $X_0 \xrightarrow{f} X_1 \xrightarrow{g} X_2$. The lemmas `ComposableArrows.mk₁_surjective` to `ComposableArrows.mk₅_surjective` say that each chain has this form. The equivalence `ComposableArrows.arrowEquiv` identifies `ComposableArrows C 1` with `Arrow C`.

Morphisms of chains are natural transformations. The constructor `ComposableArrows.homMk` builds one from its components and the commutativity of each square of steps, and `ComposableArrows.homMk₀` to `ComposableArrows.homMk₅` and `ComposableArrows.isoMk₀` to `ComposableArrows.isoMk₅` are the forms for small $n$. The extensionality lemmas `ComposableArrows.ext` and `ComposableArrows.hom_ext₂` reduce an equality to the steps.

Chains can be shortened and lengthened.

1. `ComposableArrows.δ₀` drops the first object, and `ComposableArrows.δlast` drops the last one. The functors `ComposableArrows.δ₀Functor` and `ComposableArrows.δlastFunctor` act on morphisms.
2. `ComposableArrows.precomp F f` adds a new first morphism $f : X \to X_0$, and `ComposableArrows.precomp_δ₀` says that dropping it gives `F` back.
3. `ComposableArrows.arrow F i` is the single step $X_i \to X_{i+1}$, and `ComposableArrows.functorArrows C i j n` is the functor that takes the arrow $X_i \to X_j$.
4. `ComposableArrows.whiskerLeft F Φ` reindexes along a monotone map $\Phi$, and `ComposableArrows.natAddLEFunctor` takes a segment of consecutive objects.
5. `ComposableArrows.opEquivalence` identifies the opposite of the category of chains in $C$ with the chains in $C^{\mathrm{op}}$, by reversing the order.

The modules `Mathlib.CategoryTheory.ComposableArrows.Two`, `Mathlib.CategoryTheory.ComposableArrows.Three` and `Mathlib.CategoryTheory.ComposableArrows.Four` hold the maps between the faces of a short chain, named after the face maps $\delta_i$ of a simplex. For example, `ComposableArrows.twoδ₂Toδ₁ f g fg` is the morphism from the arrow $f$ to the arrow $f g$ in `ComposableArrows C 1`, with components the identity and $g$. The primed forms, such as `ComposableArrows.twoδ₂Toδ₁'`, are the same maps for a chain of inequalities $i_0 \le i_1 \le i_2$ in a preorder. These maps are used by the spectral objects of homological algebra.

#### Common errors

1. The arguments of `CommSq f g h i` are top, left, right, bottom, and the equation is `f ≫ h = g ≫ i`. The square of a lifting problem `CommSq f i p g` uses the same order, so the left side `i` is the map to lift against and `p` is on the right.
2. `F.obj' i` and `F.map' i j` take natural numbers and side goals. When the side goal is not closed by the default tactic, Lean reports an error at the call, not at the definition of `F`. Give the proof by hand or use `F.obj` with an element of `Fin (n + 1)`.
3. `Arrow.mk f = Arrow.mk g` is an equation in a type of arrows of different sources and targets. Use `Arrow.mk_eq_mk_iff`, which gives equations of the sources and targets and transports with `eqToHom`, or work with isomorphisms of arrows instead.

### Exercises

1. (A) Show that `Arrow.leftToRight`, the transformation from `Arrow.leftFunc` to `Arrow.rightFunc`, has as its component at $f$ the morphism $f$ itself.
2. (A) Prove `CommSq.vert_comp` from the definition, and state the pasting of four squares in a $2 \times 2$ grid.
3. (A) Show that the category `Factorisation f` for $f = 1_X$ has an object that is both initial and terminal.
4. (B) Show that a commutative square $(f, i, p, g)$ with $i$ an isomorphism has exactly one lift, and give it.
5. (B) Let $C$ be a preorder. Show that `ComposableArrows C n` is equivalent to the type of monotone maps $\{0, \ldots, n\} \to C$ with the pointwise order.
6. (B) Prove `hasCardinalLT_arrow_iff_of_isThin`: in a thin category, an arrow is determined by its source and target, and for an infinite cardinal $\kappa$ a set of pairs of objects has size less than $\kappa$ when the set of objects does.

### Reference

<?reference?>
