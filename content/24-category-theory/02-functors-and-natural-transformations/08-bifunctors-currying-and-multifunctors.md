---
title: Bifunctors, currying and multifunctors
kind: api
modules:
  - Mathlib.CategoryTheory.Functor.Currying
  - Mathlib.CategoryTheory.Functor.CurryingThree
  - Mathlib.CategoryTheory.Functor.CurryingFour
  - Mathlib.CategoryTheory.Functor.Trifunctor
  - Mathlib.CategoryTheory.Functor.Quadrifunctor
  - Mathlib.CategoryTheory.Functor.Hom
  - Mathlib.CategoryTheory.Functor.FunctorHom
  - Mathlib.CategoryTheory.Functor.Functorial
  - Mathlib.CategoryTheory.Functor.OfSequence
explains:
  E2: [CategoryTheory.Functor.currying, CategoryTheory.Functor.curry, CategoryTheory.Functor.uncurry, CategoryTheory.Functor.flipping, CategoryTheory.Functor.currying₃, CategoryTheory.bifunctorComp₁₂, CategoryTheory.Functor.hom, CategoryTheory.Functor.functorHom, CategoryTheory.Functor.homObjEquiv, CategoryTheory.Functor.ofSequence]
  E1: auto
families: []
requires: [V24.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Bifunctors, currying and multifunctors

### Overview

A functor of two variables, or *bifunctor*, is a functor $C \times D \to E$ out of a product category. The functor $\mathrm{Hom} : C^{op} \times C \to \mathbf{Set}$ and the tensor product of modules are the main examples. Mathlib prefers another form: a functor $C \to (D \to E)$ into a functor category, so that a bifunctor `F : C ⥤ D ⥤ E` takes an object `X` of `C` to a functor `F.obj X : D ⥤ E`. The two forms are equivalent by *currying*, as functions $A \times B \to C$ correspond to functions $A \to (B \to C)$. The tensor product of a monoidal category in Chapter 7 is a bifunctor in the curried form.

This section describes the currying equivalences for two, three and four variables, the composition of bifunctors and trifunctors, the hom functor and the internal hom of type-valued functors, the class `Functorial` for unbundled functors, and the functors out of $\mathbb{N}$ built from a sequence of morphisms. It needs the functor categories of Section 2.

### The library around it

#### Currying two variables

The functor `Functor.curry : (C × D ⥤ E) ⥤ C ⥤ D ⥤ E` sends a functor $F$ of a pair to the functor $X \mapsto F(X, -)$. The lemma `Functor.curry_obj_obj_obj` says that `((curry.obj F).obj X).obj Y = F.obj (X, Y)`. The functor `Functor.uncurry` goes back, and `Functor.uncurry_obj_obj` says that `(uncurry.obj F).obj (X, Y) = (F.obj X).obj Y`. A morphism $(f, g) : (X, Y) \to (X', Y')$ of the product goes to the composite of $F(f, Y)$ and $F(X', g)$, the two ways around a commutative square.

The two functors form an equivalence of categories `Functor.currying : (C ⥤ D ⥤ E) ≌ (C × D ⥤ E)`. The proof is direct: both composites are the identity on objects up to the equality of a pair with its components, so the unit and the counit are identities. The same fact gives the bijections `Functor.curryingEquiv` and `Functor.curryingFlipEquiv` of types of functors, and the full faithfulness of `curry` and `uncurry`, by `Functor.fullyFaithfulCurry` and `Functor.fullyFaithfulUncurry`. The object-level form `Functor.curryObj` curries one functor without the functor `curry`.

The two variables of a bifunctor can be swapped. The functor `Functor.flip` of Section 2 sends `F : C ⥤ D ⥤ E` to `F.flip : D ⥤ C ⥤ E`, and `Functor.flipping` is the equivalence $(C \to (D \to E)) \simeq (D \to (C \to E))$ that it gives, with `Functor.flippingEquiv` on types. The isomorphisms `Functor.uncurryObjFlip` and `Functor.flipIsoCurrySwapUncurry` say that flipping is the same as composing with the swap of the product.

Composition with functors in each variable is natural:

| Lean name | Statement |
|---|---|
| `Functor.curryObjProdComp` | curry a functor precomposed with $F_1 \times F_2$ |
| `Functor.curryObjCompIso` | curry a functor followed by $G$ |
| `Functor.compFlipUncurryIso` | uncurry a flipped composite |
| `Functor.whiskeringRight₂` | postcompose a bifunctor with a functor, as a functor |
| `Functor.whiskeringLeft₂HomEquiv` | natural transformations after precomposition in both variables |

#### Three and four variables

The modules `Mathlib.CategoryTheory.Functor.CurryingThree` and `Mathlib.CategoryTheory.Functor.CurryingFour` repeat the construction. For three variables, `Functor.curry₃` and `Functor.uncurry₃` move between `C₁ × C₂ × C₃ ⥤ E` and `C₁ ⥤ C₂ ⥤ C₃ ⥤ E`, and `Functor.currying₃` is the equivalence. The product is associated to the right, so $C_1 \times C_2 \times C_3$ is $C_1 \times (C_2 \times C_3)$. The full faithfulness is `Functor.fullyFaithfulCurry₃` and `Functor.fullyFaithfulUncurry₃`. A trifunctor has six orders of its variables, and the library gives two swaps that generate them: `Functor.flip₁₃` exchanges the first and the third, and `Functor.flip₂₃` the second and the third. The functors `Functor.flip₁₃Functor` and `Functor.flip₂₃Functor` act on natural transformations too. For four variables the names are `Functor.curry₄`, `Functor.uncurry₄`, `Functor.currying₄` and `Functor.fullyFaithfulUncurry₄`, with the compatibility `Functor.curry₄ObjProdComp`.

#### Composition of multifunctors

Two bifunctors can be composed in two ways to make a trifunctor. Let $F_{12} : C_1 \to C_2 \to C_{12}$ and $G : C_{12} \to C_3 \to C_4$. Then `bifunctorComp₁₂ F₁₂ G` is the trifunctor
$$(X_1, X_2, X_3) \mapsto G(F_{12}(X_1, X_2), X_3).$$
Let $F : C_1 \to C_{23} \to C_4$ and $G_{23} : C_2 \to C_3 \to C_{23}$. Then `bifunctorComp₂₃ F G₂₃` is the trifunctor
$$(X_1, X_2, X_3) \mapsto F(X_1, G_{23}(X_2, X_3)).$$
For a monoidal category with $F_{12} = G = F = G_{23} = \otimes$, the two trifunctors are $(X_1 \otimes X_2) \otimes X_3$ and $X_1 \otimes (X_2 \otimes X_3)$, and the associator of Chapter 7 is a natural isomorphism between them. The functors `bifunctorComp₁₂Functor` and `bifunctorComp₂₃Functor` make the compositions functorial in the bifunctors, so that a natural transformation between bifunctors gives one between the composites.

The module `Mathlib.CategoryTheory.Functor.Quadrifunctor` does the same for four variables. The quadrifunctor `trifunctorComp₂₃₄ F G₂₃₄` inserts a trifunctor $G_{234}$ into the second variable of a bifunctor $F$, and `trifunctorComp₃₄ F G₃₄` inserts a bifunctor $G_{34}$ into the third variable of a trifunctor $F$. These are the shapes of the pentagon axiom of a monoidal category. The library uses them in the homological algebra of Volume 26, where a total complex of a tensor product of three complexes is a trifunctor.

#### The hom functor and the internal hom

The module `Mathlib.CategoryTheory.Functor.Hom` defines `Functor.hom C : Cᵒᵖ × C ⥤ Type v`, the hom functor of a locally small category, which sends $(X, Y)$ to $X \to Y$. A morphism $(f^{op}, g)$ acts by $h \mapsto f \gg h \gg g$. Its curried form is the Yoneda embedding of Chapter 3.

The module `Mathlib.CategoryTheory.Functor.FunctorHom` builds an internal hom in a functor category. For two functors $F, G : C \to D$ and a functor $A : C \to \mathbf{Type}$, the structure `Functor.HomObj F G A` holds a family of maps `app c : A.obj c → (F.obj c ⟶ G.obj c)` that is natural in $c$, by its field `Functor.HomObj.naturality`. The functor `Functor.functorHom F G : C ⥤ Type` sends $c$ to the natural families defined on the objects under $c$, and its main property is the bijection
$$\mathrm{Hom}(A, \underline{\mathrm{Hom}}(F, G)) \cong \mathrm{HomObj}(F, G, A),$$
which is `Functor.functorHomEquiv`. For type-valued functors, `Functor.homObjEquiv` identifies `HomObj F G A` with the natural transformations $F \otimes A \to G$, where $\otimes$ is the pointwise product. So `functorHom` is a right adjoint of $- \otimes F$, the internal hom of the cartesian closed category of presheaves. The bijection `Functor.natTransEquiv` says that the global elements of `F.functorHom G` are the natural transformations $F \to G$. The proof of the main bijection sends a transformation $\alpha : A \to \underline{\mathrm{Hom}}(F, G)$ to the family that evaluates $\alpha_c(a)$ at the identity of $c$, as in the Yoneda lemma.

#### Unbundled functors

A functor in Mathlib is a structure that bundles the map on objects with the map on morphisms. The class `Functorial F` is the unbundled form: for a function `F : C → D` on objects, it holds the map `Functorial.map F` on morphisms and the two laws `Functorial.map_id` and `Functorial.map_comp`. The definition `Functor.of F` bundles it into a functor. The instance `functorial_id` and the definition `functorial_comp` give the identity and the composite. The class is little used in the library, and new code should use `Functor` directly.

#### Functors out of the natural numbers

A sequence of objects $X_0, X_1, X_2, \dots$ with morphisms $f_n : X_n \to X_{n+1}$ is a functor from $\mathbb{N}$, with its order as a category. The definition `Functor.ofSequence f : ℕ ⥤ C` builds it. For $i \le j$, the image of the morphism $i \to j$ is the composite $f_i \gg \dots \gg f_{j-1}$, defined by recursion in `Functor.OfSequence.map`. The lemmas `Functor.OfSequence.map_id`, `Functor.OfSequence.map_le_succ` and `Functor.OfSequence.map_comp` give the functor laws. The proof of `map_comp` is an induction on $k$ in $i \le j \le k$. The dual `Functor.ofOpSequence` builds a functor `ℕᵒᵖ ⥤ C` from morphisms $X_{n+1} \to X_n$, the shape of an inverse system. A natural transformation between two such functors is given by its components, if they commute with the maps $n \to n+1$: this is `NatTrans.ofSequence`, and `NatTrans.ofOpSequence` is the dual. A sequential colimit, such as the union of an increasing chain of subgroups, is a colimit over `Functor.ofSequence`.

#### Common errors

1. A bifunctor in Mathlib is `F : C ⥤ D ⥤ E`, and its value at $(X, Y)$ is `(F.obj X).obj Y`. The map on a morphism $g$ of the second variable is `(F.obj X).map g`, and the map on a morphism $f$ of the first variable is `(F.map f).app Y`.
2. `C₁ × C₂ × C₃` is `C₁ × (C₂ × C₃)`. An object is written `(X₁, X₂, X₃)`, but its second component is the pair `(X₂, X₃)`.
3. `Functor.ofSequence` needs morphisms `X n ⟶ X (n + 1)` for each `n`. The map of $i \le j$ is defined by recursion, so `simp` computes it only for explicit numbers or through the lemmas `Functor.OfSequence.map_le_succ` and `Functor.OfSequence.map_comp`.

### Exercises

1. (A) Write the hom functor `Functor.hom C` in curried form and identify it with the Yoneda embedding.
2. (A) Show that `Functor.curry` and `Functor.uncurry` are inverse on objects, up to the equality of a pair with its components.
3. (B) Let $\otimes$ be the tensor product of a monoidal category. Describe the trifunctors `bifunctorComp₁₂` and `bifunctorComp₂₃` built from it, and write the associator as a natural isomorphism between them.
4. (B) Show that `Functor.flip₁₃` and `Functor.flip₂₃` generate all six orders of the variables of a trifunctor.
5. (B) Build the functor `ℕ ⥤ AddCommGrpCat` that sends $n$ to $\mathbb{Z}$ and each map $n \to n + 1$ to multiplication by $2$, and describe its colimit.
6. (C) Prove that `Functor.functorHom F G` is an internal hom: show that natural transformations $A \times F \to G$ correspond to natural transformations $A \to$ `F.functorHom G` for type-valued functors.

### Reference

<?reference?>
