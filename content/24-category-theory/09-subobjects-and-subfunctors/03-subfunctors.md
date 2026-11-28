---
title: Subfunctors
kind: api
modules:
  - Mathlib.CategoryTheory.Subfunctor.Basic
  - Mathlib.CategoryTheory.Subfunctor.Image
  - Mathlib.CategoryTheory.Subfunctor.Equalizer
  - Mathlib.CategoryTheory.Subfunctor.OfSection
  - Mathlib.CategoryTheory.Subfunctor.Finite
  - Mathlib.CategoryTheory.Subfunctor.Sieves
  - Mathlib.CategoryTheory.Subfunctor.Subobject
  - Mathlib.CategoryTheory.Subfunctor.SubmonoidFunctor
explains:
  E2: [CategoryTheory.Subfunctor, CategoryTheory.Subfunctor.ι, CategoryTheory.Subfunctor.range, CategoryTheory.Subfunctor.image_le_iff, CategoryTheory.Subfunctor.epi_iff_range_eq_top, CategoryTheory.Subfunctor.equalizer.forkIsLimit, CategoryTheory.Subfunctor.ofSection, CategoryTheory.Subfunctor.IsFinite, CategoryTheory.Subfunctor.orderIsoSubobject, CategoryTheory.SubmonoidFunctor]
  E1: auto
families: []
requires: [V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Subfunctors

### Overview

Section 1 defines the subobjects of an object in any category. For a functor $F : C \to \mathbf{Type}$ there is a concrete form. A *subfunctor* $G$ of $F$ is a family of subsets $G(U) \subseteq F(U)$, one for each object $U$, such that $F(i)$ sends $G(U)$ into $G(V)$ for each morphism $i : U \to V$. A subfunctor is a functor in its own right, and its inclusion into $F$ is a monomorphism of the functor category.

The subfunctors are easier to use than the subobjects: they are sets, the order is the inclusion of sets at each object, and the lattice operations are the operations on sets. The library proves that the two notions agree. For a presheaf $F : C^{\mathrm{op}} \to \mathbf{Type}$, subfunctors are subpresheaves, and they are the language of sieves and of sheaves in Volume 25. This section gives the subfunctors, their images and preimages, the equalizer of two maps, the subpresheaf that a section generates, the finitely generated subpresheaves, and the comparison with subobjects.

### The library around it

#### Subfunctors and their order

The structure `CategoryTheory.Subfunctor F`, for `F : C ⥤ Type w`, has two fields. The field `CategoryTheory.Subfunctor.obj` gives a set `G.obj U : Set (F.obj U)` at each object, and the field `CategoryTheory.Subfunctor.map` says that `F.map i` sends `G.obj U` into `G.obj V`. The order is the inclusion at each object, by `CategoryTheory.Subfunctor.le_def`, and the complete lattice `CategoryTheory.instCompleteLatticeSubfunctor` computes at each object: the lemmas `CategoryTheory.Subfunctor.sSup_obj`, `CategoryTheory.Subfunctor.sInf_obj`, `CategoryTheory.Subfunctor.iSup_obj` and `CategoryTheory.Subfunctor.iInf_obj` give the unions and the intersections.

**Proposition.** Each subfunctor $G$ of $F$ is a functor $C \to \mathbf{Type}$, and the inclusion $G \to F$ is a monomorphism.

*Proof.* Put $G(U)$ as the subtype of the elements of $G.\mathrm{obj}(U)$, and let $G(i)$ be the restriction of $F(i)$, which is defined by the field `map`. The functor laws hold because they hold for $F$. The inclusion is natural by definition. It is injective at each object, so it is a monomorphism, since a natural transformation of functors to types is a monomorphism if each component is injective. $\square$

The functor is `CategoryTheory.Subfunctor.toFunctor`, the inclusion is `CategoryTheory.Subfunctor.ι`, and the instance `CategoryTheory.Subfunctor.instMonoFunctorTypeι` gives the monomorphism. For $G \le G'$, the map `CategoryTheory.Subfunctor.homOfLe` is the inclusion of $G$ into $G'$, and `CategoryTheory.Subfunctor.homOfLe_ι` says that it commutes with the inclusions into $F$. The instance `CategoryTheory.Subfunctor.instIsIsoFunctorTypeιTop` says that the inclusion of $\top$ is an isomorphism.

#### Range, image and preimage

Let $p : F' \to F$ be a natural transformation. The *range* of $p$ is the subfunctor $U \mapsto p_U(F'(U))$ of $F$. More generally, a subfunctor $G'$ of $F'$ has an *image* in $F$, and a subfunctor $G$ of $F$ has a *preimage* in $F'$.

| Lean name | Statement |
|---|---|
| `CategoryTheory.Subfunctor.range p` | the range of $p$ |
| `CategoryTheory.Subfunctor.toRange p` | $p$ with its target restricted to the range, an epimorphism |
| `CategoryTheory.Subfunctor.lift f hf` | a map into $F$ whose range is in $G$, as a map into $G$ |
| `CategoryTheory.Subfunctor.lift_ι` | the lift followed by the inclusion is the original map |
| `CategoryTheory.Subfunctor.image` | the image of a subfunctor under $p$ |
| `CategoryTheory.Subfunctor.preimage` | the preimage of a subfunctor under $p$ |
| `CategoryTheory.Subfunctor.image_le_iff` | $G'.\mathrm{image}(p) \le G$ if and only if $G' \le G.\mathrm{preimage}(p)$ |
| `CategoryTheory.Subfunctor.range_ι` | the range of the inclusion of $G$ is $G$ |

The lemma `CategoryTheory.Subfunctor.image_le_iff` says that image and preimage form a Galois connection, as for the images and preimages of sets. The lemmas `CategoryTheory.Subfunctor.image_comp` and `CategoryTheory.Subfunctor.preimage_comp` give the behavior under a composite.

**Proposition.** A natural transformation $p : F' \to F$ of functors to types is an epimorphism if and only if its range is $\top$.

*Proof.* A morphism of the functor category is an epimorphism if and only if each component is one, because colimits in a functor category are computed at each object. In the category of types, the epimorphisms are the surjections. So $p$ is an epimorphism if and only if $p_U$ is surjective for each $U$, which is the statement that the range is the whole set at each object. $\square$

The statement is `CategoryTheory.Subfunctor.epi_iff_range_eq_top`. So `CategoryTheory.Subfunctor.toRange p` is always an epimorphism, and it is an isomorphism when $p$ is a monomorphism, by `CategoryTheory.Subfunctor.instIsIsoFunctorTypeToRangeOfMono`. Together these give the factorization of each natural transformation of functors to types into an epimorphism followed by a monomorphism.

#### Equalizers

Let $A$ be a subfunctor of $F_1$, and let $f, g : A \to F_2$ be two natural transformations. The subfunctor `CategoryTheory.Subfunctor.equalizer f g` of $F_1$ is the set of the elements $x \in A(U)$ with $f_U(x) = g_U(x)$. The lemma `CategoryTheory.Subfunctor.mem_equalizer_iff` gives the membership, and `CategoryTheory.Subfunctor.equalizer_le` says that the equalizer is in $A$. The map `CategoryTheory.Subfunctor.equalizer.ι` is the inclusion into $A$, `CategoryTheory.Subfunctor.equalizer.fork` is the fork of $f$ and $g$, and `CategoryTheory.Subfunctor.equalizer.forkIsLimit` says that this fork is an equalizer in the sense of Chapter 4. The lemma `CategoryTheory.Subfunctor.range_le_equalizer_iff` gives the universal property in terms of ranges.

#### The subpresheaf generated by a section

For a presheaf $F : C^{\mathrm{op}} \to \mathbf{Type}$ and a section $x \in F(X)$, the subpresheaf generated by $x$ is the set of the restrictions $F(f)(x)$ of $x$ along the maps $f$. It is `CategoryTheory.Subfunctor.ofSection x`. The lemma `CategoryTheory.Subfunctor.mem_ofSection_obj` says that $x$ is in it, and `CategoryTheory.Subfunctor.ofSection_le_iff` says that it is the smallest subpresheaf that contains $x$.

**Proposition.** The subpresheaf generated by $x \in F(X)$ is the range of the natural transformation $\mathrm{yoneda}(X) \to F$ that corresponds to $x$ by the Yoneda lemma.

*Proof.* The natural transformation of Chapter 3 sends a morphism $f : Y \to X$ to $F(f^{\mathrm{op}})(x)$. So its range at $Y$ is the set of the restrictions of $x$ along the maps into $X$, which is the subpresheaf generated by $x$. $\square$

The statement is `CategoryTheory.Subfunctor.ofSection_eq_range`, and `CategoryTheory.Subfunctor.range_eq_ofSection` is the form for a given map out of `yoneda.obj X`. The image of `ofSection x` under a map $f$ is `ofSection (f.app _ x)`, by `CategoryTheory.Subfunctor.ofSection_image`.

A subpresheaf $G$ is *generated by* a family of sections $x_i \in F(X_i)$ if it is the supremum of the subpresheaves `ofSection (x i)`. The predicate is `CategoryTheory.Subfunctor.IsGeneratedBy`, and the class `CategoryTheory.Subfunctor.IsFinite` says that $G$ is generated by a finite family. The data `CategoryTheory.Subfunctor.IsFinite.Index`, `CategoryTheory.Subfunctor.IsFinite.X` and `CategoryTheory.Subfunctor.IsFinite.x` is a chosen finite family. The image of a finite subpresheaf is finite, by `CategoryTheory.Subfunctor.image_isFinite`. A presheaf is *finite* if its top subpresheaf is, `CategoryTheory.PresheafIsFinite`. A representable presheaf `yoneda.obj X` is finite, because it is generated by the identity of $X$, by `CategoryTheory.yoneda_obj_isGeneratedBy`, and a quotient of a finite presheaf is finite, by `CategoryTheory.presheafIsFinite_of_epi`.

A subpresheaf $G$ of $F$ and a section $s \in F(U)$ give a sieve on $U$: the morphisms $f : V \to U$ such that the restriction of $s$ along $f$ is in $G$. This is `CategoryTheory.Subfunctor.sieveOfSection`. The restrictions of $s$ form a compatible family of elements of $G$ on this sieve, `CategoryTheory.Subfunctor.familyOfElementsOfSection`, by `CategoryTheory.Subfunctor.family_of_elements_compatible`. The sheafification of a subpresheaf in Volume 25 rests on this sieve.

#### Subfunctors and subobjects

**Theorem.** The category of subfunctors of $F$ is equivalent to $\mathrm{Mono}(F)$, and the order of subfunctors of $F$ is isomorphic to the order of subobjects of $F$ in the functor category.

*Proof.* Send a subfunctor $G$ to its inclusion, a monomorphism into $F$. Send a monomorphism $m : F' \to F$ to its range. The range of the inclusion of $G$ is $G$, by `CategoryTheory.Subfunctor.range_ι`. A monomorphism $m$ is isomorphic over $F$ to the inclusion of its range, by the map `toRange m`, which is an isomorphism since $m$ is a monomorphism. So the two functors are inverse up to isomorphism. The order statement follows by the passage to the quotient of Section 1. $\square$

The equivalence is `CategoryTheory.Subfunctor.equivalenceMonoOver F`, and the order isomorphism is `CategoryTheory.Subfunctor.orderIsoSubobject F`. The lemmas `CategoryTheory.Subfunctor.range_subobjectMk_ι` and `CategoryTheory.Subfunctor.subobjectMk_range_arrow` are the two round trips. With this result, a statement about subobjects of a presheaf becomes a statement about families of sets.

#### Functors of submonoids

The same idea applies to functors with values in monoids. For `M : C ⥤ MonCat`, the structure `CategoryTheory.SubmonoidFunctor M` is a family of submonoids `obj U` of `M.obj U`, stable under the maps `M.map i`. It is a complete lattice, by `CategoryTheory.SubmonoidFunctor.instCompleteLattice`, and it gives a functor `CategoryTheory.SubmonoidFunctor.toFunctor` with an inclusion `CategoryTheory.SubmonoidFunctor.ι`, which is a monomorphism. Its underlying subfunctor of the functor to types is `CategoryTheory.SubmonoidFunctor.toSubfunctor`. The operations `CategoryTheory.SubmonoidFunctor.image` and `CategoryTheory.SubmonoidFunctor.comap` are the image and the preimage under a natural transformation, and `CategoryTheory.SubmonoidFunctor.lift` factors a map through a functor of submonoids.

#### Common errors

1. `CategoryTheory.Subfunctor F` is for a covariant functor `F : C ⥤ Type w`. For a presheaf, $F$ has the type `Cᵒᵖ ⥤ Type w`, and the argument of `G.obj` is an object of $C^{\mathrm{op}}$, so the set over $X$ is `G.obj (op X)`.
2. The objects of `G.toFunctor.obj U` are elements of a subtype. Use the coercion to `F.obj U`, or `G.ι.app U`, to get back to $F$.
3. `CategoryTheory.Subfunctor.ofSection` and `CategoryTheory.Subfunctor.IsFinite` need a presheaf, not a covariant functor, because the generated subpresheaf uses the restriction maps.

### Exercises

1. (A) Show that the subfunctors of the constant functor with value a set $S$, on a category with one object and only the identity, are the subsets of $S$.
2. (A) Prove that the preimage of $\top$ under each natural transformation is $\top$.
3. (B) Prove that `ofSection x ≤ ofSection y` if $x$ is a restriction of $y$.
4. (B) Show that the sieves on $X$ are the subpresheaves of `yoneda.obj X`.
5. (B) Prove that the range of a composite $p \gg q$ is the image of the range of $p$ under $q$.
6. (C) Prove that a finite colimit of finite presheaves is finite.

### Reference

<?reference?>
