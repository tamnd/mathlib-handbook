---
title: Subobjects
kind: api
modules:
  - Mathlib.CategoryTheory.Subobject.MonoOver
  - Mathlib.CategoryTheory.Subobject.Basic
  - Mathlib.CategoryTheory.Subobject.FactorThru
  - Mathlib.CategoryTheory.Subobject.WellPowered
  - Mathlib.CategoryTheory.Subobject.Types
  - Mathlib.CategoryTheory.Subobject.Comma
  - Mathlib.CategoryTheory.Subobject.HasCardinalLT
  - Mathlib.CategoryTheory.Subobject.Presheaf
explains:
  E2: [CategoryTheory.MonoOver, CategoryTheory.Subobject, CategoryTheory.Subobject.mk, CategoryTheory.Subobject.arrow, CategoryTheory.Subobject.mk_le_mk_of_comm, CategoryTheory.Subobject.pullback, CategoryTheory.Subobject.existsPullbackAdj, CategoryTheory.Subobject.Factors, CategoryTheory.WellPowered, Types.subobjectEquivSet]
  E1: auto
families: []
requires: [V24.C04, V24.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Subobjects

### Overview

A subset of a set $X$ is the image of an injective map into $X$, and two injective maps $A \to X$ and $A' \to X$ give the same subset if and only if they differ by a bijection $A \cong A'$ over $X$. In a general category, the injective maps become the monomorphisms. A *subobject* of $X$ is a monomorphism into $X$, up to isomorphism over $X$. The subobjects of $X$ form a partial order, the analogue of the power set.

The library builds the subobjects in two steps. First it forms the category $\mathrm{Mono}(X)$ of monomorphisms into $X$, a full subcategory of the slice category $C/X$. This category is thin but not skeletal: two isomorphic monomorphisms are different objects. Then it takes the quotient by isomorphism, which gives the partial order $\mathrm{Sub}(X)$. This section gives the two steps, the functors of pullback, image and composition between the subobjects of two objects, the factorization of a morphism through a subobject, and the condition that the subobjects of each object form a small set.

### The library around it

#### Monomorphisms over an object

The type `CategoryTheory.MonoOver X` is the full subcategory of `CategoryTheory.Over X` on the objects whose map to $X$ is a monomorphism. The function `CategoryTheory.MonoOver.mk` builds an object from a monomorphism $f : A \to X$, and `CategoryTheory.MonoOver.arrow` gives the monomorphism back. The functor `CategoryTheory.MonoOver.forget X` is the inclusion into the slice category, fully faithful by `CategoryTheory.MonoOver.fullyFaithfulForget`.

**Proposition.** The category $\mathrm{Mono}(X)$ is thin: between two objects there is at most one morphism.

*Proof.* Let $f : A \to X$ and $g : B \to X$ be monomorphisms, and let $h, h' : A \to B$ be morphisms over $X$, so $h \gg g = f = h' \gg g$. Since $g$ is a monomorphism, $h = h'$. $\square$

The instance is `CategoryTheory.MonoOver.isThin`. The function `CategoryTheory.MonoOver.homMk` builds a morphism from a map $A \to B$ that commutes with the maps to $X$, and `CategoryTheory.MonoOver.isoMk` builds an isomorphism from an isomorphism $A \cong B$ over $X$.

The functors between the categories of monomorphisms are these. Let $f : X \to Y$ be a morphism.

| Lean name | Statement |
|---|---|
| `CategoryTheory.MonoOver.pullback f` | $\mathrm{Mono}(Y) \to \mathrm{Mono}(X)$, by the pullback along $f$, if $C$ has pullbacks |
| `CategoryTheory.MonoOver.map f` | $\mathrm{Mono}(X) \to \mathrm{Mono}(Y)$, by the composite with $f$, if $f$ is a monomorphism |
| `CategoryTheory.MonoOver.exists f` | $\mathrm{Mono}(X) \to \mathrm{Mono}(Y)$, by the image of the composite with $f$, if $C$ has images |
| `CategoryTheory.MonoOver.image` | $C/X \to \mathrm{Mono}(X)$, the image of a map to $X$ |
| `CategoryTheory.MonoOver.imageForgetAdj` | the image functor is left adjoint to the inclusion |
| `CategoryTheory.MonoOver.mapPullbackAdj` | `map f` is left adjoint to `pullback f` |
| `CategoryTheory.MonoOver.existsPullbackAdj` | `exists f` is left adjoint to `pullback f` |

The adjunction `CategoryTheory.MonoOver.imageForgetAdj` says that $\mathrm{Mono}(X)$ is a reflective subcategory of $C/X$, in the sense of Chapter 5, when $C$ has images. The instance `CategoryTheory.MonoOver.hasLimitsOfSize` says that $\mathrm{Mono}(X)$ has the limits that $C$ has, because a limit of monomorphisms over $X$, taken in $C/X$, is again a monomorphism.

#### The partial order of subobjects

The type `CategoryTheory.Subobject X` is the quotient of $\mathrm{Mono}(X)$ by isomorphism. Formally, it is the thin skeleton of Chapter 2. It has a partial order, `CategoryTheory.instPartialOrderSubobject`, with $P \le Q$ if there is a morphism from a representative of $P$ to one of $Q$ over $X$. The function `CategoryTheory.Subobject.mk f` gives the subobject of a monomorphism $f$, and `CategoryTheory.Subobject.mk_surjective` says that each subobject has this form.

A subobject is a class, not an object of $C$. The library chooses a representative. The functor `CategoryTheory.Subobject.underlying` sends a subobject to the source of the chosen monomorphism, and a coercion lets $P$ stand for this object. The monomorphism is `CategoryTheory.Subobject.arrow P`, and `CategoryTheory.Subobject.mk_arrow` says that the class of `P.arrow` is $P$. The isomorphism `CategoryTheory.Subobject.underlyingIso f` compares the representative of `Subobject.mk f` with the source of $f$, and `CategoryTheory.Subobject.underlyingIso_arrow` says that it commutes with the maps to $X$.

**Proposition.** Let $f_1 : A_1 \to X$ and $f_2 : A_2 \to X$ be monomorphisms. Then $\mathrm{mk}(f_1) \le \mathrm{mk}(f_2)$ if and only if $f_1$ factors through $f_2$. And $\mathrm{mk}(f_1) = \mathrm{mk}(f_2)$ if and only if there is an isomorphism $i : A_1 \cong A_2$ with $i \gg f_2 = f_1$.

*Proof.* The order on the quotient is the existence of a morphism in $\mathrm{Mono}(X)$, which is a factorization $g$ with $g \gg f_2 = f_1$. Two objects of a thin category are equal in the quotient when they are isomorphic, and an isomorphism of $\mathrm{Mono}(X)$ is an isomorphism $i : A_1 \cong A_2$ over $X$. Conversely, if $f_1 \le f_2$ and $f_2 \le f_1$, the two factorizations are inverse to each other, because $f_1$ and $f_2$ are monomorphisms. $\square$

The lemmas are `CategoryTheory.Subobject.mk_le_mk_of_comm` and `CategoryTheory.Subobject.mk_eq_mk_of_comm`. In the other direction, `CategoryTheory.Subobject.ofLE` gives the morphism between the representatives when $P \le Q$, and `CategoryTheory.Subobject.ofLE_arrow` says that it commutes with the arrows. The variants `CategoryTheory.Subobject.ofLEMk`, `CategoryTheory.Subobject.ofMkLE` and `CategoryTheory.Subobject.ofMkLEMk` take one or two subobjects of the form `mk f`. The function `CategoryTheory.Subobject.isoOfEq` gives the isomorphism of the representatives of two equal subobjects. The lemma `CategoryTheory.Subobject.skeletal` says that the category of subobjects is skeletal, and `CategoryTheory.Subobject.equivMonoOver` is the equivalence of categories between `Subobject X` and `MonoOver X`.

#### Pullback, image and composition

The functors on $\mathrm{Mono}(X)$ descend to monotone maps of subobjects, with the same names in the namespace `CategoryTheory.Subobject`: `CategoryTheory.Subobject.pullback f`, `CategoryTheory.Subobject.map f` and `CategoryTheory.Subobject.exists f`. The lemma `CategoryTheory.Subobject.pullback_comp` says that the pullback along $f \gg g$ is the pullback along $g$ followed by the pullback along $f$, and `CategoryTheory.Subobject.pullback_id` says that the pullback along the identity is the identity. So the subobjects form a presheaf $C^{\mathrm{op}} \to \mathbf{Set}$, `Subobject.presheaf C`, when $C$ has pullbacks. Section 2 uses this presheaf to state the existence of a subobject classifier.

**Theorem.** Let $C$ have images and pullbacks, and let $f : X \to Y$. For subobjects $P$ of $X$ and $Q$ of $Y$, $\exists_f(P) \le Q$ if and only if $P \le f^*(Q)$.

*Proof.* Let $P$ be represented by $m : A \to X$, and let $Q$ be represented by $n : B \to Y$. The image $\exists_f(P)$ is the image of $m \gg f$. By the universal property of the image, $\exists_f(P) \le Q$ if and only if $m \gg f$ factors through $n$. By the universal property of the pullback, a map $A \to B$ with $m \gg f = k \gg n$ is the same as a map from $A$ to the pullback $f^*(B)$ over $X$, so $m \gg f$ factors through $n$ if and only if $P \le f^*(Q)$. $\square$

The adjunction is `CategoryTheory.Subobject.existsPullbackAdj`, and `CategoryTheory.Subobject.mapPullbackAdj` is the case of a monomorphism $f$. The lemmas `CategoryTheory.Subobject.le_pullback_exists` and `CategoryTheory.Subobject.exists_pullback_le` are the unit and the counit. The square of the pullback is `CategoryTheory.Subobject.isPullback`.

#### Factorization through a subobject

A morphism $g : Z \to X$ *factors through* the subobject $P$ if it factors through its arrow. The predicate is `CategoryTheory.Subobject.Factors P g`, and `CategoryTheory.Subobject.factors_iff` states it through the representative. The morphism `CategoryTheory.Subobject.factorThru P g h` is the factorization, and `CategoryTheory.Subobject.factorThru_arrow` says that its composite with the arrow is $g$. The lemma `CategoryTheory.Subobject.factors_of_le` passes a factorization to a larger subobject, and `CategoryTheory.Subobject.le_of_factors` says that $P \le Q$ if the arrow of $P$ factors through $Q$. In a preadditive category, the morphisms that factor through $P$ form a subgroup, by `CategoryTheory.Subobject.factors_add` and `CategoryTheory.Subobject.factors_zero`.

#### Well-powered categories

The type `Subobject X` lives in the universe of the objects of $C$, so it can be large. A category is *well-powered* if the subobjects of each object form a small set. The class is `CategoryTheory.WellPowered`, and `CategoryTheory.small_subobject` gives the smallness. The lemma `CategoryTheory.essentiallySmall_monoOver_iff_small_subobject` says that this is the same as the essential smallness of $\mathrm{Mono}(X)$, a small category is well-powered by `CategoryTheory.wellPowered_of_smallCategory`, and `CategoryTheory.wellPowered_of_equiv` transports the property along an equivalence. The lemma `CategoryTheory.Subobject.hasCardinalLT_of_mono` says that a monomorphism $X \to Y$ bounds the cardinal of the subobjects of $X$ by that of $Y$.

**Proposition.** In the category of types, the subobjects of $\alpha$ are the subsets of $\alpha$, and the category of types is well-powered.

*Proof.* A monomorphism $f : A \to \alpha$ is an injective function, and its range is a subset of $\alpha$. Two injections have the same range if and only if they differ by a bijection over $\alpha$, and each subset $S$ is the range of the inclusion of the subtype. So $\mathrm{Mono}(\alpha)$ is equivalent to the preorder of subsets, and its quotient is the power set, which is small. $\square$

The equivalence is `Types.monoOverEquivalenceSet`, the order isomorphism is `Types.subobjectEquivSet`, and the instance is `instWellPoweredType`. The module `Mathlib.CategoryTheory.Subobject.Comma` computes the subobjects in a category of structured arrows, `CategoryTheory.StructuredArrow.subobjectEquiv`, and deduces that it is well-powered when $C$ is, by `CategoryTheory.StructuredArrow.wellPowered_structuredArrow`.

#### Common errors

1. A subobject is a class. The object `(P : C)` is a choice of representative, and `(Subobject.mk f : C)` is not the source of $f$, only isomorphic to it through `CategoryTheory.Subobject.underlyingIso`.
2. `CategoryTheory.Subobject.pullback` needs pullbacks in $C$, and `CategoryTheory.Subobject.exists` needs images. Without these instances the functors do not exist.
3. The order is written $P \le Q$, and the morphism $P \to Q$ of the category of subobjects is a proof of this, not a morphism of $C$. The morphism of $C$ is `CategoryTheory.Subobject.ofLE P Q h`.

### Exercises

1. (A) Show that $\mathrm{mk}(\mathrm{id}_X)$ is the largest subobject of $X$.
2. (A) Prove that a split monomorphism $f$ with $\mathrm{mk}(f) = \top$ is an isomorphism.
3. (B) Prove that the pullback along $f$ preserves the order of subobjects.
4. (B) Show that in the category of groups, the subobjects of $G$ are the subgroups of $G$.
5. (B) Let $f$ be a monomorphism. Show that $f^*(\exists_f(P)) = P$ for each subobject $P$ of the source.
6. (C) Prove that the subobjects of a module $M$ in the category of modules over a ring $R$ are in bijection with the submodules of $M$, and deduce that this category is well-powered.

### Reference

<?reference?>
