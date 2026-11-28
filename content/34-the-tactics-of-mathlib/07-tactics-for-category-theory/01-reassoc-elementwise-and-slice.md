---
title: "reassoc, elementwise and slice"
kind: api
modules:
  - Mathlib.Tactic.CategoryTheory.Reassoc
  - Mathlib.Tactic.CategoryTheory.IsoReassoc
  - Mathlib.Tactic.CategoryTheory.Elementwise
  - Mathlib.Tactic.CategoryTheory.Map
  - Mathlib.Tactic.CategoryTheory.ToApp
  - Mathlib.Tactic.CategoryTheory.Slice
  - Mathlib.Tactic.CategoryTheory.CancelIso
  - Mathlib.Tactic.CategoryTheory.CheckCompositions
  - Mathlib.Tactic.CategoryTheory.CategoryStar
explains:
  E2: [Mathlib.Tactic.Reassoc.reassocExpr, Mathlib.Tactic.Reassoc.categorySimp, Mathlib.Tactic.Reassoc.registerReassocExpr, Mathlib.Tactic.Elementwise.elementwiseExpr, Mathlib.Tactic.Elementwise.hom_elementwise, Mathlib.Tactic.CategoryTheory.Map.mapExpr, Mathlib.Tactic.CategoryTheory.ToApp.toAppExpr, Mathlib.Tactic.Slice.evalSlice, Mathlib.Tactic.CategoryTheory.CancelIso.cancelIsoSimproc, Mathlib.Tactic.CheckCompositions.checkCompositions]
  E1: auto
families: []
requires: [V00, V24.C01, V24.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## reassoc, elementwise and slice

### Overview

A proof in category theory is often a computation with composites of morphisms. In Mathlib, `f ≫ g` is the composite "first $f$, then $g$", the morphism $g \circ f$ of the textbooks. The simplifier keeps each composite in one normal form: the brackets go to the right, so $a ≫ b ≫ c$ means $a ≫ (b ≫ c)$, and the identities are removed. This normal form makes a problem. A lemma $F : a ≫ b = g$ cannot rewrite the term $a ≫ (b ≫ c)$, because $a ≫ b$ is not a subterm of it.

The attributes of this section solve this problem and some related problems. Each one takes a lemma $F$, which is an equation of morphisms, and generates a new lemma from it. `@[reassoc]` makes the lemma `F_assoc`, which can rewrite inside a longer composite. `@[elementwise]` makes the lemma `F_apply`, which states the equation on elements in a concrete category. `@[map]` applies a functor to both sides, and `@[to_app]` takes the components of an equation of 2-morphisms in the bicategory of categories. The tactics `slice_lhs` and `slice_rhs` select a part of a composite for a rewrite. The simproc `cancelIso` removes a morphism next to its inverse.

The section proves that each generated lemma is equivalent to the lemma that it comes from, so the attributes add no new facts. They only put a known fact in a form that the simplifier and `rw` can use.

### The library around it

#### The reassociated lemma

The module `Mathlib.Tactic.CategoryTheory.Reassoc` defines the attribute `@[reassoc]`. For a lemma `F` of the form `∀ .., f = g` with `f g : X ⟶ Y`, it adds the lemma `F_assoc` of the form `∀ .. {Z} (h : Y ⟶ Z), f ≫ h = g ≫ h`. Then it simplifies the statement with the axioms of a category: `CategoryTheory.Category.assoc`, `CategoryTheory.Category.comp_id` and `CategoryTheory.Category.id_comp`, and the rules for the identity functor and for a composite of functors. The function `Mathlib.Tactic.Reassoc.categorySimp` is this simplification. For example, if the conclusion of `F` is $a ≫ b = g$, the conclusion of `F_assoc` is $a ≫ b ≫ h = g ≫ h$, with the brackets to the right.

**Theorem.** Let $f, g : X \to Y$ be morphisms in a category. Then $f = g$ if and only if $f ≫ h = g ≫ h$ for each object $Z$ and each morphism $h : Y \to Z$.

*Proof.* If $f = g$, then $f ≫ h = g ≫ h$ for each $h$, because the composite is a function of its two arguments. Conversely, take $Z = Y$ and $h = \mathrm{id}_Y$. Then $f = f ≫ \mathrm{id}_Y = g ≫ \mathrm{id}_Y = g$ by the axiom `CategoryTheory.Category.comp_id`. $\square$

The simplification with `CategoryTheory.Category.assoc` and the identity axioms does not change this, because each of its steps replaces a term by an equal term. So `F_assoc` is equivalent to `F`. It is useful because the simplifier can apply it. With $h := c$, the lemma `F_assoc` rewrites $a ≫ b ≫ c$ to $g ≫ c$. In practice, a lemma of the library usually gets `@[reassoc (attr := simp)]`, which makes both `F` and `F_assoc` simp lemmas. The form `@[simp, reassoc]` makes only `F` a simp lemma.

The function `Mathlib.Tactic.Reassoc.reassocExpr` makes the proof of the new lemma. It tries a list of handlers, and the first one that succeeds gives the proof. Another module can add a handler with `Mathlib.Tactic.Reassoc.registerReassocExpr`. The module `Mathlib.Tactic.CategoryTheory.IsoReassoc` uses this to extend `@[reassoc]` to equations of isomorphisms $f = g$ with $f, g : X ≅ Y$. Then `F_assoc` has the form `f ≪≫ h = g ≪≫ h`, and the simplification uses the rules for isomorphisms, such as `CategoryTheory.Iso.trans_assoc` and `CategoryTheory.Iso.refl_trans`. The term elaborator `reassoc_of% h` makes the same statement from a hypothesis `h` inside a proof, without a new declaration.

#### Elements in a concrete category

The module `Mathlib.Tactic.CategoryTheory.Elementwise` defines `@[elementwise]`. In a concrete category, a morphism $f : X \to Y$ acts as a function on the elements of $X$. For a lemma `F : f = g`, the attribute adds the lemma `F_apply : ∀ x, f x = g x`, and it simplifies each side with the rules for the identity and for a composite. So a composite $f ≫ g$ applied to $x$ becomes $g\,(f\,x)$. The theorem `Mathlib.Tactic.Elementwise.hom_elementwise` gives the first step: from $f = g$ it proves $f\,x = g\,x$ for each $x$. The function `Mathlib.Tactic.Elementwise.elementwiseExpr` builds the full proof. If the category has no instance of `CategoryTheory.ConcreteCategory` in the context, the attribute adds one as a new argument of the lemma.

**Fact.** In a concrete category, `F_apply` is equivalent to `F`.

*Reason.* One direction is `Mathlib.Tactic.Elementwise.hom_elementwise`. For the converse, the forgetful functor of a concrete category is faithful, so two morphisms that agree on each element are equal. This is the theorem `CategoryTheory.ConcreteCategory.hom_ext`. $\square$

The term elaborator `elementwise_of% h` makes the lemma from a hypothesis. The example in the source of the module is the following. In the category of monoids, a hypothesis `w : f ≫ g = h` gives the rewrite `g (f m) = h m`:

```lean
example (M N K : MonCat) (f : M ⟶ N) (g : N ⟶ K) (h : M ⟶ K) (w : f ≫ g = h) (m : M) :
    g (f m) = h m := by rw [elementwise_of% w]
```

#### Functors and components

The module `Mathlib.Tactic.CategoryTheory.Map` defines `@[map]`. For a lemma `H : f = g` with $f, g$ morphisms of $C$, it adds `H_map : ∀ {D} (F : C ⥤ D), F.map f = F.map g`. Then it simplifies with `CategoryTheory.Functor.map_comp` and `CategoryTheory.Functor.map_id`, so the image of a composite becomes a composite of images. The function `Mathlib.Tactic.CategoryTheory.Map.mapExpr` builds the proof, and `map_of% h` is the term form. The new lemma holds because a functor is a function on morphisms, so it sends equal morphisms to equal morphisms.

The module `Mathlib.Tactic.CategoryTheory.ToApp` defines `@[to_app]` for bicategories. For a lemma `F : η = θ` about 2-morphisms in a bicategory, it takes the bicategory to be `CategoryTheory.Cat`, the bicategory of categories, where a 2-morphism is a natural transformation. Then it takes the component at an object $X$ with `CategoryTheory.NatTrans.congr_app` and simplifies. The result `F_app` states that the components of $\eta$ and $\theta$ at $X$ are equal. The function `Mathlib.Tactic.CategoryTheory.ToApp.toAppExpr` builds it, and `to_app_of% h` is the term form.

#### The slice tactic

The module `Mathlib.Tactic.CategoryTheory.Slice` defines the conv tactic `slice a b`. If the focus is a composite of $n$ morphisms $f_1 ≫ \dots ≫ f_n$, then `slice a b` puts the brackets so that the composite $f_a ≫ \dots ≫ f_b$ is a subterm, and it moves the focus there. The tactic `slice_lhs a b => tac` does this on the left side of the goal and runs the conv tactic `tac` on the part. The tactic `slice_rhs a b => tac` does the same on the right side. For the focus $(a ≫ b) ≫ ((c ≫ d) ≫ e)$, the call `slice 2 3` selects $b ≫ c$.

The function `Mathlib.Tactic.Slice.evalSlice` does the work in steps. It rewrites with `CategoryTheory.Category.assoc` until the brackets are all to the right. It moves the focus past the first $a - 1$ morphisms. Then it rewrites with the converse of `CategoryTheory.Category.assoc` until the brackets are all to the left, and it counts these rewrites to know the number of morphisms that remain. It moves the focus to the left part that has $b - a + 1$ morphisms, and it puts the brackets of this part to the right again. The rewrites use only associativity, so the goal does not change up to equality.

#### Inverses and the check of compositions

The module `Mathlib.Tactic.CategoryTheory.CancelIso` defines the simproc `cancelIso`, also named `Mathlib.Tactic.CategoryTheory.CancelIso.cancelIsoSimproc`. It acts on a composite $f ≫ g$. If $f$ has an instance of `CategoryTheory.IsIso` and the normal forms of $f^{-1}$ and $g$ under `push inv` agree, it rewrites $f ≫ g$ to the identity. The theorem `Mathlib.Tactic.CategoryTheory.CancelIso.hom_inv_id_of_eq` is the step: if $f^{-1} = g$, then $f ≫ g = \mathrm{id}$. For the form $f ≫ g ≫ k$, which is the simp normal form, it uses `Mathlib.Tactic.CategoryTheory.CancelIso.hom_inv_id_of_eq_assoc` and rewrites it to $k$. The simproc works best after the simplifier has visited $f$ and $g$.

The module `Mathlib.Tactic.CategoryTheory.CheckCompositions` defines the tactic `check_compositions`. A composite $f ≫ g$ is the term `CategoryTheory.CategoryStruct.comp` with the objects $X$, $Y$, $Z$ as explicit data. After a rewrite, these objects can differ from the source and the target of the types of $f$ and $g$, up to unfolding. The function `Mathlib.Tactic.CheckCompositions.checkCompositions` finds each composite in the goal and compares the objects at the transparency of instances and reducible definitions. It reports each difference. A report is not always an error, but it often explains why `rw` fails and only `erw` works.

The module `Mathlib.Tactic.CategoryTheory.CategoryStar` defines the elaborator `Category* C`. The line `variable (C : Type*) [Category* C]` introduces a category with a new universe level for its morphisms. The new level comes before the levels of `C`, so the order of the universe levels is the usual order of the library.

#### Common errors

1. A lemma with `@[simp, reassoc]` gives a reassociated lemma that is not a simp lemma. For both lemmas in the simp set, use `@[reassoc (attr := simp)]`.
2. `rw [F]` fails on a goal that contains $a ≫ b ≫ c$, because the brackets are to the right. Use `rw [F_assoc]`, or `slice_lhs 1 2 => rw [F]`.
3. `@[elementwise]` on a lemma in a category that is not concrete gives a lemma with an extra argument of `CategoryTheory.ConcreteCategory`. The lemma is correct but `simp` cannot use it until that instance is found.

### Exercises

1. (A) Let `F : f ≫ g = h` with $f : X \to Y$, $g : Y \to Z$ and $h : X \to Z$. Write the statement of `F_assoc`, and show how it rewrites the term $f ≫ g ≫ k$.
2. (A) Give the statement of `F_apply` for the lemma `F` of exercise 1 in a concrete category, and say which side of `F_apply` comes from the composite.
3. (B) For the focus $a ≫ b ≫ c ≫ d ≫ e$, give the part that `slice 2 4` selects, and the brackets of the focus after the tactic.
4. (B) Prove the converse in the theorem of this section with only `CategoryTheory.Category.comp_id`, and explain why the proof needs $Z = Y$.
5. (B) Explain why `cancelIso` needs the special case $f ≫ g ≫ k$, and give the term that it rewrites in the composite $e.\mathrm{hom} ≫ e.\mathrm{inv} ≫ k$ for an isomorphism $e$.
6. (C) Explain why `@[map]` gives a correct lemma for each functor, and why the converse fails: give a functor $F$ and two morphisms $f \ne g$ with $F f = F g$.

### Reference

<?reference?>
