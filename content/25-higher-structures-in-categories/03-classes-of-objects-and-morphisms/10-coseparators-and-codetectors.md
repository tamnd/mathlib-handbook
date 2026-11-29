---
title: Coseparators and codetectors
kind: theory
modules:
  - Mathlib.CategoryTheory.Generator.Basic
explains:
  E3: []
  E2: [CategoryTheory.ObjectProperty.IsCoseparating, CategoryTheory.ObjectProperty.IsCodetecting, CategoryTheory.IsCodetector, CategoryTheory.HasSeparator, CategoryTheory.HasCoseparator, CategoryTheory.HasDetector, CategoryTheory.HasCodetector]
  E1: auto
lower:
  CategoryTheory.ObjectProperty.IsCoseparating: "a dual definition; its properties follow from the separating case of Section 2 in the opposite category"
  CategoryTheory.ObjectProperty.IsCodetecting: "a dual definition; its properties follow from the detecting case of Section 2 in the opposite category"
  CategoryTheory.IsCodetector: "the single-object case of a codetecting property, with short proofs of its first properties"
  CategoryTheory.HasSeparator: "an existence class that only packages an object with a property of Section 2"
  CategoryTheory.HasCoseparator: "an existence class that only packages an object with the coseparator property"
  CategoryTheory.HasDetector: "an existence class that only packages an object with a property of Section 2"
  CategoryTheory.HasCodetector: "an existence class that only packages an object with the codetector property"
families: []
requires: [V05, V07, V24.C01, V24.C02, V24.C03, V24.C04, V24.C08, V25.C01, V25.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Coseparators and codetectors

### Overview

Section 2 of this chapter defines separators and detectors. A separator $G$ tests morphisms by the maps that go into their source: two morphisms $f, g : X \to Y$ are equal when $f \circ h = g \circ h$ for each $h : G \to X$. This section studies the dual notion. A coseparator $G$ tests morphisms by the maps that leave their target: $f = g$ when $h \circ f = h \circ g$ for each $h : Y \to G$.

The two notions are not symmetric in practice. In the category of sets, the one-point set is a separator, but it is not a coseparator. The two-point set is a coseparator. In the category of abelian groups, $\mathbb{Z}$ is a separator and $\mathbb{Q}/\mathbb{Z}$ is a coseparator. Separators make each object a quotient of a coproduct of copies of $G$. Coseparators make each object a subobject of a product of copies of $G$. The special adjoint functor theorem uses coseparators, and an abelian category with enough injectives and a separator has an injective coseparator.

The section defines coseparating and codetecting properties, the single-object forms and the four classes that say that a category has a separator, a coseparator, a detector or a codetector. It proves the link with the functor $\mathrm{Hom}(-, G)$, the relation between coseparating and codetecting, the criterion by products and the criterion in preadditive categories.

In the text $g \circ f$ is the textbook composite, and Mathlib writes `f ≫ g`. The category $C^{\mathrm{op}}$ is the opposite category of Volume 24, Chapter 1.

### Definitions

**Definition (Coseparating and codetecting).** Let $P$ be a property of objects of a category $C$.

1. $P$ is *coseparating* if, for all $f, g : X \to Y$ with $h \circ f = h \circ g$ for each $h : Y \to G$ with $P(G)$, $f = g$.
2. $P$ is *codetecting* if a morphism $f : X \to Y$ is an isomorphism when, for each $G$ with $P(G)$, each $h : X \to G$ factors as $h = h' \circ f$ for a unique $h' : Y \to G$.

An object $G$ is a *coseparator* if the property "is $G$" is coseparating, and a *codetector* if this property is codetecting.

The first properties come directly from the definition. If $P$ is coseparating and each object with $P$ also has $Q$, then $Q$ is coseparating, since $Q$ gives more test maps. The same holds for codetecting properties: a larger property gives more conditions in the hypothesis, so fewer morphisms satisfy it. If $F : C \to D$ is an equivalence and $P$ is coseparating in $C$, then the property of the objects $F(G)$ with $P(G)$ is coseparating in $D$, since $F$ is faithful and each map $Y \to F(G)$ in $D$ corresponds to a map into $G$ in $C$.

::: mathlib
`CategoryTheory.ObjectProperty.IsCoseparating` · `Mathlib.CategoryTheory.Generator.Basic`

`P.IsCoseparating` is the statement `∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ (G : C) (_ : P G) (h : Y ⟶ G), f ≫ h = g ≫ h) → f = g`. The codetecting form `P.IsCodetecting` asks `∃! h' : Y ⟶ G, f ≫ h' = h` for each `h : X ⟶ G` and concludes `IsIso f`. The single-object forms `IsCoseparator G` and `IsCodetector G` apply these to `.singleton G`.

<?decl CategoryTheory.ObjectProperty.IsCoseparating?>
:::

**Definition (Categories with a separator).** A category $C$ *has a separator* if some object of $C$ is a separator. In the same way, $C$ *has a coseparator*, *has a detector* or *has a codetector* if some object has the corresponding property.

These conditions do not fix the object. Mathlib chooses one with the axiom of choice, as an object `coseparator C` with the proof `isCoseparator_coseparator`.

::: mathlib
`CategoryTheory.HasCoseparator` · `Mathlib.CategoryTheory.Generator.Basic`

`HasCoseparator C` is a class with the one field `hasCoseparator : ∃ G : C, IsCoseparator G`. The classes `HasSeparator C`, `HasDetector C` and `HasCodetector C` have the same form.

<?decl CategoryTheory.HasCoseparator?>
:::

### Theorems and proofs

**Proposition (Duality).** Let $P$ be a property of objects of $C$, and let $P^{\mathrm{op}}$ be the property of objects of $C^{\mathrm{op}}$ that holds at $G$ exactly when $P(G)$ holds in $C$.

1. $P^{\mathrm{op}}$ is separating in $C^{\mathrm{op}}$ if and only if $P$ is coseparating in $C$.
2. $P^{\mathrm{op}}$ is detecting in $C^{\mathrm{op}}$ if and only if $P$ is codetecting in $C$.
3. $C^{\mathrm{op}}$ has a separator if and only if $C$ has a coseparator, and $C^{\mathrm{op}}$ has a detector if and only if $C$ has a codetector.

*Proof.* A morphism $f : X \to Y$ of $C$ is a morphism $Y \to X$ of $C^{\mathrm{op}}$, and the composite $h \circ f$ in $C$ is the composite $f \circ h$ in $C^{\mathrm{op}}$. So a map $h : Y \to G$ in $C$ is a map $G \to Y$ in $C^{\mathrm{op}}$, and the condition $h \circ f = h \circ g$ in $C$ is the condition $f \circ h = g \circ h$ in $C^{\mathrm{op}}$. This turns the definition of a coseparating property of $C$ word for word into the definition of a separating property of $C^{\mathrm{op}}$, which gives 1. In the same way, the factorization $h = h' \circ f$ in $C$ is the factorization $h = f \circ h'$ in $C^{\mathrm{op}}$, and $f$ is an isomorphism in $C$ exactly when it is an isomorphism in $C^{\mathrm{op}}$. This gives 2. Part 3 is parts 1 and 2 for the property "is $G$". $\square$

**Theorem (Coseparators and the contravariant Hom functor).** An object $G$ is a coseparator if and only if the functor $\mathrm{Hom}(-, G) : C^{\mathrm{op}} \to \mathrm{Set}$ is faithful. It is a codetector if and only if $\mathrm{Hom}(-, G)$ reflects isomorphisms.

*Proof.* For $f : X \to Y$, the map $\mathrm{Hom}(f, G) : \mathrm{Hom}(Y, G) \to \mathrm{Hom}(X, G)$ sends $h$ to $h \circ f$. Two morphisms $f, g : X \to Y$ have the same image under the functor exactly when $h \circ f = h \circ g$ for each $h : Y \to G$. So the functor is faithful exactly when $G$ is a coseparator.

A map of sets is a bijection exactly when each element of the target has a unique preimage. For $\mathrm{Hom}(f, G)$, this says that each $h : X \to G$ is $h' \circ f$ for a unique $h' : Y \to G$. The functor reflects isomorphisms when $f$ is an isomorphism each time $\mathrm{Hom}(f, G)$ is a bijection. This is the definition of a codetector, since $f$ is an isomorphism in $C^{\mathrm{op}}$ exactly when it is one in $C$. $\square$

**Theorem (Codetecting and coseparating).** Let $P$ be a property of objects of $C$.

1. If $C$ has coequalizers and $P$ is codetecting, then $P$ is coseparating.
2. If $C$ is balanced and $P$ is coseparating, then $P$ is codetecting.

*Proof.* (1) Let $f, g : X \to Y$ with $h \circ f = h \circ g$ for each $h : Y \to G$ with $P(G)$. Let $q : Y \to Q$ be the coequalizer of $f$ and $g$. By the universal property, each such $h$ factors as $h = h' \circ q$. The factorization is unique, since a coequalizer is an epimorphism. Since $P$ is codetecting, $q$ is an isomorphism. From $q \circ f = q \circ g$ and the inverse of $q$, $f = g$.

(2) Let $f : X \to Y$ have the unique factorization property of the definition. First, $f$ is epi. Let $a, b : Y \to Z$ with $a \circ f = b \circ f$. For $k : Z \to G$ with $P(G)$, both $k \circ a$ and $k \circ b$ are maps $h'$ with $h' \circ f = k \circ a \circ f$. By uniqueness, $k \circ a = k \circ b$. Since $P$ is coseparating, $a = b$. Next, $f$ is mono. Let $c, d : W \to X$ with $f \circ c = f \circ d$. For $k : X \to G$ with $P(G)$, write $k = k' \circ f$. Then $k \circ c = k' \circ f \circ c = k' \circ f \circ d = k \circ d$. Since $P$ is coseparating, $c = d$. In a balanced category a morphism that is mono and epi is an isomorphism, so $f$ is an isomorphism. $\square$

Abelian categories are balanced and have coequalizers, so in an abelian category the coseparating and the codetecting properties are the same.

**Corollary (The four existence classes).** Let $C$ be a category.

1. If $C$ has equalizers and a detector, then $C$ has a separator.
2. If $C$ is balanced and has a separator, then $C$ has a detector.
3. If $C$ has coequalizers and a codetector, then $C$ has a coseparator.
4. If $C$ is balanced and has a coseparator, then $C$ has a codetector.

*Proof.* Parts 1 and 2 are the theorem on separating and detecting properties of Section 2, applied to the property "is $G$". Parts 3 and 4 are the theorem above, applied to the same property. In each case the same object $G$ works. $\square$

**Theorem (Coseparators and products).** Let $G$ be an object of $C$ such that, for each object $A$, the product $G^{\mathrm{Hom}(A, G)} = \prod_{h : A \to G} G$ exists. Let $e_A : A \to G^{\mathrm{Hom}(A, G)}$ be the morphism whose component at $h$ is $h$. Then $G$ is a coseparator if and only if each $e_A$ is a monomorphism.

*Proof.* Let $\pi_h$ be the projection of the product to the factor of $h$, so $\pi_h \circ e_A = h$. Suppose $G$ is a coseparator, and let $u, v : Z \to A$ with $e_A \circ u = e_A \circ v$. For each $h : A \to G$, $h \circ u = \pi_h \circ e_A \circ u = \pi_h \circ e_A \circ v = h \circ v$. Since $G$ is a coseparator, $u = v$. So $e_A$ is mono.

Conversely, suppose each $e_A$ is mono, and let $f, g : X \to Y$ with $h \circ f = h \circ g$ for each $h : Y \to G$. Then $\pi_h \circ e_Y \circ f = \pi_h \circ e_Y \circ g$ for each $h$. By the universal property of the product, $e_Y \circ f = e_Y \circ g$. Since $e_Y$ is mono, $f = g$. $\square$

So in a category with products, $G$ is a coseparator if and only if each object is a subobject of a product of copies of $G$. This is the dual of the result of Section 2 that a separator makes each object a quotient of a coproduct of copies of $G$.

**Theorem (Coseparators in preadditive categories).** In a preadditive category, $G$ is a coseparator if and only if, for each $f : X \to Y$ with $h \circ f = 0$ for each $h : Y \to G$, $f = 0$.

*Proof.* If $G$ is a coseparator and $h \circ f = 0 = h \circ 0$ for each $h$, then $f = 0$ by the definition. Conversely, suppose the condition holds, and let $h \circ f = h \circ g$ for each $h : Y \to G$. Composition is bilinear, so $h \circ (f - g) = h \circ f - h \circ g = 0$ for each $h$. By the condition, $f - g = 0$, so $f = g$. $\square$

**Proposition (The empty property).** Let $\bot$ be the property that holds at no object.

1. $\bot$ is coseparating if and only if $C$ is thin, that is, any two parallel morphisms are equal.
2. $\bot$ is codetecting if and only if $C$ is a groupoid, that is, each morphism is an isomorphism.

*Proof.* For $\bot$, the hypothesis in each definition is about the objects with $\bot$, so it is always true. Thus $\bot$ is coseparating exactly when $f = g$ for all parallel $f$ and $g$, which is 1. And $\bot$ is codetecting exactly when each morphism is an isomorphism, which is 2. $\square$

### Examples

**Example (Sets).** In the category of sets, let $2 = \{0, 1\}$. Then $2$ is a coseparator. Let $f, g : X \to Y$ with $f \neq g$, and choose $x$ with $f(x) \neq g(x)$. Let $h : Y \to 2$ send $f(x)$ to $1$ and the other elements to $0$. Then $h(f(x)) = 1$ and $h(g(x)) = 0$, so $h \circ f \neq h \circ g$. In the category of sets, a map that is mono and epi is a bijection, so the category is balanced. By the theorem on codetecting and coseparating, $2$ is also a codetector.

The one-point set $1$ is a separator of sets but not a coseparator. Each set $Y$ has exactly one map $Y \to 1$, so the hypothesis $h \circ f = h \circ g$ is always true. The two maps $2 \to 2$ given by $1_2$ and the constant map at $0$ are different, so the condition fails.

**Example (Vector spaces and abelian groups).** Let $k$ be a field. In the category of vector spaces over $k$, the space $k$ is a coseparator. By the preadditive theorem, it is enough to show: if $f : V \to W$ is a nonzero linear map, then $h \circ f \neq 0$ for some linear form $h : W \to k$. Choose $v$ with $w = f(v) \neq 0$. Extend $w$ to a basis of $W$, and let $h$ be the linear form that is $1$ on $w$ and $0$ on the other basis vectors. Then $h(f(v)) = 1$. So $e_W$ embeds $W$ into the product $k^{\mathrm{Hom}(W, k)}$.

In the category of abelian groups, the Example of Section 2 shows that $\mathbb{Q}/\mathbb{Z}$ is a coseparator. By the product theorem, each abelian group $A$ is a subgroup of a product of copies of $\mathbb{Q}/\mathbb{Z}$. The group $\mathbb{Q}/\mathbb{Z}$ is divisible, so it is injective by Baer's criterion, and a product of injective groups is injective. So each abelian group is a subgroup of an injective group.

**Counterexample (A coseparator that is not a codetector).** Let $C$ be the category of topological spaces and continuous maps. Let $I$ be the set $\{0, 1\}$ with the indiscrete topology, whose only open sets are $\emptyset$ and $I$. Each function from a space into $I$ is continuous. So $\mathrm{Hom}(Y, I)$ is the set of all functions $Y \to \{0, 1\}$, and the argument of the Example on sets shows that $I$ is a coseparator.

But $I$ is not a codetector. Let $D$ be $\{0, 1\}$ with the discrete topology, and let $f : D \to I$ be the identity function. It is continuous. Each function $h : D \to I$ is continuous, and $h = h \circ f$ with $h$ read as a map $I \to I$. This $h'$ is unique, since $f$ is surjective. So $f$ has the unique factorization property for $G = I$. But $f$ is not an isomorphism: its inverse function $I \to D$ is not continuous, since $\{0\}$ is open in $D$ but not in $I$. The category of topological spaces is not balanced, and $f$ is mono and epi. So the hypothesis "balanced" in part 2 of the theorem on codetecting and coseparating cannot be removed.

**Example (Posets and groups).** A partially ordered set, seen as a category, is thin. By the proposition on the empty property, the empty property is coseparating, so the coseparating condition says nothing in a poset. A group $\Gamma$, seen as a category with one object, is a groupoid. So the empty property is codetecting in it.

### The library around it

The main names of `Generator.Basic` for this section are these:

- `ObjectProperty.isCoseparating_op_iff`: $P^{\mathrm{op}}$ is coseparating in $C^{\mathrm{op}}$ if and only if $P$ is separating in $C$; `ObjectProperty.isCodetecting_op_iff` is the codetecting form.
- `isCoseparator_iff_faithful_yoneda_obj`: $G$ is a coseparator if and only if `yoneda.obj G` is faithful.
- `isCodetector_iff_reflectsIsomorphisms_yoneda_obj`: $G$ is a codetector if and only if `yoneda.obj G` reflects isomorphisms.
- `ObjectProperty.IsCodetecting.isCoseparating` and `ObjectProperty.IsCoseparating.isCodetecting`: the two parts of the theorem on codetecting and coseparating, with `[HasCoequalizers C]` and `[Balanced C]`.
- `HasCodetector.hasCoseparator` and `HasCoseparator.hasCodetector`: parts 3 and 4 of the corollary. Parts 1 and 2 are `HasDetector.hasSeparator` and `HasSeparator.hasDetector`.
- `hasCoseparator_op_iff`, `hasSeparator_op_iff` and `hasCodetector_op_iff`: part 3 of the duality proposition.
- `Preadditive.isCoseparator_iff`: the preadditive criterion, in the module `Generator.Preadditive`.
- `ObjectProperty.isCoseparating_bot_of_isThin` and `ObjectProperty.isCodetecting_bot_of_isGroupoid`: the proposition on the empty property, one direction each.

::: mathlib
`CategoryTheory.isCoseparator_iff_mono` · `Mathlib.CategoryTheory.Generator.Basic`

For `G : C` with `[∀ A : C, HasProduct fun _ : A ⟶ G => G]`, the theorem states `IsCoseparator G ↔ ∀ A : C, Mono (Pi.lift fun f : A ⟶ G => f)`. The morphism `Pi.lift fun f => f` is the map $e_A$ of the product theorem. For a property in place of one object, `ObjectProperty.isCoseparating_iff_mono` uses a product indexed by all maps into objects with $P$.

<?decl CategoryTheory.isCoseparator_iff_mono?>
:::

Two results use coseparators in a larger argument. The theorem `hasInitial_of_isCoseparating` says that a complete, locally small and well-powered category with a small coseparating property has an initial object. It is a step of the special adjoint functor theorem. In an abelian category with limits and enough injectives, `Abelian.has_injective_coseparator` constructs an injective coseparator from a separator, as the Example on abelian groups does by hand. The theorem `HasCoseparator.of_adjunction` moves a coseparator along an adjunction whose left adjoint is faithful.

Common errors of a learner:

- The direction of the test maps. A coseparator receives the test maps, $h : Y \to G$, and they act after $f$. In Mathlib the condition is `f ≫ h = g ≫ h`, with `h` on the right.
- `HasCoseparator C` gives no object. Use `coseparator C` and `isCoseparator_coseparator` to get one.
- The hypotheses `[HasCoequalizers C]` and `[Balanced C]` are classes. The theorem `IsCoseparator.isCodetector` needs `Balanced C`, and the counterexample of this section shows that it fails without it.

### Exercises

1. (A) Show that in a category with a terminal object $1$, the object $1$ is a coseparator if and only if the category is thin.
2. (A) Show that if $G$ is a coseparator and there is a monomorphism $G \to G'$, then $G'$ is a coseparator.
3. (A) Show that in the category of vector spaces over a field $k$, each nonzero space is a coseparator.
4. (B) Let $p$ be a prime. Show that $\mathbb{Z}/p$ is not a coseparator of abelian groups, by a map $f$ with $h \circ f = 0$ for each $h$ into $\mathbb{Z}/p$. Then show that $\mathbb{Q}/\mathbb{Z}$ is not a separator of abelian groups.
5. (B) Show that the family $(G_i)$ is coseparating if the product $\prod_i G_i$ exists and is a coseparator. Show the converse when $C$ has zero morphisms, and give a family of sets for which the converse fails.
6. (B) Let $F : C \to D$ be a functor with a faithful left adjoint $L$, and let $G$ be a coseparator of $C$. Show that $F(G)$ is a coseparator of $D$. *Hint:* a map $Y \to F(G)$ corresponds to a map $L(Y) \to G$.
7. (C) Show that the category of compact Hausdorff spaces has the unit interval $[0, 1]$ as a coseparator. *Hint:* use Urysohn's lemma. Show then that the one-point space is a separator of this category but not a coseparator.
8. (C) Show that the category of groups, not only abelian ones, has no coseparator that is a finite group. *Hint:* for a finite group $G$, find a simple group $S$ of order larger than $|G|$, and look at the maps $S \to G$.

### Notes and history

The names separator and coseparator are the ones of the nLab and of Borceux's *Handbook of categorical algebra*. Many textbooks say generator and cogenerator, as in the phrase "injective cogenerator". The special adjoint functor theorem in Mac Lane's *Categories for the working mathematician* asks for a small coseparating set.

The Mathlib files give each definition and each theorem in a separating form and a coseparating form, and prove most of the coseparating forms from the separating forms by duality, with `ObjectProperty.isSeparating_op_iff` and similar names.

### Reference

<?reference?>
