---
title: Categories and examples
kind: theory
modules:
  - Mathlib.Combinatorics.Quiver.Basic
  - Mathlib.CategoryTheory.Category.Basic
  - Mathlib.CategoryTheory.Category.Preorder
  - Mathlib.CategoryTheory.SingleObj
  - Mathlib.CategoryTheory.Discrete.Basic
  - Mathlib.CategoryTheory.Opposites
  - Mathlib.CategoryTheory.Products.Basic
  - Mathlib.CategoryTheory.Types.Basic
  - Mathlib.Order.Category.Preord
  - Mathlib.Order.Category.PartOrd
  - Mathlib.CategoryTheory.Category.Init
  - Mathlib.CategoryTheory.CodiscreteCategory
  - Mathlib.CategoryTheory.ConnectedComponents
explains:
  E3: [CategoryTheory.Category, CategoryTheory.CategoryStruct, Preorder.smallCategory, CategoryTheory.SingleObj, CategoryTheory.Category.opposite, CategoryTheory.SmallCategory, CategoryTheory.Discrete]
  E2: [Quiver, Quiver.IsThin, CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, CategoryTheory.LargeCategory, CategoryTheory.homOfLE, CategoryTheory.leOfHom, CategoryTheory.SingleObj.comp_as_mul, CategoryTheory.discreteCategory, CategoryTheory.op_comp, CategoryTheory.prod', CategoryTheory.types, CategoryTheory.types_comp, TypeCat.Hom, Preord, PartOrd]
  E1: auto
lower:
  CategoryTheory.homOfLE: "turns x ≤ y into a morphism of Preorder.smallCategory"
  CategoryTheory.leOfHom: "turns a morphism of Preorder.smallCategory into x ≤ y"
families: []
requires: [V04.C01, V05.C01, V05.C02, V06.C01, V07.C01, V13.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Categories and examples

### Overview

Groups come with homomorphisms, rings with ring homomorphisms, modules with linear maps, and topological spaces with continuous maps. In each case the maps compose, the composition is associative, and each object has an identity map. A category keeps only these facts. It forgets what the objects are made of and records how the maps compose.

This section states the axioms and gives the first examples. Some are small: a preorder is a category with at most one morphism between two objects, and a monoid is a category with one object. The section also builds opposite and product categories.

Mathlib writes composition in diagram order. The composite `f ≫ g` means "first `f`, then `g`". It is the textbook $g \circ f$.

### Definitions

**Definition (Category).** A *category* $C$ consists of:

1. a class $\mathrm{Ob}(C)$ of *objects*;
2. for each pair of objects $X, Y$, a set $\mathrm{Hom}(X, Y)$ of *morphisms* from $X$ to $Y$;
3. for each object $X$, an *identity* $1_X \in \mathrm{Hom}(X, X)$;
4. for each triple $X, Y, Z$, a *composition* $\mathrm{Hom}(X, Y) \times \mathrm{Hom}(Y, Z) \to \mathrm{Hom}(X, Z)$, written $(f, g) \mapsto g \circ f$.

These data satisfy two axioms. The *unit laws* say $1_Y \circ f = f$ and $f \circ 1_X = f$ for each $f : X \to Y$. The *associative law* says $h \circ (g \circ f) = (h \circ g) \circ f$ for all composable $f, g, h$.

A morphism $f \in \mathrm{Hom}(X, Y)$ is written $f : X \to Y$. Its *source* is $X$ and its *target* is $Y$. Two morphisms compose only when the target of the first is the source of the second.

::: mathlib
`CategoryTheory.CategoryStruct` · `Mathlib.CategoryTheory.Category.Basic`

A `Quiver V` gives a type `X ⟶ Y` of arrows for each pair of vertices, with no composition. The class `CategoryStruct obj` extends `Quiver obj` with the fields `id` and `comp`, written `𝟙 X` and `f ≫ g`. It has no axioms.

<?decl CategoryTheory.CategoryStruct?>
:::

::: mathlib
`CategoryTheory.Category` · `Mathlib.CategoryTheory.Category.Basic`

`Category.{v, u} C` extends `CategoryStruct` with the axioms `id_comp : 𝟙 X ≫ f = f`, `comp_id : f ≫ 𝟙 Y = f` and `assoc : (f ≫ g) ≫ h = f ≫ (g ≫ h)`. The objects live in `Type u` and each `X ⟶ Y` in `Type v`. Each axiom has the default proof `by cat_disch`.

<?decl CategoryTheory.Category?>
:::

**Definition (Small category).** A category $C$ is *small* when its objects form a set and its morphisms form a set. It is *locally small* when each $\mathrm{Hom}(X, Y)$ is a set. A category whose objects form a proper class is *large*.

Some constructions need a set of objects. The natural transformations between two functors $C \to D$ form a set when $C$ is small and $D$ is locally small (Chapter 2). A limit is taken over a diagram whose shape is a small category (Chapter 4). A small category is locally small, and a subcategory of a small category is small. The opposite of a small category is small, since it has the same objects and morphisms. The category of all sets is locally small but not small, by the proposition below.

::: mathlib
`CategoryTheory.SmallCategory` · `Mathlib.CategoryTheory.Category.Basic`

Mathlib has universes in place of sets and classes. For `C : Type u`, the abbreviation `SmallCategory C` is `Category.{u} C`: the morphisms live in the universe of the objects. Its partner `LargeCategory C`, for `C : Type (u+1)`, is `Category.{u} C`, so the objects live one universe higher. This is stricter than the textbook notion. The function `uliftCategory` can lift the objects to the universe of the morphisms.

<?decl CategoryTheory.SmallCategory?>
:::

**Definition (Thin category).** A category is *thin* when each $\mathrm{Hom}(X, Y)$ has at most one element. In a thin category each diagram of morphisms commutes, since two parallel morphisms are equal. Mathlib states this as `Quiver.IsThin C`, which asks that each type `X ⟶ Y` be a subsingleton.

**Definition (Discrete category).** Let $S$ be a set. The *discrete category* $\mathrm{Disc}(S)$ has the elements of $S$ as objects. The set $\mathrm{Hom}(x, y)$ is the one-point set $\{1_x\}$ when $x = y$, and it is empty when $x \ne y$. The composition is $1_x \circ 1_x = 1_x$.

A discrete category is a set seen as a category: it has no morphisms except the identities. Discrete categories are the shapes of products and coproducts (Chapter 4). The only composable pairs are the pairs $(1_x, 1_x)$, so the unit laws and the associative law reduce to $1_x = 1_x$. It is small, since its morphisms are in bijection with $S$.

::: mathlib
`CategoryTheory.Discrete` · `Mathlib.CategoryTheory.Discrete.Basic`

`Discrete α` is a structure with one field `as : α`. It is a new type with the terms of `α`, and `discreteEquiv` is the bijection. The instance `discreteCategory α` makes it a `SmallCategory`, and a morphism `X ⟶ Y` is a term of the structure `Discrete.Hom X.as Y.as`, which holds a proof of `X.as = Y.as`. The structure is needed because Mathlib does not allow morphisms in `Prop`.

<?decl CategoryTheory.Discrete?>
:::

### Theorems and proofs

**Proposition (General associativity).** Let $f_1, \ldots, f_n$ be morphisms with the target of $f_i$ equal to the source of $f_{i+1}$. All ways to put brackets in the composite $f_n \circ \cdots \circ f_1$ give the same morphism.

*Proof.* Use induction on $n$; for $n \le 2$ there is one bracketing. Let $R_n = f_n \circ (f_{n-1} \circ (\cdots \circ f_1))$. A bracketing is $B \circ A$, with $A$ a bracketing of $f_k, \ldots, f_1$ and $B$ one of $f_n, \ldots, f_{k+1}$, for some $1 \le k < n$. By induction, $A$ and $B$ are equal to their right normal forms. If $B$ is the single morphism $f_n$, then $B \circ A = f_n \circ R_{n-1} = R_n$. Otherwise $B = f_n \circ B'$, with $B'$ the right normal form of $f_{n-1}, \ldots, f_{k+1}$. The associative law gives $B \circ A = (f_n \circ B') \circ A = f_n \circ (B' \circ A)$. The bracketing $B' \circ A$ has $n - 1$ factors, so it equals $R_{n-1}$ by induction. So $B \circ A = f_n \circ R_{n-1} = R_n$. $\square$

The simp lemma `Category.assoc` moves brackets to the right, as in this proof.

**Proposition (Preorders are thin categories).** Let $(P, \le)$ be a preorder. Define a category with object set $P$, with $\mathrm{Hom}(a, b)$ a one-point set if $a \le b$ and the empty set otherwise. This is a thin category. Conversely, a thin category $C$ gives a preorder on its objects, with $a \le b$ when $\mathrm{Hom}(a, b)$ is not empty.

*Proof.* Reflexivity of $\le$ gives the identities, and transitivity gives the composition. The axioms are equalities between morphisms in sets with at most one element, so they hold. Conversely, the identity $1_a$ shows $a \le a$, and the composite of $a \to b$ and $b \to c$ shows $a \le c$. $\square$

The two constructions are inverse up to the names of the morphisms, so a thin category is a preorder (Volume 4, Chapter 1).

::: mathlib
`Preorder.smallCategory` · `Mathlib.CategoryTheory.Category.Preorder`

Each preorder is a small category with `U ⟶ V` equal to `ULift (PLift (U ≤ V))`. The functions `homOfLE` and `leOfHom` go between `x ≤ y` and `x ⟶ y`. The instance has priority 100, so a more specific instance wins.

<?decl Preorder.smallCategory?>
:::

**Proposition (Morphisms of a discrete category).** Let $S$ be a set. Then:

1. each morphism of $\mathrm{Disc}(S)$ is an identity;
2. each morphism of $\mathrm{Disc}(S)$ has an inverse;
3. the category $\mathrm{Disc}(S)$ is thin, and its preorder is the equality relation on $S$;
4. the opposite category $\mathrm{Disc}(S)^{\mathrm{op}}$ is $\mathrm{Disc}(S)$.

*Proof.* (1) Let $f : x \to y$. Then $\mathrm{Hom}(x, y)$ is not empty, so $x = y$ by the definition. The set $\mathrm{Hom}(x, x)$ is $\{1_x\}$, so $f = 1_x$. (2) By (1) a morphism is some $1_x$, and $1_x \circ 1_x = 1_x$, so $1_x$ is its own inverse. (3) Each $\mathrm{Hom}(x, y)$ has zero or one element, so the category is thin. Its preorder has $x \le y$ when $\mathrm{Hom}(x, y)$ is not empty, and this holds exactly when $x = y$. (4) The two categories have the same objects. The set $\mathrm{Hom}_{\mathrm{op}}(x, y)$ is $\mathrm{Hom}(y, x)$, which is $\{1_x\}$ when $x = y$ and empty otherwise. So it is equal to $\mathrm{Hom}(x, y)$. In both categories the only composite is $1_x \circ 1_x = 1_x$. $\square$

Part 2 says that $\mathrm{Disc}(S)$ is a groupoid in the sense of Section 2. In Mathlib, `Discrete.hom_eq` says that two parallel morphisms are equal, and `Discrete.eqToHom` builds a morphism $X \to Y$ from a proof of `X.as = Y.as`. Part 4 is `Discrete.opposite`, an equivalence `(Discrete α)ᵒᵖ ≌ Discrete α` in the sense of Chapter 2.

**Proposition (The category of sets is not small).** The objects of $\mathbf{Set}$ do not form a set. Each $\mathrm{Hom}(X, Y)$ in $\mathbf{Set}$ is a set, so $\mathbf{Set}$ is locally small.

*Proof.* Assume that the class $V$ of all sets is a set. By the axiom of separation, $R = \{x \in V : x \notin x\}$ is a set, so $R \in V$. If $R \in R$, then $R \notin R$ by the definition of $R$. If $R \notin R$, then $R \in R$, because $R \in V$. Both cases are impossible, so $V$ is not a set. This is the paradox of Russell, from set theory (Volume 31), outside the subject of this volume. For the second claim, a function $X \to Y$ is a subset of $X \times Y$, so $\mathrm{Hom}(X, Y)$ is a subset of the power set of $X \times Y$, and it is a set. $\square$

In Mathlib the instance `types` puts the objects of `Type u` in `Type (u+1)` and the morphisms in `Type u`, so it is a `LargeCategory`.

**Proposition (Monoids are one-object categories).** Let $M$ be a monoid. Define a category $BM$ with one object $\star$, with $\mathrm{Hom}(\star, \star) = M$, with $1_\star = 1$ and with $g \circ f = gf$. This is a category. Conversely, if $C$ is a category with one object $\star$, then $\mathrm{Hom}(\star, \star)$ is a monoid under composition.

*Proof.* The unit laws of $BM$ are $1 f = f = f 1$, and the associative law is $(hg)f = h(gf)$. Conversely, the axioms of the category are the axioms of a monoid with product $g \circ f$ and unit $1_\star$. $\square$

A group gives a one-object category in which each morphism has an inverse (Volume 5, Chapter 1).

::: mathlib
`CategoryTheory.SingleObj` · `Mathlib.CategoryTheory.SingleObj`

`SingleObj M` has one object, `SingleObj.star M`, and `star M ⟶ star M` is `M`. The lemma `SingleObj.comp_as_mul` says `f ≫ g = g * f`: the factors flip, to match the textbook $g \circ f = gf$.

<?decl CategoryTheory.SingleObj?>
:::

**Definition (Opposite category).** The *opposite* $C^{\mathrm{op}}$ of a category $C$ has the same objects. Its morphisms are $\mathrm{Hom}_{C^{\mathrm{op}}}(X, Y) = \mathrm{Hom}_C(Y, X)$, and its composition is $g \circ_{\mathrm{op}} f = f \circ g$.

The unit laws and the associative law of $C^{\mathrm{op}}$ are those of $C$ read backwards, so $C^{\mathrm{op}}$ is a category, and $(C^{\mathrm{op}})^{\mathrm{op}} = C$. Each statement about all categories thus has a *dual* statement, with all arrows reversed, and the dual statement holds too.

::: mathlib
`CategoryTheory.Category.opposite` · `Mathlib.CategoryTheory.Opposites`

The objects of `Cᵒᵖ` form the type `Opposite C` of Volume 1, with `op` and `unop`. A morphism `X ⟶ Y` in `Cᵒᵖ` is a morphism `unop Y ⟶ unop X` in `C`, and `f.op` is the image of `f`. The lemma `op_comp` says `(f ≫ g).op = g.op ≫ f.op`. Since `Cᵒᵖ` is a new type, an object of `C` is never taken for an object of `Cᵒᵖ`.

<?decl CategoryTheory.Category.opposite?>
:::

**Definition (Product category).** The *product* $C \times D$ of two categories has the pairs $(X, Y)$ as objects. A morphism $(X, Y) \to (X', Y')$ is a pair $(f, g)$ with $f : X \to X'$ in $C$ and $g : Y \to Y'$ in $D$. Identities and composition are taken in each factor.

The axioms hold in each component. In Mathlib the instance is `CategoryTheory.prod'`.

### Examples

**Example (Types and sets).** The category $\mathbf{Set}$ has sets as objects and functions as morphisms, with the usual composition. In Mathlib the instance `types` gives `Category.{u} (Type u)`. A morphism `X ⟶ Y` is a term of the structure `TypeCat.Hom X Y`, which wraps a function. The function is `ConcreteCategory.hom f`, and `TypeCat.ofHom g` turns a function into a morphism. The lemma `types_comp` says that the function of `f ≫ g` is that of `g` composed with that of `f`.

**Example (Concrete categories of algebra and topology).** The category $\mathbf{Grp}$ of groups has group homomorphisms as morphisms. The categories $\mathbf{Ring}$ of rings, $\mathbf{Mod}_R$ of modules over a ring $R$ and $\mathbf{Top}$ of topological spaces have ring homomorphisms, linear maps and continuous maps. Composites of such maps are maps of the same kind (Volume 5, Chapter 2; Volume 6, Chapter 1; Volume 7, Chapter 1; Volume 13, Chapter 1), and the axioms hold for the underlying functions.

::: mathlib
`GrpCat` · `Mathlib.Algebra.Category.Grp.Basic`

An object of `GrpCat` bundles a type `carrier` with a group instance, and `GrpCat.of G` builds one. A morphism wraps a homomorphism `G →* H`. `RingCat`, `ModuleCat R` and `TopCat` follow the same pattern.

<?decl GrpCat?>
:::

**Example (Preorders and partial orders as a category).** The preorders with monotone maps form a category $\mathbf{Preord}$, and the partial orders a category $\mathbf{PartOrd}$. A preorder is thus both one object of $\mathbf{Preord}$ and a category. Chapter 2 shows that the morphisms at the first level are the functors at the second.

::: mathlib
`Preord` · `Mathlib.Order.Category.Preord`

An object of `Preord` is built with `Preord.of α`, and a morphism wraps an order homomorphism `α →o β`. `PartOrd` is the same for partial orders.

<?decl Preord?>
:::

**Example (Small discrete categories).** The category $\mathrm{Disc}(\varnothing)$ has no objects and no morphisms. In Mathlib it is `Discrete PEmpty`, the empty category of Section 7. The category $\mathrm{Disc}(\{\star\})$ has one object and one morphism. It is the category $BM$ of the trivial monoid $M = \{1\}$, and in Mathlib it is `Discrete PUnit`. The category $\mathrm{Disc}(\{0, 1\})$ has two objects and two morphisms, $1_0$ and $1_1$. The preorder $0 \le 1$ gives a thin category with the same objects and a third morphism $0 \to 1$, so a thin category need not be discrete.

**Example (Small categories).** The preorder $(\mathbb{N}, \le)$ is a small category: its objects form the set $\mathbb{N}$, and its morphisms form the set $\{(m, n) : m \le n\}$. In Mathlib, `Preorder.smallCategory ℕ` is a `SmallCategory ℕ`, since `ℕ : Type`. The category $B\mathbb{Z}$ of the multiplicative monoid $\mathbb{Z}$ has one object and the morphism set $\mathbb{Z}$, so it is small. In Mathlib, `SingleObj.category M` is a `Category.{u, 0}` for `M : Type u`, because `SingleObj M` is a type in `Type`. So it is a `SmallCategory` only for `M : Type`.

**Counterexample (A large category with small hom sets).** The category $\mathbf{Grp}$ is locally small, because a homomorphism $G \to H$ is a function. It is not small. Each one-point set $\{x\}$ carries a group structure, so a set of all groups would give the set of all $x$, and the proposition above shows that this set does not exist.

**Counterexample (A failure of associativity).** Take one object $\star$ and the morphisms $\mathbb{Z}$, with $g \circ f = g - f$ and $1_\star = 0$. Then $f \circ 0 = f$, but $0 \circ f = -f$, and $(h - g) - f \ne h - (g - f)$ in general. So the data fail both the unit laws and the associative law.

### The library around it

The file `Mathlib.CategoryTheory.Category.Basic` has the classes, the notation and the cancellation lemmas. The notation `𝟙` and `≫` is scoped, so a file needs `open CategoryTheory`. A category on a type is a class, found by instance search. The type synonyms `Discrete`, `SingleObj` and `Opposite` give a type one fixed category structure, so two structures on one type never compete. The definition `uliftCategory` moves a category to a higher universe.

Common errors:

- `f ≫ g` is "first `f`, then `g`". The textbook $g \circ f$ is `f ≫ g`, and in `SingleObj M` it is `g * f`.
- `Category.{v, u} C` has the level of morphisms first. A wrong order gives universe errors.
- A morphism in `Type u` is a term of `TypeCat.Hom X Y`, not a function. Use `ConcreteCategory.hom f` or the coercion, and `TypeCat.ofHom` back.
- In a preorder, `x ⟶ y` is not the proposition `x ≤ y`. Use `homOfLE` and `leOfHom`.

A functor from `Discrete I` to $C$ is a family of objects: `Discrete.functor F` turns `F : I → C` into a functor, and `Discrete.natTrans` does the same for families of morphisms (Chapter 2).

The module `Mathlib.CategoryTheory.Category.Init` only declares the options `mathlib.tactic.category.grind`, `mathlib.tactic.category.log_aesop` and `mathlib.tactic.category.log_grind`, which control the automation that fills the proof fields of a category.

The *codiscrete* category `Codiscrete A` on a type $A$ has exactly one morphism between any two objects, `Codiscrete.uniqueHom`, so all its objects are isomorphic, `Codiscrete.iso`. It is dual to the discrete category: a functor into `Codiscrete A` is the same as a function on objects, `Codiscrete.equivFunctorToCodiscrete`, and `Codiscrete.adj` says that the functor `Cat.objects` that takes the type of objects is left adjoint to `Codiscrete.functorToCat`. The adjunction itself is the subject of Chapter 5.

The module `Mathlib.CategoryTheory.ConnectedComponents` defines `ConnectedComponents J`, the quotient of the objects of $J$ by the relation generated by the existence of a morphism. Each component `j.Component` is a connected full subcategory, `instIsConnectedComponent`, and `decomposedEquiv` says that $J$ is equivalent to the disjoint union `Decomposed J` of its components. Functors from $J$ to a discrete category are the same as functions on the components, `ConnectedComponents.typeToCatHomEquiv`, and a functor $J \to K$ induces `Functor.mapConnectedComponents`.

### Exercises

1. (A) Show that the composite $f_4 \circ f_3 \circ f_2 \circ f_1$ has five bracketings, and check by hand with the associative law that the five composites are equal.
2. (A) Let $C$ be a category with one object $\star$ in which each morphism has an inverse. Show that $\mathrm{Hom}(\star, \star)$ is a group. Hint: the inverse of a morphism is unique, by the argument for inverses in a monoid.
3. (A) Show that a thin category $C$ in which $a \to b$ and $b \to a$ imply $a = b$ gives a partial order on its objects.
4. (B) Show that $(C \times D)^{\mathrm{op}}$ and $C^{\mathrm{op}} \times D^{\mathrm{op}}$ have the same objects, the same morphisms and the same composition.
5. (B) Let $M$ be a monoid. Define the *opposite monoid* $M^{\mathrm{op}}$ with the product $a \cdot_{\mathrm{op}} b = ba$. Show that $(BM)^{\mathrm{op}}$ is the category $B(M^{\mathrm{op}})$.
6. (B) Let $C$ be the category with natural numbers as objects and $n \times m$ real matrices as morphisms $m \to n$. Check the unit laws and the associative law. Which objects $n$ have a morphism $0 \to n$, and how many?
7. (C) Let $S$ be a set of morphisms in a category $C$. Show that there is a smallest subcategory of $C$ that contains $S$, and describe its morphisms as composites of elements of $S$ and identities. Hint: use general associativity.
8. (A) Show that $\mathrm{Disc}(S) \times \mathrm{Disc}(T)$ is the discrete category $\mathrm{Disc}(S \times T)$, and that the product of two small categories is small.
9. (B) Show that a category is discrete if and only if each $\mathrm{Hom}(X, Y)$ has at most one element and is empty when $X \ne Y$. Mathlib calls this condition `IsDiscrete C`.
10. (B) Show that the category of finite sets with functions is not small, though each of its hom sets is finite. Hint: use one-point sets, as in the counterexample about $\mathbf{Grp}$.

### Notes and history

Eilenberg and Mac Lane defined categories, functors and natural transformations in "General theory of natural equivalences" (1945). Their aim was to make precise the word "natural" in algebraic topology. Categories were at first a language for functors. Grothendieck's Tohoku paper (1957) made categories a working tool in homological algebra. The argument that the sets do not form a set is the paradox of Russell. The standard texts are Mac Lane, *Categories for the Working Mathematician* (1971), and Riehl, *Category Theory in Context* (2016).

### Reference

<?reference?>
