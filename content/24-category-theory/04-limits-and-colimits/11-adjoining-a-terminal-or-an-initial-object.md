---
title: Adjoining a terminal or an initial object
kind: api
modules:
  - Mathlib.CategoryTheory.WithTerminal.Basic
  - Mathlib.CategoryTheory.WithTerminal.Cone
  - Mathlib.CategoryTheory.WithTerminal.FinCategory
  - Mathlib.CategoryTheory.WithTerminal.Lemmas
explains:
  E2: [CategoryTheory.WithTerminal, CategoryTheory.WithTerminal.starTerminal, CategoryTheory.WithTerminal.lift, CategoryTheory.WithTerminal.liftUnique, CategoryTheory.WithTerminal.equivComma, CategoryTheory.WithTerminal.widePullbackShapeEquiv, CategoryTheory.WithTerminal.opEquiv, CategoryTheory.WithTerminal.coneEquiv, CategoryTheory.WithInitial, CategoryTheory.WithInitial.starInitial]
  E1: auto
families: []
requires: [V24.C01, V24.C02, V24.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Adjoining a terminal or an initial object

### Overview

Each category $C$ embeds in a category $C^{\triangleright}$ with one more object $\star$, which is terminal. The morphisms between old objects are the old ones, each object has exactly one morphism to $\star$, and $\star$ has no morphism to an old object. The dual construction $C^{\triangleleft}$ adds an initial object. In the literature these are the *right cone* and the *left cone* on $C$.

The construction is useful because a functor from $C^{\triangleright}$ to $D$ is the same as a cocone over a functor $C \to D$. So a question about cocones becomes a question about functors from a new index category. The library uses this to compare limits in a slice category $C/X$ with limits in $C$, and to describe the index category of a wide pullback. This section gives the construction, its universal property, and these two uses.

### The library around it

#### The category with a terminal object adjoined

The type `CategoryTheory.WithTerminal C` has two constructors: `CategoryTheory.WithTerminal.of X` for an object $X$ of $C$, and `CategoryTheory.WithTerminal.star`. The morphisms are given by `CategoryTheory.WithTerminal.Hom`:
- from `of X` to `of Y`, the morphisms $X \to Y$ of $C$;
- from any object to `star`, the type `PUnit` with one element;
- from `star` to `of X`, the type `PEmpty` with no element.

The composition `CategoryTheory.WithTerminal.comp` composes in $C$ when the three objects are old, and is the unique map otherwise. The instance is `CategoryTheory.WithTerminal.instCategory`. The inclusion `CategoryTheory.WithTerminal.incl` is full and faithful, by `CategoryTheory.WithTerminal.instFullIncl` and `CategoryTheory.WithTerminal.instFaithfulIncl`.

The object `star` is terminal, by `CategoryTheory.WithTerminal.starTerminal`, because each hom type to it has one element, by `CategoryTheory.WithTerminal.instUniqueHomStar`. The instance `CategoryTheory.WithTerminal.instHasTerminal` follows. Each morphism out of `star` is an isomorphism, by `CategoryTheory.WithTerminal.isIso_of_from_star`, because the only object that `star` maps to is `star`. The bijection `CategoryTheory.WithTerminal.optionEquiv` identifies the objects with `Option C`, and the instances `CategoryTheory.WithTerminal.instFintype` and `CategoryTheory.WithTerminal.instFinCategory` say that the construction keeps a finite category finite.

The type `CategoryTheory.WithInitial C` is the dual, with the initial object `CategoryTheory.WithInitial.star` and the proof `CategoryTheory.WithInitial.starInitial`. Each name of the terminal form has a dual name in the namespace `CategoryTheory.WithInitial`. The equivalence `CategoryTheory.WithTerminal.opEquiv` relates the two: the opposite of $C^{\triangleright}$ is $(C^{\mathrm{op}})^{\triangleleft}$, because reversing the arrows turns the terminal object into an initial one.

#### The universal property

**Theorem.** Let $F : C \to D$ be a functor, $Z$ an object of $D$, and $m_X : F(X) \to Z$ a family of morphisms with $F(f) \gg m_Y = m_X$ for each $f : X \to Y$. There is a functor $\bar F : C^{\triangleright} \to D$ with $\bar F(\star) = Z$, whose restriction to $C$ is $F$, and which sends the morphism $X \to \star$ to $m_X$. It is unique up to a unique isomorphism with these properties.

*Proof.* Define $\bar F$ on old objects and morphisms as $F$, set $\bar F(\star) = Z$, send the morphism $X \to \star$ to $m_X$, and the identity of $\star$ to $\mathrm{id}_Z$. There is no morphism from $\star$ to an old object, so these are all the cases. The functor law for a composite $X \to Y \to \star$ is the equation $F(f) \gg m_Y = m_X$. The other composites either lie in $C$, where $F$ is a functor, or end at $\star$ through the identity. For the uniqueness, a second functor $G$ with $G \circ \mathrm{incl} \cong F$ and $G(\star) \cong Z$, compatible with the maps $m_X$, is isomorphic to $\bar F$ through these isomorphisms. $\square$

The data $(Z, m)$ is a cocone over $F$ with vertex $Z$. The functor is `CategoryTheory.WithTerminal.lift F M hM`, the restriction is `CategoryTheory.WithTerminal.inclLift`, the value at the new object is `CategoryTheory.WithTerminal.liftStar`, and the uniqueness is `CategoryTheory.WithTerminal.liftUnique`. When $Z$ is terminal in $D$, the maps $m_X$ are forced, and `CategoryTheory.WithTerminal.liftToTerminal` needs only $F$, with `CategoryTheory.WithTerminal.liftToTerminalUnique`.

The universal property has a functorial form. A functor $\bar F : C^{\triangleright} \to D$ is the triple of its restriction $F$, its value $Z$, and the natural transformation $F \to \Delta Z$ to the constant functor. These triples are the objects of a comma category of Chapter 5.

| Lean name | Statement |
|---|---|
| `CategoryTheory.WithTerminal.equivComma` | $\mathrm{Fun}(C^{\triangleright}, D) \simeq$ the comma category of the identity of $\mathrm{Fun}(C, D)$ and the constant functor |
| `CategoryTheory.WithTerminal.mkCommaObject` | the triple of a functor out of $C^{\triangleright}$ |
| `CategoryTheory.WithTerminal.ofCommaObject` | the functor of a triple |
| `CategoryTheory.WithTerminal.map` | a functor $C \to C'$ gives a functor $C^{\triangleright} \to C'^{\triangleright}$ |
| `CategoryTheory.WithTerminal.mapId`, `CategoryTheory.WithTerminal.mapComp` | the construction respects identities and composites, up to isomorphism |
| `CategoryTheory.WithTerminal.map₂` | a natural transformation gives one between the maps |
| `CategoryTheory.WithTerminal.pseudofunctor` | the construction is a pseudofunctor from $\mathbf{Cat}$ to $\mathbf{Cat}$ |

#### Wide pullback shapes

The index category of a wide pullback over a type $J$, `CategoryTheory.Limits.WidePullbackShape J`, has one object for each $j \in J$, one more object for the base, and one arrow from each $j$ to the base. This is the discrete category on $J$ with a terminal object adjoined.

**Proposition.** The category `WidePullbackShape J` is equivalent to $\mathrm{Discrete}(J)^{\triangleright}$.

*Proof.* Both categories have the objects $J \sqcup \{\star\}$. In both, the only morphisms are the identities and one morphism from each $j$ to $\star$, because the discrete category has no morphism between distinct objects. Matching the objects gives an isomorphism of categories. $\square$

The statement is `CategoryTheory.WithTerminal.widePullbackShapeEquiv`, and the dual `CategoryTheory.WithInitial.widePushoutShapeEquiv` gives the shape of a wide pushout. The instance `CategoryTheory.WithTerminal.subsingleton_hom` says that $\mathrm{Discrete}(J)^{\triangleright}$ is thin.

#### Limits in a slice category

Let $X$ be an object of $C$ and let $K : J \to C/X$ be a diagram in the slice category of Chapter 5. Each $K(j)$ is a morphism $Y_j \to X$, and these form a cocone over the diagram of the $Y_j$ with vertex $X$. By the universal property, $K$ gives a functor $\tilde K : J^{\triangleright} \to C$ that sends $\star$ to $X$. The functor is `CategoryTheory.WithTerminal.liftFromOver`.

**Theorem.** The cones over $K$ in $C/X$ are equivalent to the cones over $\tilde K$ in $C$. So $K$ has a limit if $\tilde K$ has one, and the limit cones correspond.

*Proof.* A cone over $\tilde K$ with vertex $W$ has a leg $W \to X$ at $\star$ and legs $W \to Y_j$ that are compatible with the maps $Y_j \to X$. The leg at $\star$ makes $W$ an object of $C/X$, and the compatibility says that the other legs are morphisms of $C/X$. Conversely, a cone over $K$ in $C/X$ has a vertex $W \to X$, which gives the leg at $\star$. These maps are inverse, and they act on morphisms of cones in the same way. $\square$

The equivalence is `CategoryTheory.WithTerminal.coneEquiv`, and `CategoryTheory.WithTerminal.isLimitEquiv` matches the limit cones. The lemma `CategoryTheory.Over.hasLimit_of_hasLimit_liftFromOver` and the instance `CategoryTheory.instHasLimitsOfSizeOver` deduce that $C/X$ has all limits of a size when $C$ has them. The dual results for the coslice category $X/C$ use `CategoryTheory.WithInitial.liftFromUnder` and `CategoryTheory.WithInitial.coconeEquiv`.

The module `Mathlib.CategoryTheory.WithTerminal.Lemmas` adds that $C^{\triangleright}$ is cofiltered when $C$ is cofiltered or empty, by `CategoryTheory.WithTerminal.instIsCofilteredOfIsCofilteredOrEmpty`, and the dual for filtered categories.

#### Common errors

1. A morphism from `star` to `of X` has the type `PEmpty`. A proof by cases on a morphism of `CategoryTheory.WithTerminal C` must treat this case as absurd, not omit it.
2. `CategoryTheory.WithTerminal.lift` needs the compatibility `hM`. Without it, the data is not a cocone and there is no functor.
3. The limit of $K$ in $C/X$ is not the limit of the diagram of the $Y_j$ in $C$. It is the limit of the larger diagram $\tilde K$, which also contains $X$. For $J$ discrete, this is a wide pullback over $X$, not a product.

### Exercises

1. (A) Show that $\star$ is not initial in $C^{\triangleright}$ unless $C$ is empty.
2. (A) Describe $\mathbf{1}^{\triangleright}$, where $\mathbf{1}$ is the category with one object, and show that it is the category $\{0 \to 1\}$.
3. (B) Prove that a functor $C^{\triangleright} \to D$ that sends $\star$ to a terminal object is determined, up to isomorphism, by its restriction to $C$.
4. (B) Show that the product of two objects of $C/X$ is their pullback over $X$, with the help of `CategoryTheory.WithTerminal.coneEquiv`.
5. (B) Prove that the opposite of $C^{\triangleright}$ is $(C^{\mathrm{op}})^{\triangleleft}$.
6. (C) Prove that $C^{\triangleright}$ is filtered for each category $C$, and that $C^{\triangleleft}$ is filtered when $C$ is filtered or empty.

### Reference

<?reference?>
