---
title: Profunctors
kind: api
modules:
  - Mathlib.CategoryTheory.Profunctor.Basic
  - Mathlib.CategoryTheory.Profunctor.Comp
  - Mathlib.CategoryTheory.Profunctor.Bicategory
explains:
  E2: [CategoryTheory.Profunctor, CategoryTheory.ProfunctorCore, CategoryTheory.Profunctor.id, CategoryTheory.Profunctor.op, CategoryTheory.Functor.toProfunctor, CategoryTheory.Functor.toProfunctorRev, CategoryTheory.Profunctor.comp, CategoryTheory.Profunctor.leftUnitor, CategoryTheory.Profunctor.associator, CategoryTheory.ProfCat.bicategory]
  E1: auto
families: []
requires: [V24.C02, V24.C03, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Profunctors

### Overview

A functor $F : C \to D$ sends each object of $C$ to one object of $D$. A *profunctor* from $C$ to $D$ sends each object $X$ of $C$ to a presheaf on $D$, that is, to a "generalized object" of $D$ in the sense of Chapter 3. So it is a functor
$$P : C \to \mathrm{Fun}(D^{\mathrm{op}}, \mathbf{Set}),$$
or a functor of two variables $P(X, Y)$, covariant in $X \in C$ and contravariant in $Y \in D$. Profunctors relate to functors as relations relate to maps: a relation $R \subseteq A \times B$ is a map from $A$ to the subsets of $B$.

Each functor gives two profunctors, one in each direction, and the hom functor is the identity profunctor. Profunctors compose by a coend, which is the analogue of the composition of relations. With the natural transformations as 2-morphisms, the categories and the profunctors form a bicategory. This section gives these constructions as the library states them.

### The library around it

#### Profunctors and their constructors

The library defines `CategoryTheory.Profunctor C D` as the type `C ⥤ Dᵒᵖ ⥤ Type w` of functors from $C$ to the presheaves on $D$ with values in `Type w`. So the value of $P$ at $X \in C$ and $Y \in D$ is `(P.obj X).obj (op Y)`, which this section writes $P(X, Y)$. A morphism of profunctors is a natural transformation, and the functor category gives the category of profunctors from $C$ to $D$. The abbreviation `CategoryTheory.Functor.profunctor` reads a functor of the type `C ⥤ Dᵒᵖ ⥤ Type w` as a profunctor.

A profunctor written as a functor into a functor category has two levels of data. The structure `CategoryTheory.ProfunctorCore C D` gives a flat form: the field `CategoryTheory.ProfunctorCore.obj` gives the type $P(X, Y)$, and the field `CategoryTheory.ProfunctorCore.map` gives the action $P(f, g) : P(X, Y) \to P(X', Y')$ of a pair $f : X \to X'$ and $g : Y' \to Y$. The laws are `CategoryTheory.ProfunctorCore.map_id` and `CategoryTheory.ProfunctorCore.map_comp`. The function `CategoryTheory.Profunctor.ofCore` turns the flat form into a profunctor. In the same way, `CategoryTheory.ProfunctorCore.Hom` is a family of maps $P(X, Y) \to Q(X, Y)$ that commute with the actions, and `CategoryTheory.Profunctor.ofHom` turns it into a natural transformation.

#### The identity profunctor and the profunctors of a functor

The identity profunctor of $C$ is the hom functor, $\mathrm{id}_C(X, Y) = \mathrm{Hom}_C(Y, X)$. In the library it is `CategoryTheory.Profunctor.id`, defined as the Yoneda embedding `CategoryTheory.yoneda` of Chapter 3.

A functor $F : C \to D$ gives two profunctors by composition with the hom functor of $D$:
- `CategoryTheory.Functor.toProfunctor F`, from $C$ to $D$, with $F_*(X, Y) = \mathrm{Hom}_D(Y, F X)$;
- `CategoryTheory.Functor.toProfunctorRev F`, from $D$ to $C$, with $F^*(Y, X) = \mathrm{Hom}_D(F X, Y)$.

Both are instances of `CategoryTheory.Profunctor.whiskerLeft₂`, which precomposes a profunctor from $C$ to $D$ with a functor $A \to C$ in the first variable and a functor $B \to D$ in the second. The relation with Section 1 is this: a functor $G : D \to C$ is right adjoint to $F$ if and only if the profunctors $F^*$ and $G_*$ from $D$ to $C$ are naturally isomorphic, because $F^*(Y, X) = \mathrm{Hom}_D(F X, Y)$ and $G_*(Y, X) = \mathrm{Hom}_C(X, G Y)$. The library has the two profunctors but does not state this equivalence.

The opposite `CategoryTheory.Profunctor.op P` is the profunctor from $D^{\mathrm{op}}$ to $C^{\mathrm{op}}$ with $P^{\mathrm{op}}(Y, X) = P(X, Y)$. The function `CategoryTheory.Profunctor.ulift` moves the values to a larger universe, and `CategoryTheory.Profunctor.ulift1` moves them up by one.

#### Composition by a coend

Let $P$ be a profunctor from $C$ to $D$ and $Q$ one from $D$ to $E$. Their composite is
$$(P \circ Q)(X, Z) = \int^{Y \in D} P(X, Y) \times Q(Y, Z).$$
The coend is the quotient of the disjoint union $\coprod_Y P(X, Y) \times Q(Y, Z)$ by the relation that identifies $(P(\mathrm{id}, g)(p), q)$ with $(p, Q(g, \mathrm{id})(q))$ for each $g : Y \to Y'$, $p \in P(X, Y')$ and $q \in Q(Y, Z)$. An element is a pair "$p$ then $q$" through some object $Y$ of $D$, and the relation says that a morphism $g$ in the middle can move from one side to the other. This is the analogue of the composition of relations, where a pair $(a, c)$ is in $R \circ S$ if there is some $b$ with $(a, b) \in R$ and $(b, c) \in S$.

The bifunctor `CategoryTheory.Profunctor.compDiagram P Q X Z` is the functor $D^{\mathrm{op}} \times D \to \mathbf{Type}$, $(Y, Y') \mapsto P(X, Y) \times Q(Y', Z)$, whose coend gives the composite, and `CategoryTheory.Profunctor.compDiagramMap` is its action in the outer variables. The composite `CategoryTheory.Profunctor.univComp` uses a chosen coend construction of the category of types, and `CategoryTheory.Profunctor.comp` is the form in the standard universes. The coend in types is the quotient above, so the elements of `(P.comp Q)` are classes `Quot.mk _ ⟨Y, p, q⟩`.

**Proposition.** The identity profunctor is a unit for the composition: $\mathrm{id}_C \circ P \cong P$ and $P \circ \mathrm{id}_D \cong P$.

*Proof.* Take the left unit. An element of $(\mathrm{id} \circ P)(X, Z)$ is a class of pairs $(f, p)$ with $f : Y \to X$, an element of $\mathrm{id}(X, Y) = \mathrm{Hom}(Y, X)$, and $p \in P(Y, Z)$. Send it to $P(f, \mathrm{id})(p) \in P(X, Z)$. This is well defined, because the relation of the coend moves a morphism from $f$ into $p$, and $P$ is a functor. The inverse sends $x \in P(X, Z)$ to the class of $(\mathrm{id}_X, x)$. One composite is the identity because $P(\mathrm{id}, \mathrm{id})$ is the identity. For the other composite, the pair $(f, p)$ is related to $(\mathrm{id}_X, P(f, \mathrm{id})(p))$ by the relation of the coend applied to $g = f$. This is the coend form of the Yoneda lemma. $\square$

The isomorphisms are `CategoryTheory.Profunctor.leftUnitor` and `CategoryTheory.Profunctor.rightUnitor`. The associator `CategoryTheory.Profunctor.associator` is the isomorphism $(P \circ Q) \circ R \cong P \circ (Q \circ R)$. It sends the class of $((p, q), r)$ to the class of $(p, (q, r))$. The library builds it from the maps `CategoryTheory.Profunctor.associatorHomFun` and `CategoryTheory.Profunctor.associatorInvFun`, and proves that they respect the relations by `CategoryTheory.Profunctor.associatorHomFun_rel` and `CategoryTheory.Profunctor.associatorInvFun_rel`.

#### Whiskering and the bicategory of profunctors

A natural transformation $\alpha : Q \to Q'$ of profunctors gives a natural transformation $P \circ Q \to P \circ Q'$, by $\alpha$ on the second factor. This is `CategoryTheory.Profunctor.whiskerLeft`, and the other side is `CategoryTheory.Profunctor.whiskerRight`. The lemmas `CategoryTheory.Profunctor.whiskerLeft_id`, `CategoryTheory.Profunctor.whiskerLeft_comp`, `CategoryTheory.Profunctor.whisker_assoc` and `CategoryTheory.Profunctor.whisker_exchange` give the laws of whiskering.

**Theorem.** The categories in a fixed universe, with the profunctors as 1-morphisms and their natural transformations as 2-morphisms, form a bicategory.

The type of objects is `CategoryTheory.ProfCat`, a structure that holds a category, built by `CategoryTheory.ProfCat.of`. The instance is `CategoryTheory.ProfCat.bicategory`. The coherence laws of a bicategory are the pentagon `CategoryTheory.Profunctor.pentagon` for the associator and the triangle `CategoryTheory.Profunctor.triangle` for the unitors. Both reduce to equalities of classes in a coend, which hold because the maps move the brackets and change nothing else. The lemmas `CategoryTheory.ProfCat.bicategory_comp`, `CategoryTheory.ProfCat.bicategory_id` and `CategoryTheory.ProfCat.bicategory_associator` say that the operations of the bicategory are the operations of the namespace `CategoryTheory.Profunctor`.

#### Common errors

1. A profunctor from $C$ to $D$ is covariant in $C$ and contravariant in $D$. Some books use the other convention, with $P : D^{\mathrm{op}} \times C \to \mathbf{Set}$ written as a profunctor from $D$ to $C$. Check the order of the variables before a result is transported.
2. `CategoryTheory.Profunctor.comp` needs both profunctors in the same universe `max u w`, where `u` is the universe of the objects of the middle category. Use `CategoryTheory.Profunctor.ulift` first when the universes differ.
3. The composite is associative only up to the isomorphism `CategoryTheory.Profunctor.associator`. The profunctors $(P \circ Q) \circ R$ and $P \circ (Q \circ R)$ are not equal.

### Exercises

1. (A) Show that `CategoryTheory.Functor.toProfunctor` of the identity functor of $C$ is isomorphic to `CategoryTheory.Profunctor.id`.
2. (A) Describe a profunctor between two discrete categories on sets $A$ and $B$ with values in $\{\emptyset, \{*\}\}$, and show that it is a relation $R \subseteq A \times B$.
3. (B) Prove that for functors $F : C \to D$ and $G : D \to E$, the composite of the profunctors of $F$ and $G$ is isomorphic to the profunctor of $G \circ F$.
4. (B) Show that if $F$ is left adjoint to $G$, then $F^*$ and $G_*$ are isomorphic profunctors.
5. (B) Prove the right unit law $P \circ \mathrm{id}_D \cong P$ in the same way as the left unit law.
6. (C) Show that a profunctor from $C$ to $D$ is the same as a functor from $D^{\mathrm{op}}$ to the category of copresheaves on $C$, and describe the composite of two profunctors in these terms.

### Reference

<?reference?>
