---
title: Groupoids, free groupoids and subgroupoids
kind: api
modules:
  - Mathlib.CategoryTheory.Groupoid.Basic
  - Mathlib.CategoryTheory.Groupoid.Discrete
  - Mathlib.CategoryTheory.Groupoid.VertexGroup
  - Mathlib.CategoryTheory.Groupoid.Grpd.Basic
  - Mathlib.CategoryTheory.Groupoid.FreeGroupoid
  - Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
  - Mathlib.CategoryTheory.Groupoid.Subgroupoid
  - Mathlib.CategoryTheory.Core
explains:
  E2: [CategoryTheory.Groupoid.vertexGroup, CategoryTheory.Groupoid.vertexGroupIsomOfMap, CategoryTheory.Grpd.freeForgetAdjunction, CategoryTheory.FreeGroupoid.lift_unique, Quiver.FreeGroupoid.lift_unique, CategoryTheory.Subgroupoid.ker_isNormal, CategoryTheory.Subgroupoid.IsNormal.vertexSubgroup, CategoryTheory.Core.functorToCore, CategoryTheory.Subgroupoid, CategoryTheory.Subgroupoid.IsNormal, CategoryTheory.Subgroupoid.comap, CategoryTheory.Subgroupoid.map, CategoryTheory.Subgroupoid.vertexSubgroup, Quiver.FreeGroupoid.instGroupoid, Quiver.FreeGroupoid.lift_spec, CategoryTheory.FreeGroupoid.lift, CategoryTheory.FreeGroupoid.lift_spec, CategoryTheory.Grpd.free]
  E1: auto
lower:
  CategoryTheory.Subgroupoid: "the groupoid form of Subgroup; its theory in Mathlib is the lattice of subgroupoids and the constructions comap, map and vertexSubgroup, which reduce to the group case at one object"
  CategoryTheory.Subgroupoid.IsNormal: "the groupoid form of Subgroup.Normal; its results are Subgroupoid.ker_isNormal and Subgroupoid.IsNormal.vertexSubgroup, which this section states"
  CategoryTheory.Subgroupoid.comap: "the preimage of a subgroupoid by a functor, the groupoid form of Subgroup.comap and the right adjoint of Subgroupoid.map"
  CategoryTheory.Subgroupoid.map: "the image of a subgroupoid by a functor injective on objects, the groupoid form of Subgroup.map and left adjoint to Subgroupoid.comap by Subgroupoid.galoisConnection_map_comap"
  CategoryTheory.Subgroupoid.vertexSubgroup: "the loops of a subgroupoid at one object as a subgroup of Groupoid.vertexGroup, a construction of the API of Subgroupoid"
  Quiver.FreeGroupoid.lift_unique: "the uniqueness part of the universal property of the free groupoid, proved by the induction principle Quiver.FreeGroupoid.hom_rec"
  CategoryTheory.FreeGroupoid.lift_unique: "the uniqueness part of the universal property of FreeGroupoid C, which passes from Quiver.FreeGroupoid.lift_unique to the quotient"
  CategoryTheory.Grpd.freeForgetAdjunction: "the universal property of the free groupoid, FreeGroupoid.lift with FreeGroupoid.lift_spec and FreeGroupoid.lift_unique, in the language of adjunctions"
  Quiver.FreeGroupoid.instGroupoid: "the groupoid structure on the quotient of paths, where the inverse of a path is its reverse"
  Quiver.FreeGroupoid.lift_spec: "the existence part of the universal property of the free groupoid, the companion of Quiver.FreeGroupoid.lift_unique"
  CategoryTheory.FreeGroupoid.lift: "the extension of a functor into a groupoid to FreeGroupoid C, built from Quiver.FreeGroupoid.lift on the quotient"
  CategoryTheory.FreeGroupoid.lift_spec: "the existence part of the universal property of FreeGroupoid C, the companion of FreeGroupoid.lift_unique"
  CategoryTheory.Grpd.free: "the left adjoint in Grpd.freeForgetAdjunction, which sends a category C to FreeGroupoid C and a functor to FreeGroupoid.map"
families: []
requires: [V24.C01, V05.C02, V05.C05, V05.C10]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Groupoids, free groupoids and subgroupoids

### Overview

A groupoid is a category in which each morphism is an isomorphism. Chapter 1 gives the class `Groupoid` and its first properties. A group is a groupoid with one object, and the fundamental groupoid of a space is a groupoid with one object for each point. So a groupoid is a group with many base points, and much of group theory has a form for groupoids: the group of loops at a point, subgroups and normal subgroups, kernels of homomorphisms and free objects.

This section describes the modules of the library that develop this theory. They give the vertex group at an object, the category `Grpd` of groupoids, the free groupoid on a quiver and on a category, the lattice of subgroupoids, and the core of a category, which is the largest groupoid inside it. The functors of Section 1 are the homomorphisms of groupoids, so the section needs that section.

### The library around it

#### Vertex groups and small facts

Let $G$ be a groupoid and $c$ an object. The loops $c \to c$ form a group under composition, the *vertex group* or isotropy group at $c$. The instance `Groupoid.vertexGroup` gives `c ⟶ c` this group structure. The product is composition in diagram order, as `Groupoid.vertexGroup_mul` says: $x \cdot y$ is `x ≫ y`. The unit is the identity, by `Groupoid.vertexGroup_one`, and the inverse is the groupoid inverse `Groupoid.inv`. The library defines the instance by hand, not through `Aut`, so the order of the product agrees with the order of `≫`.

A morphism $f : c \to d$ of a groupoid moves loops at $c$ to loops at $d$ by conjugation: $\gamma \mapsto f^{-1} \gamma f$ in diagram order. This is the group isomorphism `Groupoid.vertexGroupIsomOfMap f : (c ⟶ c) ≃* (d ⟶ d)`. Its proof is short: conjugation by $f$ respects composition because $f f^{-1}$ is the identity, and conjugation by $f^{-1}$ is its inverse. A path of morphisms gives the same kind of isomorphism, `Groupoid.vertexGroupIsomOfPath`. So the vertex groups of two objects in the same connected component are isomorphic, as the fundamental groups of two points in a path connected space are isomorphic. A functor $\varphi$ of groupoids gives a group homomorphism `Functor.mapVertexGroup φ c` from the loops at $c$ to the loops at $\varphi(c)$.

The module `Mathlib.CategoryTheory.Groupoid.Basic` has two facts. `Groupoid.isThin_iff` says that a groupoid is thin (at most one morphism between two objects) if and only if each vertex group is trivial. `Groupoid.IsTotallyDisconnected` says that each morphism is a loop, so the groupoid is a disjoint union of groups. The module `Mathlib.CategoryTheory.Groupoid.Discrete` gives the instance `instGroupoidDiscrete`: a discrete category is a groupoid, since its only morphisms are identities.

#### The category of groupoids

The type `Grpd` is the category of small groupoids, with functors as morphisms. It is built in the same way as the category `Cat` of Chapter 1, and `Grpd.of C` gives the object for a type `C` with a `Groupoid` instance. The lemmas `Grpd.id_eq_id` and `Grpd.comp_eq_comp` say that the identity and the composition are those of functors. The functor `Grpd.forgetToCat` forgets that a groupoid is a groupoid. It is full and faithful, because a functor between groupoids is only a functor between the categories. The functor `Grpd.objects` takes a groupoid to its type of objects.

The category `Grpd` has all small products, by the instance `Grpd.has_pi`. The product of a family $(G_j)$ is the product category $\prod_j G_j$, and `Grpd.piIsoPi` identifies it with the categorical product `∏ᶜ f`. The limit fan is `Grpd.piLimitFan`, with its universal property `Grpd.piLimitFanIsLimit`.

**Corollary (Free groupoid adjunction).** The free groupoid functor from small categories to small groupoids is left adjoint to the forgetful functor.

*Proof.* By the universal property below, the functors from the free groupoid on $C$ to a groupoid $G$ correspond to the functors from $C$ to $G$, by composition with $C \to F(C)$. This bijection is natural in $C$ and $G$, since it is a composition. Chapter 5 shows that such a natural bijection is an adjunction. $\square$

The functor `Grpd.free : Cat ⥤ Grpd` sends a category to its free groupoid, and `Grpd.freeForgetAdjunction` says that it is left adjoint to `Grpd.forgetToCat`. The instance `Grpd.instReflectiveCatForgetToCat` records that `Grpd` is a reflective subcategory of `Cat`.

#### The free groupoid on a quiver

Let $V$ be a quiver: a type of vertices with a type of arrows between each pair. The free groupoid `Quiver.FreeGroupoid V` has the vertices of $V$ as objects. Its morphisms are classes of paths of arrows and formal reverses of arrows, up to the cancellation of an arrow with its reverse. The construction has three steps:

1. `Quiver.Symmetrify V` adds a reverse for each arrow.
2. `Paths` makes the free category of paths on the symmetrified quiver.
3. The quotient by the relation `Quiver.FreeGroupoid.redStep` makes $a a^{-1}$ and $a^{-1} a$ equal to identities.

The lemma `Quiver.FreeGroupoid.of_eq` records this definition. The inclusion of the arrows is the prefunctor `Quiver.FreeGroupoid.of V`, and the instance `Quiver.FreeGroupoid.instGroupoid` gives the groupoid structure. The universal property has the usual three parts:

| Lean name | Statement |
|---|---|
| `Quiver.FreeGroupoid.lift` | a prefunctor $\varphi : V \to G$ into a groupoid extends to a functor on the free groupoid |
| `Quiver.FreeGroupoid.lift_spec` | the extension restricts to $\varphi$ on the arrows |
| `Quiver.FreeGroupoid.lift_unique` | an extension that restricts to $\varphi$ is equal to `lift φ` |
| `Quiver.freeGroupoidFunctor` | a prefunctor of quivers induces a functor of free groupoids |
| `Quiver.freeGroupoidFunctor_comp` | this is compatible with composition |

**Proposition (Universal property of the free groupoid).** Let $V$ be a quiver, $G$ a groupoid and $\varphi : V \to G$ a prefunctor. There is a unique functor $\bar\varphi$ from the free groupoid $F(V)$ to $G$ whose restriction to the arrows of $V$ is $\varphi$. The same holds for a category $C$ and a functor $\varphi : C \to G$, with the free groupoid $F(C)$ and the functor $C \to F(C)$.

*Proof.* Send a path of arrows and reverses to the composite of the images, with $\varphi(a)^{-1}$ for the reverse of $a$. This map sends $a a^{-1}$ and $a^{-1} a$ to identities, so it is defined on the quotient, and it is a functor, since it sends the concatenation of paths to the composite. Uniqueness is the induction below. For a category $C$, apply this to the underlying prefunctor of $\varphi$: since $\varphi$ is a functor, the extension identifies the images of $f \gg g$ and of $f$ then $g$, and of identities, so it passes to the quotient that defines $F(C)$. Uniqueness passes to the quotient too. $\square$

The proof of uniqueness is an induction on morphisms. The principle `Quiver.FreeGroupoid.hom_rec` says that a property of morphisms holds for each morphism when it holds for the images of the arrows, is closed under inverses and composition, and holds for identities. A functor out of a groupoid preserves inverses, so two functors that agree on the arrows agree on each morphism. The free group on a set $S$ is the vertex group of the free groupoid on the quiver with one vertex and one loop for each element of $S$.

#### The free groupoid on a category

A category $C$ has a free groupoid too, and the module `Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory` builds it as a quotient of the free groupoid on the underlying quiver of $C$. The relation `FreeGroupoid.homRel C` identifies the image of a composite $f \gg g$ with the composite of the images, and the image of an identity with the identity. The type `FreeGroupoid C` carries the instance `instGroupoidFreeGroupoid`, and `FreeGroupoid.of C : C ⥤ FreeGroupoid C` is the canonical functor.

| Lean name | Statement |
|---|---|
| `FreeGroupoid.lift` | a functor $C \to G$ into a groupoid extends to the free groupoid |
| `FreeGroupoid.lift_spec` | `of C ⋙ lift φ = φ` |
| `FreeGroupoid.lift_unique` | an extension of $\varphi$ is equal to `lift φ` |
| `FreeGroupoid.lift_unique'` | two functors that agree after `of C` are equal |
| `FreeGroupoid.functorEquiv` | functors from `FreeGroupoid C` to $D$ correspond to functors from $C$ to $D$ when $D$ is a groupoid |
| `FreeGroupoid.liftNatIso` | an isomorphism after `of C` lifts to an isomorphism of functors |
| `FreeGroupoid.map` | a functor $C \to D$ induces a functor of free groupoids |

The lemmas `FreeGroupoid.map_id` and `FreeGroupoid.map_comp` say that `map` is functorial, with the isomorphisms `FreeGroupoid.mapId` and `FreeGroupoid.mapComp`. The instance `FreeGroupoid.instIsLocalizationOfTopMorphismProperty` says that `of C` is the localization of $C$ at all morphisms. Volume 25 treats localization. In that language the free groupoid inverts each morphism of $C$ and does nothing else.

#### Subgroupoids

A subgroupoid $S$ of a groupoid $G$ is a set `S.arrows c d` of morphisms for each pair of objects, closed under composition (`Subgroupoid.mul`) and inverses (`Subgroupoid.inv`). It need not contain the identities of all objects. The set `S.objs` is the set of objects $c$ with a morphism of $S$ at $c$, and `Subgroupoid.id_mem_of_nonempty_isotropy` says that $S$ then contains the identity of $c$. The functor `S.hom` embeds the groupoid of $S$ into $G$ and is faithful, by `Subgroupoid.hom.faithful`.

**Definition (Subgroupoid).** Let $G$ be a groupoid. A *subgroupoid* $S$ of $G$ is a set $S(c, d)$ of morphisms $c \to d$ for each pair of objects $c, d$, such that $f \in S(c, d)$ implies $f^{-1} \in S(d, c)$, and such that $f \in S(c, d)$ and $g \in S(d, e)$ imply $g \circ f \in S(c, e)$. It is the analogue of a subgroup for a group with many base points. A subgroup of a group $H$ is exactly a subgroupoid of the one object groupoid of $H$ that is not empty.

**Definition (Vertex subgroup).** Let $c$ be an object with $S(c, c) \neq \emptyset$. Then $S(c, c)$ is a subgroup of the vertex group of $G$ at $c$, the *vertex subgroup* of $S$ at $c$. *Proof.* The set is closed under composition and inverses by the definition. For $f \in S(c, c)$ it contains $f^{-1} \circ f = 1_c$. $\square$

**Definition (Normal subgroupoid).** A subgroupoid $S$ is *normal* when it contains $1_c$ for each object $c$, and when $p \circ \gamma \circ p^{-1} \in S(d, d)$ for each morphism $p : c \to d$ of $G$ and each loop $\gamma \in S(c, c)$. For a group this is the definition of a normal subgroup. The kernel of a functor is the main example, and its vertex subgroups are the kernels of the induced maps of vertex groups.

**Definition (Preimage and image).** Let $\varphi : G \to H$ be a functor of groupoids. For a subgroupoid $T$ of $H$, the *preimage* $\varphi^{-1}(T)$ has the morphisms $f : c \to d$ with $\varphi(f) \in T(\varphi c, \varphi d)$. It is a subgroupoid, because $\varphi$ preserves composition and inverses. When $\varphi$ is injective on objects, the *image* $\varphi(S)$ of a subgroupoid $S$ of $G$ has the morphisms $\varphi(f)$ for $f \in S$. The hypothesis is needed: if $\varphi(b) = \varphi(b')$ with $b \neq b'$, then $\varphi(f)$ and $\varphi(g)$ for $f : a \to b$ and $g : b' \to e$ in $S$ are composable in $H$, but their composite need not be the image of a morphism of $S$.

::: mathlib
`CategoryTheory.Subgroupoid` · `Mathlib.CategoryTheory.Groupoid.Subgroupoid`

The structure has the field `arrows`, a set of morphisms for each pair of objects, and the two closure fields. The vertex subgroup `Subgroupoid.vertexSubgroup S hc` needs a proof `hc : c ∈ S.objs`. The preimage is `Subgroupoid.comap φ S`, and the image `Subgroupoid.map φ hφ S` takes the proof `hφ` that `φ.obj` is injective.

<?decl CategoryTheory.Subgroupoid?>
<?decl CategoryTheory.Subgroupoid.IsNormal?>
:::

The subgroupoids form a complete lattice, ordered by inclusion of arrows, as `Subgroupoid.le_iff` says. The infimum is the intersection, by `Subgroupoid.mem_sInf_arrows`, and `Subgroupoid.mem_top` says that the top subgroupoid has every morphism. The library has the following constructions:

| Lean name | Statement |
|---|---|
| `Subgroupoid.vertexSubgroup` | the loops of $S$ at $c$ as a subgroup of the vertex group |
| `Subgroupoid.discrete` | the identities only, by `Subgroupoid.mem_discrete_iff` |
| `Subgroupoid.full` | all morphisms between objects of a set $D$, by `Subgroupoid.mem_full_iff` |
| `Subgroupoid.disconnect` | the loops of $S$, a totally disconnected subgroupoid |
| `Subgroupoid.generated` | the smallest subgroupoid that contains a family of sets of arrows |
| `Subgroupoid.generatedNormal` | the smallest normal subgroupoid that contains them |
| `Subgroupoid.comap` | the preimage of a subgroupoid by a functor |
| `Subgroupoid.map` | the image by a functor that is injective on objects |
| `Subgroupoid.ker` | the kernel of a functor, the morphisms that it sends to identities |

The class `Subgroupoid.IsWide` says that $S$ contains each identity, and `Subgroupoid.IsNormal` says that $S$ is wide and closed under conjugation by every morphism of $G$. These are the analogues of a subgroup and a normal subgroup. The lemma `Subgroupoid.IsNormal.vertexSubgroup` says that a normal subgroupoid has normal vertex subgroups. The kernel of a functor is normal, by `Subgroupoid.ker_isNormal`. The proof is the one for groups: if $\varphi(\gamma)$ is an identity, then $\varphi(f^{-1} \gamma f) = \varphi(f)^{-1} \varphi(f)$ is an identity too. Normality is stable under preimages (`Subgroupoid.isNormal_comap`) and under intersections (`Subgroupoid.sInf_isNormal`). The image and the preimage form a Galois connection, by `Subgroupoid.map_le_iff_le_comap`.

#### The core of a category

The core of a category $C$ is the groupoid with the same objects and with the isomorphisms of $C$ as morphisms. The type `Core C` wraps the objects, with `Core.of` to unwrap. A morphism `X ⟶ Y` of the core is a structure `CoreHom X Y` with one field `iso : X.of ≅ Y.of`, and `Core.isoMk` builds an isomorphism in the core from one in $C$. The instance `coreCategory` gives the groupoid structure, and `Core.hom_ext` says that two morphisms of the core are equal when their underlying morphisms of $C$ are equal.

The core is the largest groupoid inside $C$. The faithful functor `Core.inclusion C` maps the core into $C$. Each functor $H : G \to C$ from a groupoid factors through the core: `Core.functorToCore H` sends a morphism $g$ to the isomorphism $H(g)$, which is an isomorphism because $g$ has an inverse in $G$. A functor $F : C \to D$ preserves isomorphisms, so it induces `Functor.core F : Core C ⥤ Core D`, and an equivalence of categories induces an equivalence of cores, by `Equivalence.core`. The construction is functorial up to the isomorphisms `Functor.coreId` and `Functor.coreComp`. The functor `ofEquivFunctor m` takes the core of `Type u` to the core of `Type v` for a type constructor `m` with an `EquivFunctor` instance.

#### Common errors

1. The product in `Groupoid.vertexGroup` is `x * y = x ≫ y`, in diagram order. The product in `Aut X` is composition in the other order. A proof that moves between the two must reverse products.
2. `Quiver.FreeGroupoid V` is the free groupoid on a quiver, and `FreeGroupoid C` is the free groupoid on a category. The second one respects the composition of $C$. The first one does not see a composition at all.
3. A subgroupoid need not be wide. Before using a lemma about `Subgroupoid.vertexSubgroup` at $c$, prove `c ∈ S.objs`.

### Exercises

1. (A) Show that the vertex group of the groupoid of a group $H$, seen as a category with one object, is isomorphic to $H$.
2. (A) Prove that the kernel of the identity functor of a groupoid is the discrete subgroupoid.
3. (B) Let $G$ be a connected groupoid. Show that $G$ is equivalent to the groupoid of the vertex group at any object.
4. (B) Show that the vertex group of the free groupoid on a quiver with one vertex and arrows indexed by $S$ is a free group on $S$.
5. (B) Prove that the vertex group of the core of the category of types at `Fin n` is isomorphic to the group of permutations of `Fin n`.
6. (C) Prove that the image of a normal subgroupoid by a functor that is injective on objects and surjective on morphisms is normal.

### Reference

<?reference?>
