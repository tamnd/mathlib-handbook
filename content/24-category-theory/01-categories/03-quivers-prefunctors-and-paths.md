---
title: Quivers, prefunctors and paths
kind: api
modules:
  - Mathlib.Combinatorics.Quiver.Prefunctor
  - Mathlib.Combinatorics.Quiver.Path
  - Mathlib.Combinatorics.Quiver.Path.Decomposition
  - Mathlib.Combinatorics.Quiver.Path.Vertices
  - Mathlib.Combinatorics.Quiver.Path.Weight
  - Mathlib.Combinatorics.Quiver.Cast
  - Mathlib.Combinatorics.Quiver.Push
  - Mathlib.Combinatorics.Quiver.ReflQuiver
  - Mathlib.Combinatorics.Quiver.SingleObj
  - Mathlib.Combinatorics.Quiver.Subquiver
  - Mathlib.CategoryTheory.PathCategory.Basic
  - Mathlib.CategoryTheory.PathCategory.MorphismProperty
explains:
  E2: [Prefunctor, Quiver.Path, Prefunctor.mapPath, Quiver.Path.length_comp, CategoryTheory.Paths.lift, CategoryTheory.Paths.lift_unique, CategoryTheory.quotientPathsEquiv, Quiver.SingleObj.pathEquivList]
  E1: auto
families: []
requires: [V03, V05.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Quivers, prefunctors and paths

### Overview

A quiver is a category without composition and without identities. It has vertices and, for each pair of vertices $a, b$, a type of arrows $a \to b$. Section 1 introduces the class `Quiver` as the base of the class `CategoryTheory.Category`: each category is a quiver, and the arrows of the quiver are the morphisms. This section describes the library that Mathlib builds on quivers alone. It has the maps of quivers, the paths in a quiver, and the free category on a quiver, which is the category of paths.

The free category is the reason that a category theorist needs quivers. A functor out of the path category of a quiver $Q$ is the same as a map of quivers out of $Q$. So a functor can be defined by its values on a few generating arrows, and the axioms of a functor then hold with no further work. The quotient of a path category by relations gives categories by generators and relations, in the same way that a quotient of a free group gives a group by generators and relations.

### The library around it

#### Prefunctors

A *prefunctor* $F : V \to W$ between quivers is a map `F.obj` on vertices and, for each arrow $f : a \to b$, an arrow `F.map f : F.obj a ⟶ F.obj b`. It is a functor with no axioms, because a quiver has no composition to preserve. The structure is `Prefunctor`, with the notation `V ⥤q W`. The identity is `Prefunctor.id`, with notation `𝟭q`, and the composite is `Prefunctor.comp`, with notation `⋙q`. The lemmas `Prefunctor.comp_id`, `Prefunctor.id_comp` and `Prefunctor.comp_assoc` are equalities, not isomorphisms. They hold by definition, because a prefunctor is a pair of functions. Each functor gives a prefunctor through the field `CategoryTheory.Functor.toPrefunctor`.

Two prefunctors are equal when they agree on vertices and, after a transport along this equality, on arrows. The lemma `Prefunctor.ext` states this with `Quiver.homOfEq`. The equality of arrows with different endpoints is the main nuisance of the subject. The module `Mathlib.Combinatorics.Quiver.Cast` gives the tool for it: `Quiver.Hom.cast` rewrites an arrow $u \to v$ along equalities $u = u'$ and $v = v'$, and `Quiver.Path.cast` does the same for paths. The lemma `Quiver.Path.cast_eq_iff_heq` says that a cast path equals a path if and only if the two are heterogeneously equal. A proof that meets a heterogeneous equality can change it to an equality of cast paths by this lemma.

#### Paths

**Definition.** A *path* from $a$ to $b$ in a quiver is a finite sequence of arrows $a = v_0 \to v_1 \to \dots \to v_n = b$. The number $n$ is the *length* of the path.

The type `Quiver.Path a b` is an inductive family. Its constructors are `Quiver.Path.nil`, the empty path at $a$, and `Quiver.Path.cons`, which adds an arrow at the end: from `p : Path a b` and `e : b ⟶ c` it gives a path from $a$ to $c$. So a path grows at its target. The function `Quiver.Hom.toPath` makes a path of length one from an arrow. The composite `Quiver.Path.comp` concatenates two paths, and `Quiver.Path.length` counts the arrows.

| Lean name | Statement |
|---|---|
| `Quiver.Path.comp_assoc` | $(p \cdot q) \cdot r = p \cdot (q \cdot r)$ |
| `Quiver.Path.comp_nil` | $p \cdot \mathrm{nil} = p$ |
| `Quiver.Path.nil_comp` | $\mathrm{nil} \cdot p = p$ |
| `Quiver.Path.length_comp` | the length of $p \cdot q$ is the sum of the lengths |
| `Quiver.Path.comp_toPath_eq_cons` | adding an arrow is the composite with a path of length one |
| `Quiver.Path.comp_inj` | the composite is injective when the left factors have the same length |
| `Prefunctor.mapPath_comp` | a prefunctor maps a composite of paths to a composite |

The lemma `Quiver.Path.length_comp` has a proof by induction on $q$. For $q = \mathrm{nil}$ both sides are the length of $p$. For $q = q' \cdot e$ the composite $p \cdot (q' \cdot e)$ is $(p \cdot q') \cdot e$ by definition, so its length is the length of $p \cdot q'$ plus one, and the induction hypothesis gives the result. Most lemmas of the module have proofs of this form, by induction on the last argument.

A prefunctor $F$ acts on paths by `Prefunctor.mapPath`, which applies `F.map` to each arrow. The relation `Quiver.Reachable a b` says that a path from $a$ to $b$ exists, and the instance `Quiver.instIsPreorderReachable` says that it is a preorder. The type `Quiver.Path.BoundedPaths` holds the paths of length at most $n$, and the module gives it decidable equality for a quiver with decidable equality on vertices and arrows.

The module `Mathlib.Combinatorics.Quiver.Path.Vertices` lists the vertices of a path. `Quiver.Path.vertices` gives the list $[v_0, \dots, v_n]$, so `Quiver.Path.vertices_length` says that it has $n + 1$ terms. The lemma `Quiver.Path.vertices_comp` says that the list of a composite is the list of the first path without its last vertex, followed by the list of the second path. The lemma `Quiver.Path.exists_eq_comp_of_mem_vertices` splits a path at each of its vertices. The module `Mathlib.Combinatorics.Quiver.Path.Decomposition` uses this to prove a boundary crossing result: if a path starts in a set $S$ of vertices and ends outside $S$, then it has an arrow $e : u \to v$ with $u \in S$ and $v \notin S$. This is `Quiver.Path.exists_mem_notMem_hom_path_path_of_notMem_mem`.

The module `Mathlib.Combinatorics.Quiver.Path.Weight` gives each arrow a weight in a monoid $R$ and each path the product of the weights of its arrows. The weight is `Quiver.Path.weight`, and `Quiver.Path.weightOfEPs` takes the weight of an arrow from its two endpoints. The lemma `Quiver.Path.weight_comp` says that the weight of a composite is the product of the weights. The lemmas `Quiver.Path.weight_pos` and `Quiver.Path.weight_nonneg` say that positive or nonnegative arrow weights give a positive or nonnegative path weight. The additive forms `Quiver.Path.addWeight` and `Quiver.Path.addWeightOfEPs` take values in an additive monoid. A matrix with nonnegative entries is the main use: the entry of a power of the matrix is a sum of path weights.

#### The path category

**Theorem (free category).** Let $V$ be a quiver. The paths of $V$ form a category $\mathrm{Paths}(V)$, with the vertices as objects, composition of paths as composition and the empty paths as identities. For each category $C$ and each prefunctor $\varphi : V \to C$ there is a unique functor $\Phi : \mathrm{Paths}(V) \to C$ such that $\Phi$ restricted to $V$ is $\varphi$.

*Proof.* The category axioms are `Quiver.Path.comp_assoc`, `Quiver.Path.comp_nil` and `Quiver.Path.nil_comp`. Define $\Phi$ on the path $e_1 \cdots e_n$ as the composite $\varphi(e_1) \gg \dots \gg \varphi(e_n)$, and on the empty path as the identity. Then $\Phi$ preserves composition, by induction on the second path. A functor that agrees with $\varphi$ on arrows agrees with $\Phi$ on each path, by induction on the path, because a path is a composite of arrows. $\square$

The type copy is `CategoryTheory.Paths V`, with the instance `CategoryTheory.Paths.categoryPaths`. The prefunctor `CategoryTheory.Paths.of V` sends an arrow to its path of length one. The functor $\Phi$ is `CategoryTheory.Paths.lift`, the equation $\Phi \circ \mathrm{of} = \varphi$ is `CategoryTheory.Paths.lift_spec`, and the uniqueness is `CategoryTheory.Paths.lift_unique`. The theorems `CategoryTheory.Paths.ext_functor` and `CategoryTheory.Paths.induction` give the induction principle for morphisms of the path category.

When $C$ is a category, it is also a quiver, and the free category on it maps back to $C$. The functor `CategoryTheory.pathComposition C` composes each path in $C$ with `CategoryTheory.composePath`, and `CategoryTheory.composePath_comp` says that it respects composition. The relation `CategoryTheory.pathsHomRel C` relates two paths with the same composite. The equivalence `CategoryTheory.quotientPathsEquiv C` says that the quotient of $\mathrm{Paths}(C)$ by this relation is equivalent to $C$. So each category is a quotient of a free category, as each group is a quotient of a free group.

The module `Mathlib.CategoryTheory.PathCategory.MorphismProperty` states the induction principle with a property of morphisms. The lemma `CategoryTheory.Paths.morphismProperty_eq_top_of_isMultiplicative` says that a multiplicative property that holds for each arrow holds for each morphism of $\mathrm{Paths}(V)$. For a property $W$ of morphisms of a category $C$, `CategoryTheory.MorphismProperty.paths` is the property of the paths whose arrows are all in $W$. The definitions `CategoryTheory.Paths.liftNatTrans` and `CategoryTheory.Paths.liftNatIso` build a natural transformation between two functors out of $\mathrm{Paths}(V)$ from its components and its naturality on arrows alone.

#### Other constructions on quivers

1. `Quiver.SingleObj α` is the quiver with one vertex `Quiver.SingleObj.star α` and the type $\alpha$ of loops. The equivalence `Quiver.SingleObj.pathEquivList` identifies the paths from the vertex to itself with `List α`. The empty path is the empty list, and `Quiver.Path.cons` adds a term. So the path category of a one-vertex quiver is the free monoid on the arrows. The equivalence `Quiver.SingleObj.toPrefunctor` identifies a function $\alpha \to \beta$ with a prefunctor between the one-vertex quivers.
2. `Quiver.Push σ` moves a quiver along a map $\sigma : V \to W$ of vertices: each arrow $a \to b$ of $V$ gives an arrow $\sigma(a) \to \sigma(b)$. The prefunctor `Quiver.Push.of σ` is the comparison map, `Quiver.Push.lift` is the universal property, and `Quiver.Push.lift_unique` its uniqueness.
3. A wide subquiver `WideSubquiver V` chooses a set of arrows $a \to b$ for each pair of vertices, and keeps all vertices. The type `Quiver.Total V` is the type of all arrows with their endpoints, and `Quiver.wideSubquiverEquivSetTotal` identifies a wide subquiver with a set of arrows. `Quiver.Labelling V L` gives each arrow a label in $L$.
4. A *reflexive quiver* is a quiver with a chosen loop at each vertex. The class is `CategoryTheory.ReflQuiver`, with the loop `CategoryTheory.ReflQuiver.id`. Its maps are `CategoryTheory.ReflPrefunctor`, with notation `⥤rq`, and they send the chosen loops to the chosen loops. The instance `CategoryTheory.catToReflQuiver` makes each category a reflexive quiver, with the identities as loops, and `CategoryTheory.Functor.toReflPrefunctor` forgets a functor to a reflexive prefunctor. Reflexive quivers appear in the study of simplicial sets, where the $1$-truncation of a simplicial set is a reflexive quiver.

#### Common errors

1. A path grows at its target: `Quiver.Path.cons p e` puts the arrow $e$ after $p$. So an induction on a path peels off its last arrow, not its first one. For the first arrow, use the lemmas of `Mathlib.Combinatorics.Quiver.Path.Vertices` that split a path.
2. Two arrows with different endpoints have different types. The statement `e = e'` does not type check when the endpoints are only propositionally equal. Use `Quiver.Hom.cast` or a heterogeneous equality, and change between them with `Quiver.Path.cast_eq_iff_heq` or `Quiver.Hom.cast_eq_iff_heq`.
3. A category is a quiver, so `Quiver.Path X Y` makes sense for objects of a category, and it is not the type `X ⟶ Y`. A path in a category is a list of composable morphisms. The functor `CategoryTheory.pathComposition` composes it to one morphism.

### Exercises

1. (A) Prove that the length of `Prefunctor.mapPath F p` is the length of $p$.
2. (A) Show that `Quiver.Reachable` is transitive, and deduce it from `Quiver.Path.comp`.
3. (B) Let $V$ be the quiver with one vertex and one loop. Show that the path category of $V$ is the category of the monoid $\mathbb{N}$ with one object.
4. (B) Let $V$ be the quiver with two vertices $0, 1$ and one arrow $0 \to 1$. Describe the morphisms of $\mathrm{Paths}(V)$, and show that a functor from it to $C$ is the same as a morphism of $C$.
5. (B) Prove that the weight of a path, for the weight $1$ on each arrow in the additive monoid $\mathbb{N}$, is its length.
6. (C) Let $V$ be a quiver with a finite set of vertices and no cycles. Prove that each hom type of $\mathrm{Paths}(V)$ is finite when $V$ has finitely many arrows.

### Reference

<?reference?>
