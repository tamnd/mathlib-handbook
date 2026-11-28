---
title: Symmetric quivers, connected components and coverings
kind: api
modules:
  - Mathlib.Combinatorics.Quiver.Symmetric
  - Mathlib.Combinatorics.Quiver.ConnectedComponent
  - Mathlib.Combinatorics.Quiver.Covering
  - Mathlib.Combinatorics.Quiver.Arborescence
  - Mathlib.Combinatorics.Quiver.Schreier
explains:
  E2: [Quiver.Symmetrify, Quiver.Symmetrify.lift_unique, Quiver.WeaklyConnectedComponent, Prefunctor.IsCovering, Prefunctor.IsCovering.pathStar_bijective, Quiver.geodesicArborescence, Quiver.SchreierGraph.reachable_iff]
  E1: auto
families: []
requires: [V05.C01, V05.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Symmetric quivers, connected components and coverings

### Overview

The previous section treats a quiver as a directed graph with paths. This section turns to the parts of graph theory that the library states for quivers: arrows that can be reversed, connected components, coverings, rooted trees and the Schreier graph of a group action. These notions are the combinatorial side of the theory of groupoids. The free groupoid on a quiver is built from its symmetric quiver, and the fundamental groupoid of a graph has its covering theory in this language. The proof of the Nielsen and Schreier theorem in Mathlib uses arborescences, the directed rooted trees of this section.

### The library around it

#### Reverses and the symmetric quiver

A quiver *has reverses* when each arrow $f : a \to b$ has a chosen arrow $f^{-1} : b \to a$. No equation is asked, so $f^{-1}$ is a formal inverse. The class is `Quiver.HasReverse`, the reverse is `Quiver.reverse`, and the class `Quiver.HasInvolutiveReverse` asks that $(f^{-1})^{-1} = f$, the lemma `Quiver.reverse_reverse`. A prefunctor $\varphi$ between quivers with reverses *preserves reverses* when $\varphi(f^{-1}) = \varphi(f)^{-1}$. This is the class `Prefunctor.MapReverse`, with the instances `Prefunctor.mapReverseId` and `Prefunctor.mapReverseComp` for the identity and the composite.

**Definition.** The *symmetrization* of a quiver $V$ has the same vertices, and an arrow $a \to b$ is either an arrow $a \to b$ of $V$ or an arrow $b \to a$ of $V$.

The type copy is `Quiver.Symmetrify V`, with the quiver `Quiver.symmetrifyQuiver V`. Its arrows $a \to b$ are the sum type $(a \to b) \oplus (b \to a)$. The function `Quiver.Hom.toPos` gives the first kind of arrow and `Quiver.Hom.toNeg` the second. The reverse swaps the two summands, and the instance `Quiver.instHasInvolutiveReverseSymmetrify` says that it is involutive.

**Theorem (universal property).** Let $V'$ be a quiver with reverses, and let $\varphi : V \to V'$ be a prefunctor. Then there is a unique prefunctor $\Phi : \mathrm{Sym}(V) \to V'$ that preserves reverses and restricts to $\varphi$ on $V$.

*Proof.* A positive arrow $f$ must go to $\varphi(f)$, because $\Phi$ restricts to $\varphi$. A negative arrow is the reverse of a positive one, so it must go to $\varphi(f)^{-1}$. This defines $\Phi$, and the two conditions hold by the construction. $\square$

The inclusion is `Quiver.Symmetrify.of`, the prefunctor $\Phi$ is `Quiver.Symmetrify.lift`, the restriction is `Quiver.Symmetrify.lift_spec`, and the uniqueness is `Quiver.Symmetrify.lift_unique`. A prefunctor $U \to V$ gives a prefunctor of the symmetrizations, `Prefunctor.symmetrify`, and the instance `Prefunctor.symmetrify_mapReverse` says that it preserves reverses. In a quiver with reverses, a path reverses too: `Quiver.Path.reverse` reverses each arrow and their order, and `Quiver.Path.reverse_comp` says that $(p \cdot q)^{-1} = q^{-1} \cdot p^{-1}$.

#### Connected components

The module `Mathlib.Combinatorics.Quiver.ConnectedComponent` has two notions of connectedness.

1. Two vertices are *weakly connected* when a path joins them in the symmetrization, that is, a zigzag of arrows in either direction. The relation is the setoid `Quiver.zigzagSetoid V`, and the quotient is `Quiver.WeaklyConnectedComponent V`. The map `Quiver.WeaklyConnectedComponent.mk` sends a vertex to its component, and `Quiver.WeaklyConnectedComponent.eq` says that two vertices have the same component if and only if a zigzag path joins them.
2. Two vertices are *strongly connected* when there is a path from each to the other. The setoid is `Quiver.stronglyConnectedSetoid V`, the quotient is `Quiver.StronglyConnectedComponent V`, and `Quiver.StronglyConnectedComponent.eq` states the condition with two paths.

The zigzag relation is an equivalence relation for a simple reason: the empty path gives reflexivity, the composite of paths gives transitivity, and `Quiver.Path.reverse` gives symmetry. The strong relation has no symmetry problem, because its definition has paths in both directions.

The predicate `Quiver.IsStronglyConnected V` says that each pair of vertices is joined by a path, possibly empty. The predicate `Quiver.IsSStronglyConnected V` asks for a path of positive length between each pair, so each vertex has a cycle. The lemma `Quiver.IsStronglyConnected.isSStronglyConnected_of_hom` says that a strongly connected quiver with at least one arrow is strongly connected in the second sense: to join $i$ to $j$ by a positive path, go from $i$ to the source of the arrow, take the arrow, and go on to $j$. These notions describe irreducible matrices: a nonnegative square matrix is irreducible when the quiver of its nonzero entries is strongly connected.

#### Coverings

**Definition.** Let $u$ be a vertex of a quiver $U$. The *star* of $u$ is the set of arrows with source $u$, and the *costar* is the set of arrows with target $u$. A prefunctor $\varphi : U \to V$ is a *covering* when, for each vertex $u$, the maps $\mathrm{star}(u) \to \mathrm{star}(\varphi u)$ and $\mathrm{costar}(u) \to \mathrm{costar}(\varphi u)$ are bijections.

The types are `Quiver.Star u` and `Quiver.Costar u`, the maps are `Prefunctor.star` and `Prefunctor.costar`, and the predicate is the structure `Prefunctor.IsCovering`. The lemma `Prefunctor.IsCovering.comp` says that a composite of coverings is a covering. In a quiver with involutive reverses the reverse gives a bijection `Quiver.starEquivCostar` between the star and the costar, and so `Prefunctor.isCovering_of_bijective_star` checks a covering on the stars alone, when the prefunctor preserves reverses.

**Theorem (path lifting).** Let $\varphi : U \to V$ be a covering and let $u$ be a vertex of $U$. Each path in $V$ that starts at $\varphi(u)$ is the image of a unique path in $U$ that starts at $u$.

*Proof.* Let `Quiver.PathStar u` be the type of paths with source $u$. Prove by induction on the length that $\varphi$ is a bijection from paths of length $n$ at $u$ to paths of length $n$ at $\varphi(u)$. For $n = 0$ both sets have one element. A path of length $n + 1$ at $\varphi(u)$ is a path $q$ of length $n$ followed by an arrow $e$. By induction $q$ lifts to a unique path $p$, with target $t$ and $\varphi(t)$ the target of $q$. The arrow $e$ is in the star of $\varphi(t)$, so it lifts to a unique arrow in the star of $t$. $\square$

The statement is `Prefunctor.IsCovering.pathStar_bijective`, about the map `Prefunctor.pathStar`. The proof uses only the stars, and the general form `Prefunctor.pathStar_bijective` assumes only that each map on stars is a bijection. The lemma `Prefunctor.IsCovering.symmetrify` says that the symmetrization of a covering is a covering, so zigzag paths lift too. This is the combinatorial form of the lifting of paths for covering spaces.

#### Arborescences

**Definition.** A quiver $V$ is an *arborescence* with root $r$ when, for each vertex $b$, there is exactly one path from $r$ to $b$.

The class is `Quiver.Arborescence V`, with the root `Quiver.root V`, and `Quiver.instUniquePathRoot` gives the unique path as an instance of `Unique`. The constructor `Quiver.arborescenceMk` proves that a quiver is an arborescence from a height function: if each arrow raises the height, each vertex has at most one incoming arrow, and each vertex is reachable from the root, then the quiver is an arborescence.

The class `Quiver.RootedConnected r` says that each vertex is reachable from $r$. Under it, `Quiver.shortestPath r b` is a path of least length from $r$ to $b$, and `Quiver.shortest_path_spec` says that no path is shorter. The wide subquiver `Quiver.geodesicSubtree r` keeps, for each vertex $b \neq r$, the last arrow of the chosen shortest path to $b$. The instance `Quiver.geodesicArborescence` says that this subquiver is an arborescence. The proof applies `Quiver.arborescenceMk` with the length of the shortest path as the height: each kept arrow raises the height by one, and each vertex other than the root has exactly one kept incoming arrow. This is the directed form of the theorem that each connected graph has a spanning tree, and the proof does not use Zorn's lemma.

#### Schreier graphs

Let a group $G$ act on a set $X$, and let $\iota : S \to G$ be a family of elements. The *Schreier graph* has the vertices $X$ and, for each $x \in X$ and $s \in S$, an arrow $x \to \iota(s) \cdot x$ with label $s$. The type copy is `Quiver.SchreierGraph V ι`, with the quiver instance `Quiver.SchreierGraph.schreierGraphQuiver`, and `Quiver.SchreierGraph.equiv` identifies the vertices with $X$. The labels form the prefunctor `Quiver.SchreierGraph.labelling` to the one-vertex quiver `Quiver.SingleObj S`. For a group action the labelling is a covering: `Quiver.SchreierGraph.labellingStarEquiv` identifies each star with $S$, and `Quiver.SchreierGraph.labellingCostarEquiv` does the same for each costar.

**Theorem.** Two vertices $x, y$ are joined by a zigzag path in the Schreier graph if and only if $y = g \cdot x$ for an element $g$ of the subgroup generated by $\iota(S)$.

The statement is `Quiver.SchreierGraph.reachable_iff`. In one direction, a zigzag path gives a word in the generators and their inverses, and `Quiver.SchreierGraph.evalWord` evaluates it in $G$. The lemmas `Quiver.SchreierGraph.evalWord_cons_true` and `Quiver.SchreierGraph.evalWord_cons_false` say that a forward arrow multiplies by $\iota(s)$ and a backward arrow by $\iota(s)^{-1}$. In the other direction, `Quiver.SchreierGraph.pathFromWord` builds the path of a word. So the weakly connected components of the Schreier graph are the orbits of the subgroup generated by $\iota(S)$. For the action of $G$ on itself by left multiplication, the Schreier graph is the Cayley graph, and it is connected exactly when $\iota(S)$ generates $G$.

#### Common errors

1. `Quiver.HasReverse` asks for no equation. The reverse of an arrow is not its inverse in any category, and `Quiver.reverse_reverse` needs the class `Quiver.HasInvolutiveReverse`.
2. `Quiver.WeaklyConnectedComponent.eq` speaks of paths in `Quiver.Symmetrify V`, not in $V$. A path in $V$ gives a zigzag path through `Prefunctor.mapPath` of `Quiver.Symmetrify.of`, but the converse fails.
3. `Quiver.IsStronglyConnected` allows the empty path, so a quiver with one vertex and no arrow is strongly connected. The stronger predicate `Quiver.IsSStronglyConnected` fails for it.

### Exercises

1. (A) Prove that a composite of two prefunctors that preserve reverses preserves reverses.
2. (A) Show that the quiver with vertices $\mathbb{N}$ and one arrow $n \to n + 1$ for each $n$ is an arborescence with root $0$.
3. (B) Prove that a covering of quivers induces a surjection of weakly connected components when the target is weakly connected and the source is nonempty.
4. (B) Let $\mathbb{Z}$ act on $\mathbb{Z}/6$ by addition and let $S = \{2\}$. Find the weakly connected components of the Schreier graph.
5. (B) Prove that the strongly connected components of a finite quiver with no cycles are its vertices.
6. (C) Let $G$ act on $X$ and let $\iota(S)$ generate $G$. Prove that the labelling of the Schreier graph is a covering of `Quiver.SingleObj S`, and describe the lift at $x$ of a path of the one-vertex quiver.

### Reference

<?reference?>
