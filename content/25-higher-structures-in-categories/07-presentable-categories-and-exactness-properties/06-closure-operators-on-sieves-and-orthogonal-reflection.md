---
title: Closure operators on sieves and orthogonal reflection
kind: theory
modules:
  - Mathlib.CategoryTheory.Sites.Closed
  - Mathlib.CategoryTheory.Presentable.OrthogonalReflection
  - Mathlib.CategoryTheory.Presentable.ColimitPresentation
explains:
  E3: [CategoryTheory.topologyOfClosureOperator, CategoryTheory.MorphismProperty.isRightAdjoint_ι_isLocal]
  E2: [CategoryTheory.GrothendieckTopology.close, CategoryTheory.GrothendieckTopology.IsClosed, CategoryTheory.GrothendieckTopology.closureOperator, CategoryTheory.Limits.ColimitPresentation.bind]
  E1: auto
lower:
  CategoryTheory.GrothendieckTopology.close: "the closure of a sieve for a topology, the input of topologyOfClosureOperator_self and the source of the closed sieves"
  CategoryTheory.GrothendieckTopology.IsClosed: "the closed sieves of a topology, defined by the closure GrothendieckTopology.close and used for the sheaf of closed sieves"
  CategoryTheory.GrothendieckTopology.closureOperator: "the bundled form of GrothendieckTopology.close as a ClosureOperator, the inverse construction of topologyOfClosureOperator"
  CategoryTheory.Limits.ColimitPresentation.bind: "a tool that refines a filtered colimit presentation, used in the proof of ObjectProperty.ind_ind"
families: []
requires: [V24.C02, V24.C04, V24.C05, V25.C03, V25.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closure operators on sieves and orthogonal reflection

### Overview

Two constructions make a new structure from a closure process. The first one is on sieves. A Grothendieck topology $J$ on $C$ gives on each object $X$ a closure operator on the sieves on $X$: a sieve goes to the set of the arrows that it covers. This family of closure operators commutes with pullback. This section proves the converse: each family of closure operators on sieves that commutes with pullback comes from exactly one Grothendieck topology. So a topology is the same as a natural closure operator on sieves. This form of a topology leads to the Lawvere and Tierney topologies on the subobject classifier of Section 2.

The second construction is the orthogonal reflection. Let $W$ be a small set of morphisms of a cocomplete category $C$. An object $Z$ is $W$-local if each $f : X \to Y$ in $W$ gives a bijection $\mathrm{Hom}(Y, Z) \to \mathrm{Hom}(X, Z)$. When the sources and targets of the morphisms in $W$ are $\kappa$-presentable for a regular cardinal $\kappa$, the $W$-local objects form a reflective subcategory. The proof attaches the missing extensions, identifies the extra maps, and repeats this step $\kappa$ times, as in the small object argument of Chapter 3.

The last result is about colimit presentations. A filtered colimit of filtered colimits of finitely presentable objects is a filtered colimit of finitely presentable objects. This is the step behind the theorem of Chapter 3, Section 4, that an ind-object of ind-objects is an ind-object.

### Definitions

For a sieve $S$ on $X$ and $f : Y \to X$, the pullback $f^* S$ is the sieve of the arrows $g$ with $f \circ g \in S$. An arrow $f$ is in $S$ if and only if $f^* S$ is the maximal sieve $\top$.

**Definition (Closure of a sieve).** Let $J$ be a Grothendieck topology on $C$ and let $S$ be a sieve on $X$. The *$J$-closure* $\mathrm{cl}_J(S)$ is the set of the arrows $f : Y \to X$ such that $f^* S \in J(Y)$.

The closure is the set of the arrows that $S$ covers. It is a sieve: if $f^* S$ covers $Y$ and $g : Z \to Y$, then $(f \circ g)^* S = g^* (f^* S)$ covers $Z$.

- `CategoryTheory.GrothendieckTopology.close`: the sieve `J.close S` of the arrows `f` such that `S.pullback f` is in `J`.

**Definition (Closed sieve).** A sieve $S$ is *$J$-closed* if $\mathrm{cl}_J(S) \subseteq S$, that is, if $S$ contains each arrow that it covers.

The closed sieves are the values of the subobject classifier $\Omega_J$ of sheaves in Section 2.

- `CategoryTheory.GrothendieckTopology.IsClosed`: the predicate `J.IsClosed S`, which asks that `S` contains each arrow `f` with `S.pullback f` in `J`.

**Definition (Natural closure operator).** A *natural closure operator* on the sieves of $C$ is a family $c$ of maps $c_X$ from the sieves on $X$ to the sieves on $X$, with these properties for each $X$:

1. $S \subseteq c_X(S)$;
2. $S \subseteq T$ gives $c_X(S) \subseteq c_X(T)$;
3. $c_X(c_X(S)) = c_X(S)$;
4. $c_Y(f^* S) = f^* c_X(S)$ for each $f : Y \to X$.

The first three properties make $c_X$ a closure operator on the lattice of sieves on $X$. The fourth property is the naturality.

**Definition (Local object).** Let $W$ be a set of morphisms of $C$. An object $Z$ is *$W$-local* if, for each $f : X \to Y$ in $W$, the map $\mathrm{Hom}(Y, Z) \to \mathrm{Hom}(X, Z)$, $g \mapsto g \circ f$, is a bijection. Let $\mathcal{L}_W$ be the class of the morphisms $u : A \to B$ such that $\mathrm{Hom}(B, T) \to \mathrm{Hom}(A, T)$ is a bijection for each $W$-local $T$.

In Mathlib the local objects are `MorphismProperty.isLocal W`, and $\mathcal{L}_W$ is `W.isLocal.isLocal`, with `ObjectProperty.isLocal`. Each morphism of $W$ is in $\mathcal{L}_W$.

### Theorems and proofs

**Proposition (Properties of the closure).** Let $J$ be a Grothendieck topology on $C$. Then $\mathrm{cl}_J$ is a natural closure operator on the sieves of $C$, and a sieve $S$ on $X$ is in $J(X)$ if and only if $\mathrm{cl}_J(S) = \top$.

*Proof.* If $f \in S$, then $f^* S = \top$ covers, so $S \subseteq \mathrm{cl}_J(S)$. Monotonicity follows from the fact that a sieve which contains a covering sieve covers. For $g : Z \to Y$ and $f : Y \to X$, the arrow $g$ is in $\mathrm{cl}_J(f^* S)$ if and only if $g^* f^* S = (f \circ g)^* S$ covers, that is, if and only if $g \in f^* \mathrm{cl}_J(S)$. This is the naturality. For idempotence, let $f : Y \to X$ be in $\mathrm{cl}_J(\mathrm{cl}_J(S))$. Then $R = f^* \mathrm{cl}_J(S)$ covers $Y$, and for each $g \in R$ the sieve $g^*(f^* S)$ covers. The transitivity axiom shows that $f^* S$ covers, so $f \in \mathrm{cl}_J(S)$. Finally, $\mathrm{cl}_J(S) = \top$ if and only if the identity of $X$ is in $\mathrm{cl}_J(S)$, that is, if and only if $S$ covers. $\square$

- `CategoryTheory.GrothendieckTopology.closureOperator`: the bundled `ClosureOperator` on `Sieve X` with the function `J.close`, whose closed elements are the sieves `S` with `J.IsClosed S`.

The proposition says that a topology is determined by its closure operator. The next theorem says that each natural closure operator comes from a topology.

**Theorem (Topologies from closure operators).** Let $c$ be a natural closure operator on the sieves of $C$. For each object $X$, let $J_c(X)$ be the set of the sieves $S$ on $X$ with $c_X(S) = \top$. Then $J_c$ is a Grothendieck topology on $C$, and $\mathrm{cl}_{J_c} = c$. For each Grothendieck topology $J$, the topology $J_{\mathrm{cl}_J}$ is $J$. So $J \mapsto \mathrm{cl}_J$ is a bijection between the Grothendieck topologies on $C$ and the natural closure operators on the sieves of $C$.

::: mathlib
`CategoryTheory.topologyOfClosureOperator` · `Mathlib.CategoryTheory.Sites.Closed`

The topology `topologyOfClosureOperator c hc` has the sieves `S` with `c X S = ⊤`, where `c X` is a `ClosureOperator (Sieve X)` and `hc` is the naturality. The lemma `topologyOfClosureOperator_close` gives $\mathrm{cl}_{J_c} = c$, and `topologyOfClosureOperator_self` gives $J_{\mathrm{cl}_J} = J$.

<?decl CategoryTheory.topologyOfClosureOperator?>
:::

*Proof.* There are three axioms to check. The maximal sieve covers, because $\top \subseteq c_X(\top)$ gives $c_X(\top) = \top$. A pullback of a covering sieve covers: if $c_X(S) = \top$ and $f : Y \to X$, then $c_Y(f^* S) = f^* c_X(S) = f^* \top = \top$.

For the transitivity axiom, let $S \in J_c(X)$ and let $R$ be a sieve on $X$ such that $f^* R \in J_c(Y)$ for each $f : Y \to X$ in $S$. For such an $f$, naturality gives $f^* c_X(R) = c_Y(f^* R) = \top$, so $f \in c_X(R)$. Thus $S \subseteq c_X(R)$. By monotonicity and idempotence, $\top = c_X(S) \subseteq c_X(c_X(R)) = c_X(R)$. So $R \in J_c(X)$, and $J_c$ is a Grothendieck topology.

Let $f : Y \to X$ and let $S$ be a sieve on $X$. The arrow $f$ is in $\mathrm{cl}_{J_c}(S)$ if and only if $c_Y(f^* S) = \top$. By naturality this is $f^* c_X(S) = \top$, that is, $f \in c_X(S)$. So $\mathrm{cl}_{J_c} = c$.

For a topology $J$, the proposition shows that $\mathrm{cl}_J$ is a natural closure operator, and that $S \in J(X)$ if and only if $\mathrm{cl}_J(S) = \top$. This is the statement $J_{\mathrm{cl}_J} = J$. The two constructions are inverse to each other. $\square$

Without the naturality, the set $J_c$ need not be closed under pullback, and the identity $\mathrm{cl}_{J_c} = c$ can fail.

The next lemma is one step of the orthogonal reflection. Let $W$ be a small set of morphisms of a category $C$ with small colimits, and let $Z$ be an object. Let $D_1$ be the set of the pairs $d = (f, g)$ with $f : X_d \to Y_d$ in $W$ and $g : X_d \to Z$. Let $\mathrm{step}(Z)$ be the pushout of $\coprod_d f : \coprod_d X_d \to \coprod_d Y_d$ along the map $\coprod_d X_d \to Z$ with components $g$. For each $d$ this gives $t_d : Y_d \to \mathrm{step}(Z)$ with $t_d \circ f = e \circ g$, where $e : Z \to \mathrm{step}(Z)$ is the other map of the pushout. Let $D_2$ be the set of the triples $(f, g_1, g_2)$ with $f : X \to Y$ in $W$ and $g_1, g_2 : Y \to \mathrm{step}(Z)$ such that $g_1 \circ f = g_2 \circ f$. Let $q : \mathrm{step}(Z) \to \mathrm{succ}(Z)$ be the multicoequalizer of all the pairs $g_1, g_2$ for $D_2$, and let $s_Z = q \circ e : Z \to \mathrm{succ}(Z)$.

**Lemma (One step).** Let $f : X \to Y$ be in $W$.

1. For each $g : X \to Z$ there is $g' : Y \to \mathrm{succ}(Z)$ with $g' \circ f = s_Z \circ g$.
2. If $g_1, g_2 : Y \to Z$ satisfy $g_1 \circ f = g_2 \circ f$, then $s_Z \circ g_1 = s_Z \circ g_2$.
3. The morphism $s_Z$ is in $\mathcal{L}_W$.

*Proof.* For the first part, take $g' = q \circ t_d$ with $d = (f, g)$. For the second part, the maps $e \circ g_1$ and $e \circ g_2$ agree after $f$, so $q$ identifies them. For the third part, let $T$ be $W$-local and let $h : Z \to T$. For each $d = (f, g)$, the map $h \circ g$ has a unique extension $h_d : Y_d \to T$ with $h_d \circ f = h \circ g$. The maps $h_d$ and $h$ define $k : \mathrm{step}(Z) \to T$ with $k \circ e = h$ and $k \circ t_d = h_d$. If $g_1 \circ f = g_2 \circ f$ for a triple of $D_2$, then $k \circ g_1 = k \circ g_2$, because $T$ is local. So $k$ factors through $q$, and $h$ extends along $s_Z$. For uniqueness, let $\varphi_1, \varphi_2 : \mathrm{succ}(Z) \to T$ agree after $s_Z$. The maps $\varphi_i \circ q \circ t_d$ agree after $f$, so they are equal since $T$ is local. The maps $\varphi_i \circ q$ agree after $e$ and after each $t_d$, so they are equal by the pushout property. Since $q$ is an epimorphism, $\varphi_1 = \varphi_2$. $\square$

The library states these parts as `OrthogonalReflection.toSucc_surjectivity`, `OrthogonalReflection.toSucc_injectivity` and `OrthogonalReflection.isLocal_isLocal_toSucc`, where $s_Z$ is `OrthogonalReflection.toSucc W Z`.

**Theorem (Orthogonal reflection).** Let $\kappa$ be a regular cardinal and let $C$ be a locally small category with small colimits. Let $W$ be a small set of morphisms of $C$ whose sources and targets are $\kappa$-presentable. Then the inclusion of the full subcategory of the $W$-local objects into $C$ has a left adjoint.

::: mathlib
`CategoryTheory.MorphismProperty.isRightAdjoint_ι_isLocal` · `Mathlib.CategoryTheory.Presentable.OrthogonalReflection`

The theorem states `W.isLocal.ι.IsRightAdjoint` under `[MorphismProperty.IsSmall.{w} W]`, `[LocallySmall.{w} C]` and `[HasColimitsOfSize.{w, w} C]`, for a regular `κ : Cardinal.{w}` and the hypothesis that the source and target of each morphism of `W` are `IsCardinalPresentable` for `κ`.

<?decl CategoryTheory.MorphismProperty.isRightAdjoint_ι_isLocal?>
:::

*Proof.* It is enough to construct, for each object $Z$, a $W$-local object $R$ and a morphism $r : Z \to R$ in $\mathcal{L}_W$. Then $r$ is a reflection of $Z$, and the reflections of all objects form a left adjoint of the inclusion.

The sets $D_1$ and $D_2$ are small, because $W$ is small and $C$ is locally small. So $\mathrm{step}(Z)$ and $\mathrm{succ}(Z)$ exist. Let $\lambda$ be the least ordinal of cardinality $\kappa$. Define objects $Z_j$ for the ordinals $j < \lambda$ by $Z_0 = Z$, $Z_{j+1} = \mathrm{succ}(Z_j)$ with the map $s_{Z_j}$, and $Z_j = \operatorname{colim}_{i < j} Z_i$ for a limit ordinal $j$. Let $R = \operatorname{colim}_{j < \lambda} Z_j$ and let $r : Z \to R$ be the map of the colimit.

First, $r$ is in $\mathcal{L}_W$. Let $T$ be local. By induction on $j$, the map $\mathrm{Hom}(Z_j, T) \to \mathrm{Hom}(Z, T)$ is a bijection. The successor step is the third part of the lemma. At a limit ordinal, $\mathrm{Hom}(Z_j, T)$ is the limit of the sets $\mathrm{Hom}(Z_i, T)$ for $i < j$, and a limit of a chain of bijections is a bijection. The same argument at $\lambda$ gives the claim for $R$.

Second, $R$ is local. The index $\lambda$ is $\kappa$-filtered, because $\kappa$ is regular: a set of fewer than $\kappa$ ordinals below $\lambda$ has an upper bound below $\lambda$. Let $f : X \to Y$ be in $W$. Let $g : X \to R$. Since $X$ is $\kappa$-presentable, $g = \iota_j \circ g_j$ for some $j$ and some $g_j : X \to Z_j$, where $\iota_j : Z_j \to R$ is the map of the colimit. The first part of the lemma gives $g' : Y \to Z_{j+1}$ with $g' \circ f = s_{Z_j} \circ g_j$, and $\iota_{j+1} \circ g'$ extends $g$ along $f$. Now let $h_1, h_2 : Y \to R$ with $h_1 \circ f = h_2 \circ f$. Since $Y$ is $\kappa$-presentable and $\lambda$ is filtered, both maps factor through one $Z_j$, as $h_i = \iota_j \circ h_i'$. The two maps $h_1' \circ f$ and $h_2' \circ f$ from $X$ to $Z_j$ become equal in $R$. Since $X$ is $\kappa$-presentable, they become equal in some $Z_k$ with $k \ge j$. The second part of the lemma, applied to the images of $h_1'$ and $h_2'$ in $Z_k$, shows that they become equal in $Z_{k+1}$. So $h_1 = h_2$, and $R$ is local. $\square$

Presentability lets the iteration stop at $\lambda$: a map from $X$ or $Y$ into $R$ sees only one stage $Z_j$.

The last proposition refines colimit presentations. A *colimit presentation* of $X$ over a small category $J$ is a diagram $D : J \to C$ with a colimit cocone $D_j \to X$.

**Proposition (Refined presentations).** Let $X$ have a colimit presentation $D$ over a small filtered category $J$. For each $j$, let $D_j$ have a colimit presentation $E_j$ over a small filtered category $I_j$ whose objects $E_{j,i}$ are finitely presentable. Let $T$ be the category whose objects are the pairs $(j, i)$ with $i \in I_j$, and whose morphisms $(j, i) \to (j', i')$ are the pairs of $u : j \to j'$ and $h : E_{j,i} \to E_{j',i'}$ that are compatible with the maps into $D_{j'}$. Then $T$ is filtered, and $X$ is the colimit of the objects $E_{j,i}$ over $T$.

*Proof idea.* A cocone over $T$ restricts, for each $j$, to a cocone over $I_j$, and so gives a map $D_j \to X'$. These maps are compatible with each $u : j \to j'$: since $E_{j,i}$ is finitely presentable and $I_{j'}$ is filtered, the composite $E_{j,i} \to D_j \to D_{j'}$ factors through some $E_{j',i'}$, which gives a morphism of $T$ over $u$. The same factorization shows that $T$ is filtered. Chapter 3, Section 4, applies this to ind-objects. $\square$

- `CategoryTheory.Limits.ColimitPresentation.bind`: for `P : ColimitPresentation J X` and presentations `Q j` of `P.diag.obj j` over filtered categories with finitely presentable objects, the presentation of `X` over `ColimitPresentation.Total Q`.

### Examples

**Example (The dense topology).** For a sieve $S$ on $X$, let $c_X(S)$ be the set of the arrows $f : Y \to X$ such that for each $g : Z \to Y$ there is $h : V \to Z$ with $f \circ g \circ h \in S$. Each arrow of $S$ is in $c_X(S)$, and $c_X$ is monotone. If $f \in c_X(c_X(S))$ and $g : Z \to Y$, there is $h$ with $f \circ g \circ h \in c_X(S)$, and then some $h'$ with $f \circ g \circ h \circ h' \in S$. So $f \in c_X(S)$. The naturality follows from the definition. So $c$ is a natural closure operator. A sieve $S$ is in $J_c(X)$ if and only if each arrow into $X$ can be extended on the right into $S$. This is the dense topology `GrothendieckTopology.dense`.

**Example (The two extreme operators).** The identity $c_X(S) = S$ is a natural closure operator. Here $S \in J_c(X)$ only for $S = \top$, so $J_c$ is the trivial topology, and each presheaf is a sheaf. The constant operator $c_X(S) = \top$ is natural too. Here each sieve covers, even the empty sieve, and the sheaves are the presheaves with one element in each value.

**Example (Sets with at most one element).** In $\mathbf{Set}$, let $W$ contain only the codiagonal $\nabla : \{0, 1\} \to \{\ast\}$. The map $\mathrm{Hom}(\{\ast\}, Z) \to \mathrm{Hom}(\{0, 1\}, Z)$ is the diagonal $Z \to Z \times Z$, so $Z$ is local if and only if it has at most one element. For a set $Z$, the pushout $\mathrm{step}(Z)$ identifies the two values of each map $\{0, 1\} \to Z$. So it is a point if $Z$ is not empty, and it is empty if $Z$ is empty. Since $\nabla$ is surjective, $D_2$ contains only pairs with $g_1 = g_2$, and $\mathrm{succ}(Z) = \mathrm{step}(Z)$. The reflection of $Z$ is reached after one step.

**Example (Sheaves as local objects).** Let $(C, J)$ be a small site and let $W$ be the set of the inclusions $S \to yX$ of the covering sieves, viewed as subpresheaves of the representable presheaves. By the Yoneda lemma, $\mathrm{Hom}(yX, P) = P(X)$, and $\mathrm{Hom}(S, P)$ is the set of the compatible families of $P$ for $S$. So a presheaf of sets is $W$-local if and only if it is a sheaf. This is `Presieve.isSheafFor_iff_yonedaSheafCondition`. The category of presheaves is locally presentable, and the small set $W$ has $\kappa$-presentable sources and targets for a large regular $\kappa$. So the theorem gives the sheafification without the plus construction of Chapter 6.

### The library around it

**Closed sieves.** The module `Mathlib.CategoryTheory.Sites.Closed` gives the properties of the closure: `GrothendieckTopology.le_close`, `GrothendieckTopology.monotone_close`, `GrothendieckTopology.close_close` and `GrothendieckTopology.pullback_close`. The lemma `GrothendieckTopology.close_eq_top_iff_mem` says that `J.close S = ⊤` if and only if `S ∈ J X`. The closure is the least closed sieve above `S`, by `GrothendieckTopology.close_isClosed` and `GrothendieckTopology.le_close_of_isClosed`. The presheaf `Functor.closedSieves J` of the closed sieves is a sheaf by `classifier_isSheaf`, and Section 2 uses it for `Sheaf.classifier`.

**The reflection.** In `Mathlib.CategoryTheory.Presentable.OrthogonalReflection`, the iteration is `OrthogonalReflection.reflection W Z κ`, with target `OrthogonalReflection.reflectionObj W Z κ`. The lemma `OrthogonalReflection.isLocal_isLocal_reflection` says that the reflection is in $\mathcal{L}_W$, and `OrthogonalReflection.isLocal_reflectionObj` says that its target is local. Section 4 also gives `MorphismProperty.isLocallyPresentable_isLocal`, which adds that the local objects form a locally $\kappa$-presentable category.

**Presentations.** The category `ColimitPresentation.Total Q` is the category $T$ of the proposition, and `ObjectProperty.ind_ind` of Chapter 3 uses the construction.

### Exercises

1. (A) Show that a sieve $S$ is $J$-closed if and only if $\mathrm{cl}_J(S) = S$, and that a pullback of a closed sieve is closed.
2. (A) Let $J \subseteq J'$ be two topologies. Show that $\mathrm{cl}_J(S) \subseteq \mathrm{cl}_{J'}(S)$ for each sieve $S$. Use the theorem to show the converse.
3. (B) Let $c$ and $c'$ be natural closure operators with $c_X(S) \subseteq c'_X(S)$ for all $S$. Show that $J_c \subseteq J_{c'}$. Deduce that the bijection of the theorem keeps the order.
4. (B) For a topological space and the topology of open covers, describe $\mathrm{cl}_J(S)$ for a sieve $S$ on an open set $U$.
5. (B) In $\mathbf{Set}$, let $W$ contain only the inclusion $\emptyset \to \{\ast\}$ and the codiagonal $\nabla$. Describe the $W$-local objects and the reflection of a set.
6. (B) Prove that $\mathcal{L}_W$ is closed under composition and contains the isomorphisms. Show that a morphism between local objects is in $\mathcal{L}_W$ if and only if it is an isomorphism.
7. (C) Let $C$ be the category of graphs, the presheaves on the category with two objects and two parallel arrows. Let $W$ contain only the inclusion of the graph with two vertices and no edge into the graph with one edge between them. Show that a graph is local if and only if it has exactly one edge from $a$ to $b$ for all vertices $a$ and $b$, and compute the reflection of a graph.

### Notes and history

The correspondence between topologies and closure operators is in Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, Chapter V, where a closure operator on the subobjects of the presheaves is a Lawvere and Tierney topology on the subobject classifier. The orthogonal reflection is the implication from (i) to (ii) in Theorem 1.39 and Corollary 1.40 of Adámek and Rosický, *Locally Presentable and Accessible Categories*. The module docstring notes that the object of page 32 of that book does not have the property of `OrthogonalReflection.isIso_toSucc_iff`, and for this reason the library uses the two steps $\mathrm{step}$ and $\mathrm{succ}$.

### Reference

<?reference?>
