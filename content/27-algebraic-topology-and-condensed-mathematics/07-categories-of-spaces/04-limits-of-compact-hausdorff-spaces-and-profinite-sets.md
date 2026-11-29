---
title: Limits of compact Hausdorff spaces and profinite sets
kind: theory
modules:
  - Mathlib.Topology.Category.CompHausLike.Limits
  - Mathlib.Topology.Category.Profinite.Product
  - Mathlib.Topology.Category.Profinite.CofilteredLimit
  - Mathlib.Topology.Category.LightProfinite.Injective
explains:
  E3: []
  E2: [CompHausLike.HasExplicitFiniteCoproducts, CompHausLike.HasExplicitPullbacks, CompHausLike.HasExplicitPullbacksOfInclusions, Profinite.indexFunctor, Profinite.indexCone, Profinite.isIso_indexCone_lift, Profinite.asLimitindexConeIso, Profinite.indexCone_isLimit, Profinite.exists_isClopen_of_cofiltered, Profinite.exists_lift_of_finite_of_mono_of_epi, Profinite.injective_of_light, LightProfinite.injective]
  E1: auto
lower:
  CompHausLike.HasExplicitFiniteCoproducts: "a technical class that gives finite coproducts in CompHausLike, used for CompHausLike.finitaryExtensive"
  CompHausLike.HasExplicitPullbacks: "a technical class that gives pullbacks in CompHausLike, through CompHausLike.pullback"
  CompHausLike.HasExplicitPullbacksOfInclusions: "a weak form of CompHausLike.HasExplicitPullbacks for the site of Stonean spaces"
  Profinite.indexFunctor: "the diagram of the limit in Profinite.indexCone_isLimit"
  Profinite.indexCone: "the cone of the limit in Profinite.indexCone_isLimit"
  Profinite.isIso_indexCone_lift: "the bijectivity step of the proof of Profinite.indexCone_isLimit"
  Profinite.asLimitindexConeIso: "the isomorphism of cones in the proof of Profinite.indexCone_isLimit"
  Profinite.indexCone_isLimit: "a variant of Profinite.asLimit for compact subsets of products, used for Profinite.NobelingProof.spanCone_isLimit"
  Profinite.exists_isClopen_of_cofiltered: "the clopen form of Profinite.exists_locallyConstant"
  Profinite.exists_lift_of_finite_of_mono_of_epi: "the induction step of the proof of Profinite.injective_of_light"
  Profinite.injective_of_light: "a technical input of LightCondensed.internallyProjective_free_natUnionInfty"
  LightProfinite.injective: "the form of Profinite.injective_of_light inside LightProfinite"
families: []
requires: [V13.C04, V13.C05, V13.C06, V24.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Limits of compact Hausdorff spaces and profinite sets

### Overview

The categories `CompHaus`, `Profinite`, `LightProfinite` and `Stonean` of Section 2 are full subcategories of `TopCat`. A limit or a colimit in one of them is often the limit or the colimit in `TopCat`. This section makes this precise for finite coproducts and pullbacks, and then proves three facts about limits of profinite sets. A compact subset of a product of totally disconnected Hausdorff spaces is the limit of its images in the finite subproducts. A clopen subset of a cofiltered limit of profinite sets comes from one stage. A nonempty light profinite set is an injective object of `Profinite`. The last fact is an input of the theory of light condensed abelian groups in Chapter 8.

### Definitions

Throughout, $P$ is a property of topological spaces, and `CompHausLike P` is the category of Section 2: compact Hausdorff spaces with the property $P$, and continuous maps.

**Definition (Explicit finite coproducts).** The property $P$ has *explicit finite coproducts* if, for each finite family $(X_a)_{a \in A}$ of objects of `CompHausLike P`, the disjoint union $\coprod_{a} X_a$ has $P$. The class lets Mathlib use the disjoint union as the coproduct, with maps that can be computed.

**Definition (Explicit pullbacks).** The property $P$ has *explicit pullbacks* if, for all morphisms $f : X \to B$ and $g : Y \to B$ of `CompHausLike P`, the subspace $$X \times_B Y = \{ (x, y) \in X \times Y \mid f(x) = g(y) \}$$ of $X \times Y$ has $P$. This gives pullbacks with a concrete point set.

**Definition (Explicit pullbacks of inclusions).** Let $P$ have explicit finite coproducts. Then $P$ has *explicit pullbacks of inclusions* if, for all objects $X, Y, Z$ and each morphism $f : Z \to X \sqcup Y$, the space $X \times_{X \sqcup Y} Z$ along the inclusion of $X$ has $P$. This pullback is the subspace $f^{-1}(X)$ of $Z$, which is clopen. The class asks only for the pullbacks that the coherent topology needs.

**Definition (Index functor and index cone).** Let $(X_i)_{i \in \iota}$ be Hausdorff and totally disconnected spaces, and let $C \subseteq \prod_{i} X_i$ be compact. For a finite set $J \subseteq \iota$, let $r_J : \prod_{i \in \iota} X_i \to \prod_{i \in J} X_i$ be the restriction, and let $C_J = r_J(C)$. For $J \subseteq K$ the restriction $r_{KJ}$ maps $C_K$ onto $C_J$. So $J \mapsto C_J$ is a functor on the opposite of the poset of finite subsets of $\iota$, the *index functor*. The maps $r_J : C \to C_J$ form a cone on it with point $C$, the *index cone*.

Each $C_J$ is a profinite set. It is compact as the continuous image of $C$, and it is Hausdorff and totally disconnected as a subspace of a finite product of such spaces.

**Definition (Injective object).** An object $I$ of a category is *injective* if, for each monomorphism $f : X \to Y$ and each morphism $g : X \to I$, there is $k : Y \to I$ with $k \circ f = g$. This is the dual of a projective object. In `Profinite` and in `LightProfinite` the monomorphisms are the injective continuous maps, by Section 2.

### Theorems and proofs

**Proposition (Explicit coproducts and pullbacks).** (a) If $P$ has explicit finite coproducts, then the disjoint union $\coprod_a X_a$ with its inclusions is a coproduct in `CompHausLike P`. (b) If $X \times_B Y$ has $P$, then it is a pullback of $f$ and $g$ in `CompHausLike P`, with the two projections.

*Proof.* (a) A finite disjoint union of compact Hausdorff spaces is compact Hausdorff. A map out of a disjoint union is continuous if and only if its restriction to each summand is continuous. So the disjoint union is a coproduct in `TopCat`, and it lies in the full subcategory. (b) The set $X \times_B Y$ is the preimage of the diagonal of $B$ under $f \times g$. The diagonal is closed because $B$ is Hausdorff, so $X \times_B Y$ is closed in the compact Hausdorff space $X \times Y$. A map $Z \to X \times_B Y$ is a pair of continuous maps $u, v$ with $f \circ u = g \circ v$. $\square$

**Proposition (The four categories).** The properties of `CompHaus`, `Profinite` and `LightProfinite` have explicit finite coproducts and explicit pullbacks. The property of `Stonean` has explicit finite coproducts and explicit pullbacks of inclusions.

*Proof.* For `CompHaus` the property always holds. A connected subset of a disjoint union lies in one summand, and a subspace of a product of totally disconnected spaces is totally disconnected, because each projection of a connected set is connected. A finite disjoint union and a subspace of a finite product of second countable spaces are second countable. For `Stonean`, the closure of an open set in a disjoint union is computed summand by summand, and the pullback $f^{-1}(X)$ is a clopen subspace of a Stonean space, so it is Stonean by Exercise 4 of Section 2. $\square$

The class for `Stonean` is weaker for a reason: the coherent topology on `Stonean` needs only the pullbacks of coproduct inclusions. Mathlib gives no instance of `HasExplicitPullbacks` for `Stonean`.

**Corollary (Extensive categories).** If $P$ has explicit finite coproducts and explicit pullbacks of inclusions, then `CompHausLike P` is finitary extensive: finite coproducts are disjoint, and they are stable under pullback.

*Proof idea.* A map $f : Z \to X \sqcup Y$ splits $Z$ into the clopen sets $f^{-1}(X)$ and $f^{-1}(Y)$. Both are pullbacks of inclusions, so they lie in `CompHausLike P`, and $Z$ is their disjoint union. The same statement in `TopCat` then transfers through the full inclusion. $\square$

**Theorem (A compact subset of a product is a limit).** Let $C \subseteq \prod_i X_i$ be compact, with $X_i$ Hausdorff and totally disconnected. Let $L$ be the limit of the index functor in `Profinite`. Then the canonical map $\lambda : C \to L$ is an isomorphism. So the index cone is isomorphic to the limit cone, and the index cone is a limit cone.

*Proof.* The limit $L$ is the set of compatible families $(a_J)$ with $a_J \in C_J$, with the topology of a subspace of $\prod_J C_J$. The map is $\lambda(x) = (r_J(x))_J$. By the proposition on bijections of Section 2, it suffices to show that $\lambda$ is bijective.

Injectivity: if $r_J(x) = r_J(y)$ for each finite $J$, then for $J = \{i\}$ this gives $x_i = y_i$. So $x = y$.

Surjectivity: let $(a_J)$ be a compatible family. Put $F_J = \{ x \in C \mid r_J(x) = a_J \}$. Each $F_J$ is closed, as the preimage of a point of a Hausdorff space, and nonempty, as $a_J \in C_J$. For $J \subseteq K$, compatibility gives $F_K \subseteq F_J$. Finite subsets are directed by union, so a finite intersection $F_{J_1} \cap \dots \cap F_{J_n}$ contains $F_{J_1 \cup \dots \cup J_n}$ and is nonempty. The space $C$ is compact, so the intersection of all $F_J$ has a point $x$. Then $\lambda(x) = (a_J)$. $\square$

**Theorem (Clopen sets in a cofiltered limit).** Let $F : J \to$ `Profinite` be a functor on a cofiltered category, and let $(S, \pi_j)$ be a limit cone. For each clopen $U \subseteq S$ there are an object $j$ and a clopen $V \subseteq F(j)$ with $U = \pi_j^{-1}(V)$.

*Proof.* In each $F(j)$ the clopen sets form a basis that contains $F(j)$ and is closed under finite intersections. The preimage of a clopen set is clopen. By the proposition on bases of cofiltered limits of Section 1, the sets $\pi_j^{-1}(W)$ with $W$ clopen form a basis of $S$. So $U$ is a union of such sets. The set $U$ is closed in the compact $S$, so it is compact, and finitely many sets suffice: $U = \bigcup_{k=1}^{n} \pi_{j_k}^{-1}(W_k)$. As $J$ is cofiltered, there are an object $j$ and morphisms $f_k : j \to j_k$. Then $\pi_{j_k} = F(f_k) \circ \pi_j$, so $U = \pi_j^{-1}(V)$ with $V = \bigcup_k F(f_k)^{-1}(W_k)$. A finite union of clopen sets is clopen. $\square$

**Lemma (Extension to a finite target).** Let $f : X \to Y$ be an injective map and $f' : S \to T$ a surjective map of profinite sets, with $S$ finite. Let $g : X \to S$ and $g' : Y \to T$ satisfy $g' \circ f = f' \circ g$. Then there is a continuous $k : Y \to S$ with $f' \circ k = g'$ and $k \circ f = g$.

*Proof.* The set $T$ is finite, as the image of $S$, and so it is discrete. For $s \in S$ put $Z_s = f(g^{-1}(s))$ and $D_s = g'^{-1}(f'(s))$. Each $Z_s$ is compact, so closed in $Y$. The sets $Z_s$ are pairwise disjoint because $f$ is injective, and $Z_s \subseteq D_s$ by the commutativity of the square. Each $D_s$ is clopen, and the sets $D_s$ cover $Y$ because $f'$ is surjective. In a profinite set two disjoint closed sets lie in two disjoint clopen sets. With this fact, split each $g'^{-1}(t)$ into clopen sets $C_s$ with $Z_s \subseteq C_s$, one for each $s$ with $f'(s) = t$. Put $k = s$ on $C_s$. Then $k$ is locally constant, $f'(k(y)) = g'(y)$ because $C_s \subseteq D_s$, and $k(f(x)) = g(x)$ because $f(x) \in Z_{g(x)}$. $\square$

**Theorem (Light profinite sets are injective).** A nonempty light profinite set $S$ is injective in `Profinite`. It is also injective in `LightProfinite`.

*Proof.* By Section 2, $S = \lim_n S_n$ with finite discrete sets $S_n$ and surjective maps $p_n : S_{n+1} \to S_n$. Let $q_n : S \to S_n$ be the projections. Each $S_n$ is nonempty as an image of $S$. Let $f : X \to Y$ be injective and $g : X \to S$. Build continuous maps $k_n : Y \to S_n$ with $k_n \circ f = q_n \circ g$ and $p_n \circ k_{n+1} = k_n$. For $k_0$ apply the lemma with $T$ a point. For $k_{n+1}$ apply the lemma to the square with $f$, $f' = p_n$, $g$ replaced by $q_{n+1} \circ g$ and $g' = k_n$. It commutes because $k_n \circ f = q_n \circ g = p_n \circ q_{n+1} \circ g$. The maps $k_n$ are compatible, so they give $k : Y \to S$ with $q_n \circ k = k_n$. Then $q_n \circ k \circ f = q_n \circ g$ for all $n$, and $k \circ f = g$ by the uniqueness part of the limit. In `LightProfinite` a monomorphism is an injective map, so the same $k$ works there. $\square$

### Examples

**Example (The Cantor set as a limit of its projections).** Let $C = \{0, 1\}^{\mathbb{N}}$, a compact subset of $\prod_{i \in \mathbb{N}} \{0, 1\}$. For a finite $J$, the set $C_J = \{0,1\}^J$ has $2^{|J|}$ points. The theorem gives $C \cong \lim_J \{0, 1\}^J$. The clopen set $U = \{ x \mid x_0 = x_3 \}$ is $r_J^{-1}(V)$ for $J = \{0, 3\}$ and $V = \{(0,0), (1,1)\}$, as the theorem on clopen sets predicts.

**Example (The convergent sequence).** Let $e_n \in \{0,1\}^{\mathbb{N}}$ have a single $1$, at the place $n$, and let $C = \{ e_n \mid n \in \mathbb{N} \} \cup \{0\}$. The sequence $e_n$ converges to $0$, so $C$ is compact, and $C \cong \mathbb{N} \cup \{\infty\}$. For $J = \{0, \dots, m-1\}$, the set $C_J$ has $m + 1$ points: the images of $e_0, \dots, e_{m-1}$, and the zero family, which is the image of $0$ and of all $e_n$ with $n \geq m$. This is the sequential limit of the example of Section 2.

**Counterexample (A limit that is not cofiltered).** The product $\{0,1\} \times \{0,1\}$ is the limit of the two factors over a discrete category with two objects. The clopen set $\{(0,0), (1,1)\}$ is not the preimage of a subset of one factor. So the theorem on clopen sets needs a cofiltered index category.

**Counterexample (The empty set is not injective).** Let $f : \varnothing \to \ast$ be the map to a point and $g : \varnothing \to \varnothing$ the identity. A map $k : \ast \to \varnothing$ does not exist. So the theorem needs a nonempty $S$.

### The library around it

::: mathlib
`Profinite.exists_isClopen_of_cofiltered` · `Mathlib.Topology.Category.Profinite.CofilteredLimit`

For a cone `C` on a cofiltered `F : J ⥤ Profinite` with `hC : IsLimit C` and a clopen `U`, the lemma gives `j` and a clopen `V` with `U = C.π.app j ⁻¹' V`. The proof uses `TopCat.isTopologicalBasis_cofiltered_limit` as above, and `Profinite.exists_locallyConstant` of Section 2 follows from it.

<?decl Profinite.exists_isClopen_of_cofiltered?>
:::

- `CompHausLike.HasExplicitFiniteCoproducts`: the class that each finite family `X : α → CompHausLike P` has `HasProp P (Σ a, X a)`; it gives `CompHausLike.finiteCoproduct`.
- `CompHausLike.HasExplicitPullbacks`: the class that `HasProp P` holds for `{xy : X × Y | f xy.fst = g xy.snd}`; it gives `CompHausLike.pullback`.
- `CompHausLike.HasExplicitPullbacksOfInclusions`: the same condition only for `coprod.inl` and a map `f : Z ⟶ X ⨿ Y`. It follows from the two classes above, and it is the class that `Stonean` has.
- `CompHausLike.finitaryExtensive`: the corollary, with the condition on pullbacks along open embeddings as a hypothesis.
- `Profinite.indexFunctor`: for `hC : IsCompact C`, the functor `(Finset ι)ᵒᵖ ⥤ Profinite` with value `IndexFunctor.obj C (· ∈ J)` at `J`.
- `Profinite.indexCone`: the cone on `Profinite.indexFunctor hC` with point `C` and maps `IndexFunctor.π_app`.
- `Profinite.isIso_indexCone_lift`: the instance that the lift from `indexCone hC` to `Profinite.limitCone` is an isomorphism, proved by `CompHausLike.isIso_of_bijective` as above.
- `Profinite.asLimitindexConeIso`: the isomorphism of cones from `indexCone hC` to `Profinite.limitCone`.
- `Profinite.indexCone_isLimit`: the index cone is a limit cone. The proof of Nöbeling's theorem in Section 3 uses a cone of this kind.
- `Profinite.exists_lift_of_finite_of_mono_of_epi`: the lemma, for a `Mono` and an `Epi` of profinite sets. `Profinite.exists_lift_of_finite_of_injective_of_surjective` is the form for maps of spaces.
- `Profinite.injective_of_light`: the theorem in `Profinite`, as an instance `Injective (lightToProfinite.obj S)` for `[Nonempty S]`. The finite case is `Profinite.injective_of_finite`.
- `LightProfinite.injective`: the theorem in `LightProfinite`.

Common errors of a learner: The index functor needs a compact set `C` and the proof `hC`, not a profinite set. The pullback classes are classes on the property `P`, not on a category, so they are stated for `fun X ↦ TotallyDisconnectedSpace X` and not for `Profinite`. The injectivity instance needs `[Nonempty S]`.

### Exercises

1. (A) Show that $X \times_B Y$ is closed in $X \times Y$ when $B$ is Hausdorff. *Hint:* write it as a preimage of the diagonal.
2. (A) Show that a finite disjoint union of totally disconnected spaces is totally disconnected. *Hint:* a connected set meets only one summand.
3. (B) Let $C \subseteq \{0, 1\}^{\mathbb{N}}$ be closed. Show that every locally constant $h : C \to \mathbb{Z}$ is $h' \circ r_J$ for a finite $J$. *Hint:* $h$ has finitely many values, and each fibre is clopen.
4. (B) Show that a light profinite set has countably many clopen sets. *Hint:* a clopen set comes from a finite stage $S_n$.
5. (B) Let $A$ be a nonempty closed subset of a light profinite set $S$. Show that $A$ is a retract of $S$. *Hint:* apply injectivity of $A$ to the inclusion and the identity of $A$.
6. (C) Show directly that $\{0, 1\}^{\mathbb{N}}$ is injective in `Profinite`. *Hint:* a map to $\{0,1\}$ is a clopen set, and a clopen subset of a closed subspace $X \subseteq Y$ is the trace of a clopen subset of $Y$ by compactness.

### Notes and history

The classes of explicit limits and the index cone serve the condensed library: the coherent topology on these categories, and the proof of Nöbeling's theorem in Section 3. The proof of injectivity follows the notes of Kedlaya on condensed mathematics, which the source file cites. Mathlib uses the result in the proof that the free light condensed module on $\mathbb{N} \cup \{\infty\}$ is internally projective, `LightCondensed.internallyProjective_free_natUnionInfty`.

The Mathlib Authors of `CompHausLike.Limits` are Adam Topaz, Dagur Asgeirsson, Filippo A. E. Nuccio and Riccardo Brasca. `Profinite.Product` is by Dagur Asgeirsson, `Profinite.CofilteredLimit` by Adam Topaz, and `LightProfinite.Injective` by Lenny Taelman.

### Reference

<?reference?>
