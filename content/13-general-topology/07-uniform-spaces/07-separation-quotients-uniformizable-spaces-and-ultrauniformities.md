---
title: Separation quotients, uniformizable spaces and non-archimedean uniformities
kind: theory
modules:
  - Mathlib.Topology.UniformSpace.Basic
  - Mathlib.Topology.UniformSpace.Separation
  - Mathlib.Topology.UniformSpace.Compact
  - Mathlib.Topology.UniformSpace.OfCompactT2
  - Mathlib.Topology.UniformSpace.Uniformizable
  - Mathlib.Topology.UniformSpace.Ultra.Basic
explains:
  E2: [UniformSpace.comap, SeparationQuotient.instUniformSpace, SeparationQuotient.uniformity_eq, SeparationQuotient.comap_mk_uniformity, SeparationQuotient.lift', SeparationQuotient.uniformContinuous_lift', SeparationQuotient.map, SeparationQuotient.uniformContinuous_map, compactSpace_uniformity, uniformSpaceOfCompactR1, UniformSpace.toCompletelyRegularSpace, CompletelyRegularSpace.exists_uniformSpace, CompletelyRegularSpace.of_exists_uniformSpace, IsUltraUniformity, TopologicalSpace.isTopologicalBasis_clopens]
  E1: auto
lower:
  UniformSpace.comap: "the pullback of a uniformity along a map, a construction step; its only fact used here is that it induces the induced topology, UniformSpace.toTopologicalSpace_comap"
  SeparationQuotient.instUniformSpace: "the instance that puts the pushforward uniformity on the separation quotient; its content is the statement SeparationQuotient.uniformity_eq"
  SeparationQuotient.uniformity_eq: "a definitional equation that unfolds the uniformity of the separation quotient as a pushforward filter"
  SeparationQuotient.comap_mk_uniformity: "the companion of SeparationQuotient.uniformity_eq: the pullback of the quotient uniformity is the old one, proved by one saturation argument"
  SeparationQuotient.lift': "a total version of the factorization through the separation quotient, with a junk value for maps that are not uniformly continuous"
  SeparationQuotient.uniformContinuous_lift': "the API fact that makes SeparationQuotient.lift' a morphism of uniform spaces, with a two case proof"
  SeparationQuotient.map: "the action of the separation quotient on maps, defined from SeparationQuotient.lift'"
  SeparationQuotient.uniformContinuous_map: "a direct corollary of SeparationQuotient.uniformContinuous_lift'"
  compactSpace_uniformity: "a restatement of nhdsSet_diagonal_eq_uniformity with the neighbourhood filter of the diagonal written as a supremum"
  uniformSpaceOfCompactR1: "a construction, not an instance; its one hard axiom is the composition axiom proved here in a short compactness argument"
  UniformSpace.toCompletelyRegularSpace: "one half of completelyRegularSpace_iff_exists_uniformSpace of Section 3; the proof repeats the construction of the lemma of Urysohn with entourages"
  CompletelyRegularSpace.exists_uniformSpace: "the other half of completelyRegularSpace_iff_exists_uniformSpace of Section 3, a two line pullback from the Stone-Cech compactification"
  CompletelyRegularSpace.of_exists_uniformSpace: "a restatement of the instance UniformSpace.toCompletelyRegularSpace for a topology given together with a uniformity"
  IsUltraUniformity: "a class with one field, a basis of symmetric transitive entourages; the volume treats ultrametric spaces through metric examples, not through this class"
  TopologicalSpace.isTopologicalBasis_clopens: "a one line consequence of the clopen balls of Section 3, UniformSpace.isClopen_ball_of_isSymm_of_isTrans_of_mem_uniformity"
families: []
requires: [V04, V13.C01, V13.C02, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Separation quotients, uniformizable spaces and non-archimedean uniformities

### Overview

Section 3 lists the constructions of uniform spaces in the library. This section proves the facts behind four of them. First, the pullback of a uniformity along a map gives the induced topology. Second, the separation quotient of a uniform space has a uniformity, and the uniformly continuous maps to $T_0$ spaces factor through it. Third, a compact $R_1$ space has exactly one uniformity, the neighbourhood filter of the diagonal. Fourth, a topology comes from a uniformity if and only if it is completely regular. At the end, the section treats the non-archimedean uniformities, whose spaces have a basis of clopen sets.

The proofs use one tool many times. For an entourage $V$ there is a symmetric entourage $W$ with $W \circ W \circ W \subseteq V$. Section 1 proves this, and Section 2 uses it in the same way.

### Definitions

**Definition (Pullback of a uniformity).** Let $f : X \to Y$ be a map and let $\mathcal{U}_Y$ be a uniformity on $Y$. The pullback uniformity on $X$ is the filter of sets $V \subseteq X \times X$ that contain $(f \times f)^{-1}(W)$ for some $W \in \mathcal{U}_Y$.

It is the coarsest uniformity on $X$ that makes $f$ uniformly continuous. A subspace of a uniform space has the pullback along the inclusion.

::: mathlib
`UniformSpace.comap` · `Mathlib.Topology.UniformSpace.Basic`

The pullback uniformity. Its uniformity is the filter pullback, `uniformity_comap`, and the map is uniformly continuous for it, `uniformContinuous_comap`.

<?decl UniformSpace.comap?>
:::

**Definition (Uniformity of the separation quotient).** Let $X$ be a uniform space and let $q : X \to X/{\sim}$ be the map to the separation quotient of Chapter 4. The uniformity of $X/{\sim}$ is the image filter $(q \times q)(\mathcal{U}_X)$: a set $V$ is an entourage if $(q \times q)^{-1}(V) \in \mathcal{U}_X$.

The definition makes $q$ uniformly continuous, and Proposition 2 below shows that $q$ loses no uniform information.

::: mathlib
`SeparationQuotient.instUniformSpace` · `Mathlib.Topology.UniformSpace.Separation`

The instance on `SeparationQuotient X`. Its proof of the composition axiom is the saturation argument of Proposition 2.

<?decl SeparationQuotient.instUniformSpace?>
:::

**Definition (Factorization through the separation quotient).** Let $Y$ be a $T_0$ uniform space and $f : X \to Y$ a map. If $f$ is uniformly continuous, then $\bar f : X/{\sim} \to Y$ is the map with $\bar f(q(x)) = f(x)$. If $f$ is not uniformly continuous, the library sets $\bar f$ to a constant map. For a map $f : X \to Y$ between uniform spaces, $\mathrm{map}(f) : X/{\sim} \to Y/{\sim}$ is the factorization of $q \circ f$.

The constant junk value makes the factorization a total function with no hypothesis, and the lemmas add the hypothesis only where they need it.

::: mathlib
`SeparationQuotient.lift'` · `Mathlib.Topology.UniformSpace.Separation`

The factorization. The equation `SeparationQuotient.lift'_mk` needs the uniform continuity of `f`.

<?decl SeparationQuotient.lift'?>
:::

::: mathlib
`SeparationQuotient.map` · `Mathlib.Topology.UniformSpace.Separation`

The action on maps. The equation `SeparationQuotient.map_mk` needs uniform continuity, and `SeparationQuotient.map_unique` gives uniqueness.

<?decl SeparationQuotient.map?>
:::

**Definition (Uniformity of a compact space).** Let $X$ be a compact $R_1$ space. Its uniformity is the filter $\mathcal{N}(\Delta)$ of neighbourhoods of the diagonal $\Delta \subseteq X \times X$.

Theorem 5 below shows that this filter satisfies the axioms. With Proposition 4, it is the only uniformity of a compact space that gives its topology.

::: mathlib
`uniformSpaceOfCompactR1` · `Mathlib.Topology.UniformSpace.OfCompactT2`

The uniformity of a compact $R_1$ space. It is a definition and not an instance, because an instance would make the search for a uniformity loop.

<?decl uniformSpaceOfCompactR1?>
:::

**Definition (Non-archimedean uniformity).** A uniformity on $X$ is non-archimedean if the symmetric transitive entourages form a basis of it. An entourage $V$ is transitive if $V \circ V \subseteq V$, that is, if $V$ is an equivalence relation when it is also symmetric and contains the diagonal.

The uniformity of an ultrametric space is the main example: the sets $\{d < \varepsilon\}$ are transitive by the strong triangle inequality.

::: mathlib
`IsUltraUniformity` · `Mathlib.Topology.UniformSpace.Ultra.Basic`

The class of non-archimedean uniformities. The constructor `IsUltraUniformity.mk_of_hasBasis` takes any basis of symmetric transitive entourages.

<?decl IsUltraUniformity?>
:::

### Theorems and proofs

**Proposition 1 (Topology of a pullback).** Let $f : X \to Y$ be a map to a uniform space. The topology of the pullback uniformity on $X$ is the topology induced by $f$.

*Proof.* For the pullback uniformity, the sets $\{y : (x, y) \in (f \times f)^{-1}(W)\} = f^{-1}(W[f(x)])$ with $W \in \mathcal{U}_Y$ form a basis of the neighbourhoods of $x$. The balls $W[f(x)]$ form a basis of the neighbourhoods of $f(x)$ in $Y$. So the neighbourhoods of $x$ are the preimages of the neighbourhoods of $f(x)$, and these are the neighbourhoods of $x$ for the induced topology. $\square$

The library states Proposition 1 as `UniformSpace.toTopologicalSpace_comap`.

**Proposition 2 (Uniformity of the separation quotient).** Let $X$ be a uniform space and $q : X \to X/{\sim}$ the quotient map.

1. The sets $(q \times q)(W)$ with $W \in \mathcal{U}_X$ form a basis of a uniformity on $X/{\sim}$.
2. The preimage of this uniformity under $q \times q$ is $\mathcal{U}_X$.

*Proof.* Two inseparable points $x$ and $x'$ satisfy $(x, x') \in W$ for each entourage $W$, by `inseparable_iff_ker_uniformity`. Let $V$ be an entourage, and $W$ an entourage with $W \circ W \circ W \subseteq V$. If $q(x) = q(x')$, $q(y) = q(y')$ and $(x', y') \in W$, then $(x, x')$, $(x', y')$ and $(y', y)$ lie in $W$, so $(x, y) \in V$. So $(q \times q)^{-1}((q \times q)(W)) \subseteq V$. This gives part 2, and the same argument with one middle point gives the composition axiom of part 1. For the topology, the pullback of the neighbourhoods of $q(x)$ is $\mathcal{N}(x)$ for the quotient topology and, by part 2, also for the new uniformity, and the pullback along the surjection $q$ is injective on filters. $\square$

::: mathlib
`SeparationQuotient.uniformity_eq` · `Mathlib.Topology.UniformSpace.Separation`

The uniformity of the quotient is the image filter. The proof is `rfl`, because the instance defines it so.

<?decl SeparationQuotient.uniformity_eq?>
:::

::: mathlib
`SeparationQuotient.comap_mk_uniformity` · `Mathlib.Topology.UniformSpace.Separation`

Part 2 of Proposition 2.

<?decl SeparationQuotient.comap_mk_uniformity?>
:::

**Proposition 3 (Factorization).** Let $Y$ be a $T_0$ uniform space. For each map $f : X \to Y$, the factorization $\bar f : X/{\sim} \to Y$ is uniformly continuous. For each map $f : X \to Y$ between uniform spaces, $\mathrm{map}(f)$ is uniformly continuous.

*Proof.* If $f$ is uniformly continuous, then it is continuous, so it maps inseparable points to inseparable points, which are equal in the $T_0$ space $Y$. So $\bar f$ is well defined. A map $g$ on $X/{\sim}$ is uniformly continuous if and only if $g \circ q$ is, because the uniformity of $X/{\sim}$ is the image filter. Since $\bar f \circ q = f$, the map $\bar f$ is uniformly continuous. If $f$ is not uniformly continuous, $\bar f$ is constant. The second claim is the first one for $q \circ f$, because $Y/{\sim}$ is $T_0$. $\square$

::: mathlib
`SeparationQuotient.uniformContinuous_lift'` · `Mathlib.Topology.UniformSpace.Separation`

The first claim. It has no hypothesis on `f`, because of the junk value.

<?decl SeparationQuotient.uniformContinuous_lift'?>
:::

::: mathlib
`SeparationQuotient.uniformContinuous_map` · `Mathlib.Topology.UniformSpace.Separation`

The second claim.

<?decl SeparationQuotient.uniformContinuous_map?>
:::

**Proposition 4 (Uniformity of a compact space).** Let $X$ be a compact uniform space. Then $\mathcal{U}_X = \mathcal{N}(\Delta)$, and $\mathcal{N}(\Delta)$ is the supremum of the filters $\mathcal{N}((x, x))$ for $x \in X$.

*Proof.* Each entourage is a neighbourhood of the diagonal. Conversely, let $O$ be an open neighbourhood of $\Delta$, and suppose that no entourage lies in $O$. Then the filter $\mathcal{U}_X \sqcap \mathcal{P}((X \times X) \setminus O)$ is proper, and the compact space $X \times X$ gives a cluster point $(x, y) \notin O$. The point $(x, y)$ lies in the closure of each entourage, so $x$ and $y$ are inseparable, so $(x, y)$ is inseparable from $(y, y) \in O$, and the open set $O$ contains $(x, y)$. This is a contradiction. The second claim holds for the neighbourhoods of any set. $\square$

::: mathlib
`compactSpace_uniformity` · `Mathlib.Topology.UniformSpace.Compact`

The equation $\mathcal{U}_X = \sup_x \mathcal{N}((x, x))$. The form with $\mathcal{N}(\Delta)$ is `nhdsSet_diagonal_eq_uniformity`, and `unique_uniformity_of_compact` of Section 3 follows from it.

<?decl compactSpace_uniformity?>
:::

**Theorem 5 (Existence for compact spaces).** Let $X$ be a compact $R_1$ space. Then $\mathcal{N}(\Delta)$ is a uniformity on $X$, and its topology is the topology of $X$.

*Proof.* The filter $\mathcal{N}(\Delta)$ contains the diagonal, and it is symmetric because the swap of coordinates is a homeomorphism that fixes $\Delta$. The main step is the composition axiom: for each $V \in \mathcal{N}(\Delta)$ there is $W \in \mathcal{N}(\Delta)$ with $W \circ W \subseteq V$.

Suppose that this fails for $V$. Then the sets $(W \circ W) \setminus V$ with $W \in \mathcal{N}(\Delta)$ generate a proper filter, and compactness gives a cluster point $(x, y)$. The point $(x, y)$ is not in the interior of $V$. If $x$ and $y$ were inseparable, then $(x, y)$ would be inseparable from $(y, y)$, which is in the interior of $V$. So $x$ and $y$ are not inseparable.

A compact $R_1$ space is regular (Chapter 5). So there are closed neighbourhoods $V_1$ of $x$ and $V_2$ of $y$, and disjoint open sets $U_1 \supseteq V_1$ and $U_2 \supseteq V_2$. Let $U_3$ be the complement of $V_1 \cup V_2$, and let $W = (U_1 \times U_1) \cup (U_2 \times U_2) \cup (U_3 \times U_3)$. Each point lies in $V_1$, in $V_2$ or in $U_3$, so $W$ is an open neighbourhood of $\Delta$. Since $(x, y)$ is a cluster point, $V_1 \times V_2$ meets $W \circ W$: there are $u \in V_1$, $v \in V_2$ and $w$ with $(u, w) \in W$ and $(w, v) \in W$. The point $u$ is in $U_1$ and not in $U_2 \cup U_3$, so $w \in U_1$. In the same way $w \in U_2$. This contradicts $U_1 \cap U_2 = \emptyset$.

For the topology, the ball of $V \in \mathcal{N}(\Delta)$ at $x$ is a neighbourhood of $x$. Conversely, let $N$ be an open neighbourhood of $x$. Each $y \notin N$ is not inseparable from $x$, so the $R_1$ axiom gives an open set that contains $y$ and misses $x$. Let $B$ be the union of these open sets. Then $V = (B \times B) \cup (N \times N)$ is an open neighbourhood of $\Delta$, and $V[x] = N$ because $x \notin B$. $\square$

::: mathlib
`uniformSpaceOfCompactR1` · `Mathlib.Topology.UniformSpace.OfCompactT2`

The proof of the composition axiom in the source follows the argument above, with `disjoint_nested_nhds_of_not_inseparable` for the four sets $U_1$, $V_1$, $U_2$, $V_2$.

<?decl uniformSpaceOfCompactR1?>
:::

**Proposition 6 (Uniform spaces are completely regular).** Let $X$ be a uniform space, $F \subseteq X$ a closed set and $x \notin F$. There is a continuous $f : X \to [0, 1]$ with $f(x) = 0$ and $f = 1$ on $F$.

*Proof idea.* Choose an entourage $V$ with $V[x] \cap F = \emptyset$. Choose entourages $V = W_0 \supseteq W_1 \supseteq W_2 \supseteq \cdots$ with $W_{n+1} \circ W_{n+1} \circ W_{n+1} \subseteq W_n$. The balls of the compositions of the $W_n$ at $x$ give, for each dyadic rational $r \in (0, 1]$, an open set $U_r$ with the closure of $U_r$ inside $U_s$ for $r < s$, and $U_1 = V[x]$. The function $f(y) = \inf \{r : y \in U_r\}$, with $f(y) = 1$ off $U_1$, is continuous, as in the proof of the lemma of Urysohn. See Kelley, *General Topology*, Chapter 6. $\square$

::: mathlib
`UniformSpace.toCompletelyRegularSpace` · `Mathlib.Topology.UniformSpace.Uniformizable`

The instance. The source reuses the structure `Urysohns.CU` of the lemma of Urysohn, with pairs of sets $C \subseteq U$ where $C$ is the closure of a ball and $U$ contains a larger ball.

<?decl UniformSpace.toCompletelyRegularSpace?>
:::

**Proposition 7 (Completely regular spaces are uniformizable).** Let $X$ be a completely regular space. Then there is a uniformity on $X$ whose topology is the topology of $X$.

*Proof.* Let $\iota : X \to \beta X$ be the map to the Stone-Čech compactification of Chapter 5. The space $\beta X$ is compact and Hausdorff, so Theorem 5 gives it a uniformity. Take its pullback along $\iota$. By Proposition 1, its topology is the topology induced by $\iota$. This induced topology is coarser than the topology of $X$, because $\iota$ is continuous. It is finer, because each continuous $g : X \to [0, 1]$ factors as $\hat g \circ \iota$, and the topology of a completely regular space is the coarsest topology that makes these maps $g$ continuous. $\square$

::: mathlib
`CompletelyRegularSpace.exists_uniformSpace` · `Mathlib.Topology.UniformSpace.Uniformizable`

The proof term is `uniformSpaceOfCompactR1.comap stoneCechUnit`, with `isInducing_stoneCechUnit` for the topology.

<?decl CompletelyRegularSpace.exists_uniformSpace?>
:::

**Corollary 8.** A topological space whose topology comes from a uniformity is completely regular. So a topology comes from a uniformity if and only if it is completely regular.

*Proof.* The first claim is Proposition 6. The second claim combines it with Proposition 7. $\square$

::: mathlib
`CompletelyRegularSpace.of_exists_uniformSpace` · `Mathlib.Topology.UniformSpace.Uniformizable`

The first claim, for a topology `t` and a uniformity `u` with `u.toTopologicalSpace = t`. The equivalence is `completelyRegularSpace_iff_exists_uniformSpace` of Section 3.

<?decl CompletelyRegularSpace.of_exists_uniformSpace?>
:::

**Proposition 9 (Non-archimedean spaces are zero-dimensional).** Let $X$ be a uniform space with a non-archimedean uniformity. Then the clopen subsets of $X$ form a basis of its topology.

*Proof.* Let $N$ be a neighbourhood of $x$. Choose a symmetric transitive entourage $V$ with $V[x] \subseteq N$. The ball $V[x]$ contains $x$, and Section 3 shows that it is clopen. So each neighbourhood of each point contains a clopen neighbourhood of the point, and the clopen sets, which are open, form a basis. $\square$

::: mathlib
`TopologicalSpace.isTopologicalBasis_clopens` · `Mathlib.Topology.UniformSpace.Ultra.Basic`

The basis of clopen sets. The local form is `UniformSpace.nhds_basis_clopens`.

<?decl TopologicalSpace.isTopologicalBasis_clopens?>
:::

### Examples

**Example 1 (A pseudometric and its quotient).** On $\mathbb{R}^2$ take the pseudometric $d(x, y) = |x_1 - y_1|$. Two points are inseparable if and only if they have the same first coordinate. The separation quotient is $\mathbb{R}$ with its usual uniformity, and Proposition 2 says that the entourages of $\mathbb{R}^2$ are exactly the preimages of the entourages of $\mathbb{R}$. The projection $(x_1, x_2) \mapsto x_1$ is the factorization of Proposition 3 for the uniformly continuous map $q$.

**Example 2 (The unit interval).** The interval $[0, 1]$ is compact and Hausdorff, so it has exactly one uniformity that gives its topology. The metric uniformity is this one. So the open neighbourhoods of the diagonal are entourages: for each such neighbourhood $O$ there is $\delta > 0$ with $\{(x, y) : |x - y| < \delta\} \subseteq O$. Exercise 4 turns this fact into the theorem of Heine of Section 1.

**Example 3 (A space with no uniformity).** A regular space that is not completely regular has no uniformity that gives its topology, by Corollary 8. Such spaces exist; the Tychonoff corkscrew in Steen and Seebach, *Counterexamples in Topology*, is one. So uniform spaces are a proper subclass of the regular spaces.

**Example 4 (Ultrametric spaces).** Let $X$ be a metric space with $d(x, z) \le \max(d(x, y), d(y, z))$ for all $x, y, z$. For each $\varepsilon > 0$ the relation $d(x, y) < \varepsilon$ is symmetric and transitive, and these relations form a basis of the uniformity. So the uniformity is non-archimedean, and by Proposition 9 the open balls are clopen and form a basis. The $p$-adic numbers are the main example.

### The library around it

- `UniformSpace.toTopologicalSpace_comap`: Proposition 1, the topology of a pullback.
- `uniformity_comap`: the uniformity of a pullback is the filter pullback.
- `SeparationQuotient.uniformContinuous_mk`: the quotient map is uniformly continuous.
- `SeparationQuotient.uniformContinuous_lift`: the factorization of a map that is constant on the classes is uniformly continuous if and only if the map is.
- `SeparationQuotient.lift'_mk` and `SeparationQuotient.map_mk`: the defining equations, under uniform continuity.
- `SeparationQuotient.map_unique`: the uniqueness of the induced map.
- `nhdsSet_diagonal_eq_uniformity`: Proposition 4 with $\mathcal{N}(\Delta)$.
- `isInducing_stoneCechUnit`: the map to the Stone-Čech compactification of a completely regular space is inducing.
- `IsUltraUniformity.mk_of_hasBasis`: a basis of symmetric transitive entourages gives the class.
- `IsUltraUniformity.separationQuotient_iff`: the class passes to the separation quotient and back.

### Exercises

1. (A) Let $f : X \to Y$ and $g : Y \to Z$ be maps and $\mathcal{U}_Z$ a uniformity on $Z$. Show that the pullback of $\mathcal{U}_Z$ along $g \circ f$ is the pullback along $f$ of the pullback along $g$.

2. (B) Show that the separation quotient of a uniform space is $T_0$, and so Hausdorff. Use Proposition 2 and the regularity of uniform spaces.

3. (A) Let $f : X \to Y$ be uniformly continuous. Show that $\mathrm{map}(f) \circ q_X = q_Y \circ f$, and that $\mathrm{map}(g \circ f) = \mathrm{map}(g) \circ \mathrm{map}(f)$ for uniformly continuous $g$.

4. (B) Use Proposition 4 to show that a continuous map from a compact uniform space to a uniform space is uniformly continuous. Compare with the theorem of Heine of Section 1.

5. (A) Show that the discrete uniformity, in which the diagonal is an entourage, is non-archimedean. Describe the clopen basis of Proposition 9 for it.

6. (A) Let $X$ be a non-archimedean uniform space and $f : Y \to X$ a map. Show that the pullback uniformity on $Y$ is non-archimedean.

### Notes and history

The pullback, the quotient by inseparability and the uniformity of a compact space are in Bourbaki, *General Topology*, Chapter II. The characterization of uniformizable spaces as the completely regular spaces is in the work of André Weil on uniform spaces. The Mathlib proof of Proposition 6 adapts the construction of the lemma of Urysohn, and the proof of Proposition 7 goes through the Stone-Čech compactification instead of the usual family of pseudometrics. The non-archimedean uniformities are the uniform form of the ultrametric spaces of number theory.

### Reference

<?reference?>
