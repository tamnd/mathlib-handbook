---
title: Proper actions and compact sets
kind: theory
modules:
  - Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
explains:
  E3: [MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty]
  E2: []
  E1: auto
families: []
requires: [V05, V13.C01, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Proper actions and compact sets

### Overview

Section 12 of this chapter defines a proper action of a topological group $G$ on a space $X$ by a condition on one map: the map $\theta(g, x) = (g \cdot x, x)$ from $G \times X$ to $X \times X$ is proper. Many texts on Lie groups and geometry use a different definition, with compact sets. For compact sets $K$ and $L$ of $X$, let $G_{K, L}$ be the set of the elements $g$ that move some point of $K$ into $L$. The action is proper in the classical sense when each set $G_{K, L}$ is compact. For a discrete group a compact set is finite, and the condition becomes the proper discontinuity of Section 9.

This section proves that the two definitions agree for a continuous action on a Hausdorff space $X$ for which $X \times X$ is compactly coherent. This covers each locally compact Hausdorff space and each metric space. One direction holds with no hypothesis on $X$. The other direction needs a test for proper maps by compact preimages, and this test is where the hypothesis on $X \times X$ enters. For a discrete group, the theorem gives the equivalence of proper discontinuity and properness, `properlyDiscontinuousSMul_iff_properSMul` of Section 4.

### Definitions

Throughout, $G$ is a topological group that acts on a topological space $X$, and $\theta : G \times X \to X \times X$ is the map $\theta(g, x) = (g \cdot x, x)$. The action is *continuous* when the map $(g, x) \mapsto g \cdot x$ is continuous. Then $\theta$ is continuous, since its two coordinates are continuous.

**Definition (Return sets).** For subsets $K$ and $L$ of $X$, the *return set* is
$$G_{K, L} = \{ g \in G : g K \cap L \ne \emptyset \}.$$

The name says what the set measures: the elements of $G$ that bring a point of $K$ back into $L$. Two first properties follow from the definition. The set $G_{K, L}$ grows with $K$ and with $L$. The inverse of an element of $G_{K, L}$ is in $G_{L, K}$, since $g x = y$ gives $g^{-1} y = x$. The stabilizer $G_x$ of a point is the return set $G_{\{x\}, \{x\}}$. The link with the map $\theta$ is the identity
$$G_{K, L} = \operatorname{pr}_G \bigl( \theta^{-1}(L \times K) \bigr),$$
because $(g, x) \in \theta^{-1}(L \times K)$ means $x \in K$ and $g \cdot x \in L$.

**Definition (Compactly coherent space).** A space $Y$ is *compactly coherent* when a set $F \subseteq Y$ is closed as soon as $F \cap C$ is closed in $C$ for each compact set $C \subseteq Y$.

Volume 13, Chapter 5, Section 6 treats these spaces. Each weakly locally compact space and each sequential space is compactly coherent. So for a locally compact Hausdorff space $X$ the product $X \times X$ is compactly coherent, because it is locally compact, and for a metric space $X$ the product $X \times X$ is metric, so it is first countable and sequential.

::: mathlib
`CompactlyCoherentSpace` · `Mathlib.Topology.Compactness.CompactlyCoherentSpace`

The class `CompactlyCoherentSpace X`, with the test `CompactlyCoherentSpace.isClosed_iff` for closed sets. The instances `CompactlyCoherentSpace.of_weaklyLocallyCompactSpace` and `CompactlyCoherentSpace.of_sequentialSpace` give the two main cases. Mathlib has no name for the return set: the statements write it as `{g : G | (g • U ∩ V).Nonempty}`.

<?decl CompactlyCoherentSpace?>
:::

### Theorems and proofs

The proof uses a test for proper maps. Recall from Volume 13, Chapter 5, Section 1, that a map is proper if and only if it is continuous and closed and has compact fibres. This is a standard result of general topology, outside the subject of this volume. Lemma (Proper maps are closed) of Section 12 proves one part of it.

**Lemma (Proper maps by compact preimages).** Let $Y$ be a Hausdorff space that is compactly coherent, and let $f : Z \to Y$ be continuous. If $f^{-1}(C)$ is compact for each compact set $C \subseteq Y$, then $f$ is proper.

*Proof.* Each fibre $f^{-1}(y)$ is compact, as the preimage of the compact set $\{y\}$. It remains to show that $f$ is closed. Let $F \subseteq Z$ be closed. By coherence, it is enough to show that $f(F) \cap C$ is closed in $C$ for each compact $C \subseteq Y$. Now $f(F) \cap C = f(F \cap f^{-1}(C))$. The set $F \cap f^{-1}(C)$ is a closed subset of the compact set $f^{-1}(C)$, so it is compact, and its image under the continuous map $f$ is compact. A compact subset of the Hausdorff space $Y$ is closed in $Y$, so it is closed in $C$. So $f$ is continuous, closed, and has compact fibres, and it is proper. $\square$

::: mathlib
`isProperMap_iff_isCompact_preimage` · `Mathlib.Topology.Maps.Proper.CompactlyGenerated`

The statement `IsProperMap f ↔ Continuous f ∧ ∀ ⦃K⦄, IsCompact K → IsCompact (f ⁻¹' K)`, for `[T2Space Y]` and `[CompactlyCoherentSpace Y]`. The direction from left to right is `IsProperMap.isCompact_preimage`, which holds with no hypothesis on $Y$. The general test of the proof is `isProperMap_iff_isClosedMap_and_compact_fibers`.

<?decl isProperMap_iff_isCompact_preimage?>
:::

**Theorem (Proper actions and return sets).** Let $G$ be a topological group that acts continuously on a Hausdorff space $X$, and let $X \times X$ be compactly coherent. Then the action is proper if and only if the return set $G_{K, L}$ is compact for all compact sets $K, L \subseteq X$.

*Proof.* Suppose first that the action is proper, and let $K$ and $L$ be compact. The set $L \times K$ is compact, as a product of two compact sets (Volume 13, Chapter 5). The map $\theta$ is proper, so the preimage $\theta^{-1}(L \times K)$ is compact. The projection $\operatorname{pr}_G$ is continuous, so the image $G_{K, L}$ of this set is compact, by the identity of the definitions. This direction uses no hypothesis on $X$.

Conversely, suppose that each return set of two compact sets is compact. The map $\theta$ is continuous, since the action is continuous. The space $X \times X$ is Hausdorff, as a product of Hausdorff spaces, and it is compactly coherent by hypothesis. By the lemma, it is enough to show that $\theta^{-1}(C)$ is compact for each compact set $C \subseteq X \times X$. Let $U = \operatorname{pr}_1(C)$ and $V = \operatorname{pr}_2(C)$. These sets are compact, as continuous images of $C$, and $C \subseteq U \times V$.

First, $\theta^{-1}(U \times V) \subseteq G_{V, U} \times V$. Indeed, if $(g \cdot x, x) \in U \times V$, then $x \in V$ and $g \cdot x \in g V \cap U$, so $g \in G_{V, U}$. The set $G_{V, U} \times V$ is compact, as a product of two compact sets. Second, $\theta^{-1}(C)$ is closed: $C$ is a compact subset of a Hausdorff space, so it is closed, and $\theta$ is continuous. So $\theta^{-1}(C)$ is a closed subset of the compact set $G_{V, U} \times V$, and it is compact. $\square$

::: mathlib
`MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty` · `Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated`

The statement `ProperSMul G X ↔ ∀ {U V : Set X}, IsCompact U → IsCompact V → IsCompact {g | (g • U ∩ V).Nonempty}`, under `[ContinuousSMul G X]`, `[T2Space X]` and `[CompactlyCoherentSpace (X × X)]`. The first direction alone is `ProperSMul.isCompact_setOfPred_inter_nonempty`, with no hypothesis on $X$. The additive form is `AddAction.properVAdd_iff_isCompact_setOfPred_inter_nonempty`.

<?decl MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty?>
<?decl ProperSMul.isCompact_setOfPred_inter_nonempty?>
:::

Let $G$ be discrete, and let each map $x \mapsto g \cdot x$ be continuous. Then the action is continuous: the sets $\{g\} \times X$ are open and cover $G \times X$, and the action is continuous on each of them. A compact subset of a discrete space is finite. So the condition of the theorem says that each return set $G_{K, L}$ of two compact sets is finite, and this is the definition of a properly discontinuous action in Section 9. So for a discrete group, under the hypotheses on $X$ of the theorem, an action is properly discontinuous if and only if it is proper. Section 4 lists this result as `properlyDiscontinuousSMul_iff_properSMul`.

### Examples

**Example (Translations of the line).** Let $\mathbb{Z}$ act on $\mathbb{R}$ by $n \cdot x = x + n$. Let $K$ and $L$ be compact, with $K \subseteq [-a, a]$ and $L \subseteq [-b, b]$. If $n + x \in L$ for some $x \in K$, then $|n| \le |n + x| + |x| \le a + b$. So $G_{K, L}$ is a subset of the finite set $\{n : |n| \le a + b\}$, and it is compact. The space $\mathbb{R}$ is a metric space, so the theorem applies, and the action is proper. The orbit space is the circle $\mathbb{R}/\mathbb{Z}$, which is Hausdorff, as the main theorem of Section 12 says.

**Example (Compact groups).** Let $G$ be a compact group that acts continuously on a Hausdorff space $X$. For compact $K$ and $L$, the set $\theta^{-1}(L \times K)$ is closed in $G \times X$ and is contained in $G \times K$, which is compact. So it is compact, and its projection $G_{K, L}$ is compact. If $X \times X$ is compactly coherent, the action is proper. For example, the rotations of the circle group act properly on $\mathbb{R}^2$, and the orbit space is the half line $[0, \infty)$ of the radii.

**Counterexample (Scaling of the line).** Let the group $\mathbb{R}^{\times}$ of nonzero reals act on $\mathbb{R}$ by multiplication, $t \cdot x = t x$. The action is continuous. Let $K = L = [-1, 1]$. Each $t$ maps $0 \in K$ to $0 \in L$, so $G_{K, L} = \mathbb{R}^{\times}$. This set is not compact, since it is not bounded. So the action is not proper. The orbit space confirms this: the orbits are $\{0\}$, $(0, \infty)$ and $(-\infty, 0)$, and each open set that contains the orbit $\{0\}$ meets the two other orbits, so the orbit space is not Hausdorff.

**Counterexample (An irrational rotation).** Let $\alpha$ be irrational, and let $\mathbb{Z}$ act on the circle $\mathbb{R}/\mathbb{Z}$ by $n \cdot x = x + n\alpha$. The circle is compact, so $K = L = \mathbb{R}/\mathbb{Z}$ is allowed, and $G_{K, L} = \mathbb{Z}$ is infinite. So the action is not proper, although each orbit is infinite and the action is free. By the theorem of Kronecker in Section 3, each orbit is dense, so each open set of the orbit space that is not empty is the whole orbit space.

### The library around it

The module `Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated` has two results. The first is the theorem of this section. The second is `properlyDiscontinuousSMul_iff_properSMul` for discrete groups, with the additive form `properlyDiscontinuousVAdd_iff_properVAdd`. Its proof rewrites the theorem with `isCompact_iff_finite` and the test `properlyDiscontinuousSMul_iff` of Section 9.

The test with return sets is often the easiest way to show that a given action is proper. The other tests are in Section 4 and Section 12: the definition `ProperSMul.isProperMap_smul_pair`, the test with ultrafilters, and the instances for the actions of closed subgroups. For an action on a metric space, the hypothesis `CompactlyCoherentSpace (X × X)` comes from the instance `CompactlyCoherentSpace.of_sequentialSpace`, and for a locally compact space from `CompactlyCoherentSpace.of_weaklyLocallyCompactSpace`. A proof does not need to give this hypothesis by hand in these cases.

### Exercises

1. (A) Let $\mathbb{Z}^2$ act on $\mathbb{R}^2$ by translation, and let $K = L = [0, 1]^2$. Find $G_{K, L}$.
2. (A) Let the action of $G$ on $X$ be proper. Show that each stabilizer $G_x$ is compact, with return sets.
3. (B) Show that the group $(0, \infty)$ under multiplication acts properly on $\mathbb{R}^2 \setminus \{0\}$ by $t \cdot v = t v$, and that the orbit space is homeomorphic to the circle.
4. (B) Let $\mathbb{Z}$ act on $\mathbb{R}^2 \setminus \{0\}$ by $n \cdot (x, y) = (2^n x, 2^{-n} y)$. Show that the action is free, and that it is not proper. *Hint:* take $K = \{(1, t) : 0 \le t \le 1\}$ and $L = \{(s, 1) : 0 \le s \le 1\}$.
5. (B) Let $G$ act continuously on a Hausdorff space $X$, and let $K, L \subseteq X$ be compact. Show that $G_{K, L}$ is closed in $G$.
6. (C) Let $G$ act properly on a locally compact Hausdorff space $X$, and let $x \in X$. Show that the orbit map $g \mapsto g \cdot x$ from $G$ to $X$ is a proper map, and deduce that each orbit $G \cdot x$ is closed in $X$.

### Notes and history

The definition of a proper action by the map $(g, x) \mapsto (g \cdot x, x)$ is the definition of Bourbaki, in the chapter on topological groups of the book General Topology. The definition by compact sets is the usual one in the theory of Lie groups and of discrete groups, for example for the action of a discrete group on a manifold or on the hyperbolic plane. The two agree for locally compact Hausdorff spaces, and this section proves them equal under the weaker condition of compact coherence, as Mathlib does.

### Reference

<?reference?>
