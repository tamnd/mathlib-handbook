---
title: Proper actions
kind: theory
modules:
  - Mathlib.Topology.Algebra.ProperAction.Basic
explains:
  E3: [ProperSMul, t2Space_quotient_mulAction_of_properSMul]
  E2: [t2Space_of_properSMul_of_t1Group]
  E1: auto
lower:
  t2Space_of_properSMul_of_t1Group: "a corollary of the closedness of the proper map in ProperSMul, by the argument of t2Space_quotient_mulAction_of_properSMul applied to the closed set of pairs with first coordinate 1"
families: []
requires: [V05, V13.C01, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Proper actions

### Overview

Many spaces of geometry are orbit spaces $X/G$ of a group action. The circle is $\mathbb{R}/\mathbb{Z}$, a torus is $\mathbb{R}^n/\mathbb{Z}^n$, and a homogeneous space is a quotient $G/H$. An orbit space can be a bad space: the orbit space $\mathbb{R}/\mathbb{Q}$ has the trivial topology (Section 3 of this chapter). A good condition on the action must exclude such cases. The condition of this section is properness. An action of a topological group $G$ on a space $X$ is proper when the map $(g, x) \mapsto (g \cdot x, x)$ is a proper map.

The main theorem says that the orbit space of a proper action is Hausdorff. The proof is short, and it uses three facts: a proper map is closed, the quotient map of an action is open, and a space is Hausdorff if and only if its diagonal is closed. A second result says that $X$ itself is Hausdorff when $G$ is $T_1$ and acts properly. Section 4 of this chapter lists the library of proper actions, with the instances and the tests with filters. Section 9 of this chapter treats the classical condition for discrete groups, proper discontinuity.

### Definitions

Throughout, $G$ is a topological group and $X$ is a topological space with an action of $G$, written $(g, x) \mapsto g \cdot x$. The action need not be continuous. The orbit space $X/G$ is the set of orbits $G \cdot x$ with the quotient topology: a set $W \subseteq X/G$ is open if and only if $\pi^{-1}(W)$ is open, where $\pi(x) = G \cdot x$.

Recall the proper maps of Volume 13, Chapter 5, Section 1. A map $f : Y \to Z$ is proper if it is continuous and, for each filter $\mathcal{F}$ on $Y$ such that the image filter $f(\mathcal{F})$ has a cluster point $z$, the filter $\mathcal{F}$ has a cluster point $y$ with $f(y) = z$. A proper map is the relative form of a compact space: a constant map is proper exactly when its domain is compact. A homeomorphism is proper, and so is the restriction of a proper map to a closed set.

**Definition (Proper action).** The action of $G$ on $X$ is proper if the map
$$\theta : G \times X \to X \times X, \qquad \theta(g, x) = (g \cdot x, x)$$
is a proper map.

::: mathlib
`ProperSMul` · `Mathlib.Topology.Algebra.ProperAction.Basic`

`ProperSMul G X` is a class with the one field `ProperSMul.isProperMap_smul_pair`, which says `IsProperMap (fun gx ↦ (gx.1 • gx.2, gx.2))`. It needs `[Group G]`, `[MulAction G X]` and topologies on `G` and `X`, and it asks for no continuity. The unfolded form is `properSMul_iff`, and the additive form is `ProperVAdd`.

<?decl ProperSMul?>
:::

It asks for more than continuity, and the extra condition controls the elements $g$ that move a point $x$ near a point $y$. Two properties follow at once. First, a proper action is continuous: $\theta$ is continuous, and its first coordinate is the action. This is the instance `ProperSMul.toContinuousSMul`. Second, each stabilizer $G_x = \{g : g \cdot x = x\}$ is compact, because $G_x \times \{x\}$ is the fibre $\theta^{-1}(x, x)$, and the fibres of a proper map are compact.

### Theorems and proofs

The proof of the main theorem uses two lemmas. The first is a property of proper maps.

**Lemma (Proper maps are closed).** Let $f : Y \to Z$ be a proper map. Then $f(C)$ is closed for each closed set $C \subseteq Y$. In particular, the range of $f$ is closed.

*Proof.* Let $C \subseteq Y$ be closed and let $z$ be in the closure of $f(C)$. Let $\mathcal{F}$ be the principal filter of $C$. Its image is the principal filter of $f(C)$, and it has $z$ as a cluster point. Since $f$ is proper, $\mathcal{F}$ has a cluster point $y$ with $f(y) = z$. A cluster point of the principal filter of $C$ is in the closure of $C$, which is $C$. So $z = f(y) \in f(C)$, and $f(C)$ is closed. The range is $f(Y)$, the image of a closed set. $\square$

**Lemma (The quotient map is open).** Let each map $x \mapsto g \cdot x$ be continuous. Then $\pi : X \to X/G$ is an open map, and $\pi \times \pi : X \times X \to X/G \times X/G$ is a quotient map.

*Proof.* Let $U \subseteq X$ be open. Then $\pi^{-1}(\pi(U)) = \bigcup_{g \in G} g \cdot U$. Each set $g \cdot U$ is the preimage of $U$ under the continuous map $x \mapsto g^{-1} \cdot x$, so it is open. So $\pi(U)$ is open. For the product, the image of an open box $U \times V$ under $\pi \times \pi$ is the open box $\pi(U) \times \pi(V)$, and each open set is a union of boxes, so $\pi \times \pi$ is open. It is also continuous and surjective. Let $W$ be a set with $(\pi \times \pi)^{-1}(W)$ open. Then $W$ is the image of this open set, since $\pi \times \pi$ is surjective, so $W$ is open. $\square$

**Theorem (Orbit spaces of proper actions).** If the action of $G$ on $X$ is proper, then the orbit space $X/G$ is Hausdorff.

::: mathlib
`t2Space_quotient_mulAction_of_properSMul` · `Mathlib.Topology.Algebra.ProperAction.Basic`

`t2Space_quotient_mulAction_of_properSMul` is an instance: from `[ProperSMul G X]` it gives `T2Space (Quotient (MulAction.orbitRel G X))`. The orbit space is the quotient type by the setoid `MulAction.orbitRel G X`, not a `QuotientGroup` type. The additive form is `t2Space_quotient_addAction_of_properVAdd`.

<?decl t2Space_quotient_mulAction_of_properSMul?>
:::

*Proof.* Let $\Delta \subseteq X/G \times X/G$ be the diagonal. By Volume 13, Chapter 4, Section 1, Theorem (The diagonal), it suffices to prove that $\Delta$ is closed. The action is continuous, since it is proper, so each map $x \mapsto g \cdot x$ is continuous. By the second lemma, $\pi \times \pi$ is a quotient map. So $\Delta$ is closed if its preimage
$$(\pi \times \pi)^{-1}(\Delta) = \{(x_1, x_2) \in X \times X : G \cdot x_1 = G \cdot x_2\}$$
is closed. Two points have the same orbit if and only if $x_1 = g \cdot x_2$ for some $g \in G$, that is, if and only if $(x_1, x_2) = \theta(g, x_2)$. So the preimage is the range of $\theta$. The map $\theta$ is proper, so its range is closed by the first lemma. Thus $\Delta$ is closed, and $X/G$ is Hausdorff. $\square$

The theorem does not need $X$ to be Hausdorff. The next result gives this property of $X$ from a mild condition on $G$.

**Proposition.** Let $G$ be a $T_1$ space, and let the action of $G$ on $X$ be proper. Then $X$ is Hausdorff.

*Proof.* The set $\{1\}$ is closed in $G$, so $\{1\} \times X$ is closed in $G \times X$. Its image under $\theta$ is $\{(x, x) : x \in X\}$, the diagonal of $X$. The map $\theta$ is closed by the first lemma, so the diagonal of $X$ is closed. By Volume 13, Chapter 4, Section 1, Theorem (The diagonal), $X$ is Hausdorff. $\square$

The Mathlib form is `t2Space_of_properSMul_of_t1Group`. Its proof writes the diagonal map as $\theta \circ \iota$ with $\iota(x) = (1, x)$, a closed embedding, and uses that a composite of proper maps is proper.

### Examples

**Example (Translations of a group).** The group $G$ acts on itself by left translation, $g \cdot h = g h$. Here $\theta(g, h) = (g h, h)$. It is a homeomorphism of $G \times G$, with the continuous inverse $(a, b) \mapsto (a b^{-1}, b)$. A homeomorphism is proper, so the action is proper. The orbit space is one point. Mathlib gives this action as the instance `instProperSMulOfIsTopologicalGroup`, and the right translations as `instProperSMulMulOppositeOfIsTopologicalGroup`.

**Example (A closed subgroup).** Let $H$ be a closed subgroup of $G$, acting on $G$ by left translation. Its map $\theta_H$ is the restriction of the map $\theta$ of the previous example to the closed set $H \times G$, so it is proper. By the theorem, the orbit space, the set of right cosets $H g$, is Hausdorff. Section 3 of this chapter proves the same result for the left cosets $g H$.

**Example (The circle).** The subgroup $\mathbb{Z}$ of $\mathbb{R}$ is closed. By the previous example, the action of $\mathbb{Z}$ on $\mathbb{R}$ by translation, $n \cdot x = n + x$, is proper. The theorem gives that the circle $\mathbb{R}/\mathbb{Z}$ is Hausdorff. In the same way, $\mathbb{Z}^n$ acts properly on $\mathbb{R}^n$, and the torus $\mathbb{R}^n / \mathbb{Z}^n$ is Hausdorff.

**Counterexample (Scaling of the line).** Let the multiplicative group $\mathbb{R}_{>0}$ act on $\mathbb{R}$ by $t \cdot x = t x$. The action is continuous. The orbits are $\{0\}$, $(0, \infty)$ and $(-\infty, 0)$. An open set of $X/G$ that contains the orbit $\{0\}$ has an open preimage that contains $0$, so it contains points of both other orbits. So the orbit $\{0\}$ and the orbit $(0, \infty)$ have no disjoint neighbourhoods, and $X/G$ is not Hausdorff. By the theorem, the action is not proper. The failure is visible: for $t_n = n$ and $x_n = 1/n$, the points $\theta(t_n, x_n) = (1, 1/n)$ converge to $(1, 0)$, but the sequence $t_n$ has no cluster point in $\mathbb{R}_{>0}$.

### The library around it

- `ProperSMul`: the class of proper actions, with the field `ProperSMul.isProperMap_smul_pair`.
- `t2Space_quotient_mulAction_of_properSMul`: the orbit space of a proper action is Hausdorff.
- `t2Space_of_properSMul_of_t1Group`: if `G` is `T1Space` and `ProperSMul G X` holds, then `X` is `T2Space`. The additive form is `t2Space_of_properVAdd_of_t1AddGroup`.

The proofs in Mathlib use `t2_iff_isClosed_diagonal`, `MulAction.isOpenQuotientMap_quotientMk` for the open quotient map, `IsOpenQuotientMap.prodMap` for the product, and `IsProperMap.isClosed_range` for the closed range. The same module proves the tests with ultrafilters, such as `properSMul_iff_continuousSMul_ultrafilter_tendsto`, and the transfer to a closed subgroup, `properSMul_of_isClosedEmbedding`. Section 4 of this chapter describes them. For a locally compact space the compact sets give a classical test, `MulAction.properSMul_iff_isCompact_setOfPred_inter_nonempty`.

### Exercises

1. (A) Show from the definition that a proper action is continuous and that each stabilizer $G_x$ is compact.
2. (A) Show that the action of $G$ on itself by $g \cdot h = h g^{-1}$ is proper.
3. (B) Let $G$ act properly on $X$, and let $H$ be a closed subgroup of $G$. Show that $H$ acts properly on $X$.
4. (B) Let $G$ be $T_1$ and let it act properly on $X$. Show that each orbit $G \cdot x$ is closed in $X$. *Hint:* the orbit space is Hausdorff, so its points are closed.
5. (B) Let a discrete group $\Gamma$ act properly on $X$, and let $K, L \subseteq X$ be compact. Show that only finitely many $\gamma \in \Gamma$ satisfy $\gamma \cdot K \cap L \ne \emptyset$. *Hint:* the preimage of $L \times K$ under $\theta$ is compact, and its projection to $\Gamma$ is the set of these $\gamma$.
6. (B) Let $\mathbb{R}$ act on $\mathbb{R}^2$ by $t \cdot (x, y) = (x + t y, y)$. Find the orbits, show that the orbit space is not Hausdorff, and deduce that the action is not proper.
7. (C) Let $G$ be a compact group that acts continuously on a Hausdorff space $X$. Show that the action is proper. *Hint:* use `isProperMap_iff_isClosedMap_and_compact_fibers`, and prove that $\theta$ is closed with the tube lemma.

### Notes and history

The definition of this section is the one of Bourbaki, whose book on general topology uses it to study orbit spaces. For a discrete group acting on a locally compact Hausdorff space it is equivalent to the classical proper discontinuity of Section 9 of this chapter. A Lie group that acts properly and freely on a manifold has a manifold as orbit space. The Hausdorff property of the theorem is the first step of this result.

### Reference

<?reference?>
