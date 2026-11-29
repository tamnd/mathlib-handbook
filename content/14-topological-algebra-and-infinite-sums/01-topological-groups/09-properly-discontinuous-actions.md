---
title: Properly discontinuous actions and orbit spaces
kind: theory
modules:
  - Mathlib.Topology.Algebra.ConstMulAction
explains:
  E3: [ProperlyDiscontinuousSMul, t2Space_of_properlyDiscontinuousSMul_of_t2Space]
  E2: [Homeomorph.smul, Homeomorph.smulOfNeZero, Homeomorph.applyMulAction, isOpenMap_quotient_mk'_mul]
  E1: auto
lower:
  Homeomorph.smul: "the bundled form of the fact of Section 1 that x maps to g x is a homeomorphism, used in the proof of t2Space_of_properlyDiscontinuousSMul_of_t2Space"
  Homeomorph.smulOfNeZero: "the case of Homeomorph.smul for the unit Units.mk0 c of a group with zero, such as a nonzero scalar of a field"
  Homeomorph.applyMulAction: "the tautological action of the homeomorphism group, the topological form of Equiv.Perm.applyMulAction"
  isOpenMap_quotient_mk'_mul: "a technical step of the proof of t2Space_of_properlyDiscontinuousSMul_of_t2Space: the quotient map of a group action is open"
families: []
requires: [V05, V13.C01, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Properly discontinuous actions and orbit spaces

### Overview

Many spaces of geometry are quotients of simple spaces by groups. The circle is $\mathbb{R}/\mathbb{Z}$, the torus is $\mathbb{R}^2/\mathbb{Z}^2$, and a real projective space is a sphere modulo $\{\pm 1\}$. In each case a group $\Gamma$ acts on a space $T$, and the new space is the orbit space $T/\Gamma$ with the quotient topology. An orbit space can be very bad. For an irrational rotation of the circle, each orbit is dense, and the orbit space has the trivial topology. So a condition on the action is needed for a Hausdorff quotient.

The classical condition is proper discontinuity: a compact set meets only finitely many of its translates by $\Gamma$, and more generally two compact sets $K$ and $L$ satisfy $\gamma K \cap L \ne \emptyset$ for only finitely many $\gamma$. The main theorem of this section says that the orbit space of a properly discontinuous action on a locally compact Hausdorff space is Hausdorff. The proof uses one supporting fact: the quotient map of a group action is an open map. The section also treats the homeomorphisms that a group action gives: each $\gamma \in \Gamma$, each nonzero scalar of a field, and each element of the group of homeomorphisms of a space.

Sections 4, 12 and 13 of this chapter treat proper actions in the sense of `ProperSMul`, and Section 4 compares the two notions for a discrete group.

### Definitions

Let a group $\Gamma$ act on a topological space $T$. As in Section 1, the action has continuous translations when each map $x \mapsto \gamma \cdot x$ is continuous. This is the class `ContinuousConstSMul Γ T`. No topology on $\Gamma$ is needed.

**Definition (Translation by a group element).** Let the action of $\Gamma$ on $T$ have continuous translations, and let $\gamma \in \Gamma$. The translation by $\gamma$ is the homeomorphism $T \to T$, $x \mapsto \gamma \cdot x$, with inverse $x \mapsto \gamma^{-1} \cdot x$.

The map is continuous by hypothesis, and so is its inverse. The axioms of an action give $\gamma^{-1} \cdot (\gamma \cdot x) = x$ and $\gamma \cdot (\gamma^{-1} \cdot x) = x$. So each translation maps open sets to open sets, closed sets to closed sets and neighbourhoods of $x$ to neighbourhoods of $\gamma \cdot x$.

::: mathlib
`Homeomorph.smul` · `Mathlib.Topology.Algebra.ConstMulAction`

The homeomorphism `Homeomorph.smul γ : α ≃ₜ α` for `[Group G] [MulAction G α] [ContinuousConstSMul G α]`. Its inverse is `Homeomorph.smul γ⁻¹`, by `Homeomorph.smul_symm`. The unbundled facts `isHomeomorph_smul` and `isOpenMap_smul` come from it.

<?decl Homeomorph.smul?>
:::

**Definition (Multiplication by a nonzero scalar).** Let a group with zero $G_0$, such as a field, act on $T$ with continuous translations, and let $c \in G_0$ with $c \ne 0$. Multiplication by $c$ is the homeomorphism $x \mapsto c \cdot x$ of $T$, with inverse $x \mapsto c^{-1} \cdot x$.

This is the translation by $c$ for the group of units of $G_0$, since a nonzero $c$ is a unit. In a real topological vector space it says that $x \mapsto c x$ is a homeomorphism for $c \ne 0$, so that $c U$ is open for each open $U$.

::: mathlib
`Homeomorph.smulOfNeZero` · `Mathlib.Topology.Algebra.ConstMulAction`

The definition is `Homeomorph.smul (Units.mk0 c hc)` for a proof `hc : c ≠ 0`. The lemma `Homeomorph.smulOfNeZero_symm_apply` says that the inverse is `(c⁻¹ • ·)`.

<?decl Homeomorph.smulOfNeZero?>
:::

**Definition (The action of the homeomorphism group).** Let $X$ be a topological space, and let $\operatorname{Homeo}(X)$ be the group of its homeomorphisms, with the composition as product. The group $\operatorname{Homeo}(X)$ acts on $X$ by $f \cdot x = f(x)$.

This is the tautological example of an action with continuous translations: the translation by $f$ is $f$ itself. The action is faithful, since $f \cdot x = g \cdot x$ for all $x$ gives $f = g$. Conversely, an action of $\Gamma$ on $T$ with continuous translations is the same as a group homomorphism $\Gamma \to \operatorname{Homeo}(T)$, $\gamma \mapsto (x \mapsto \gamma \cdot x)$.

::: mathlib
`Homeomorph.applyMulAction` · `Mathlib.Topology.Algebra.ConstMulAction`

An instance `MulAction (X ≃ₜ X) X` with `f • x = f x`, the lemma `Homeomorph.smul_def`. It is the topological form of `Equiv.Perm.applyMulAction`. The instances `Homeomorph.applyFaithfulSMul` and `Homeomorph.continuousConstSMul` give the two properties above.

<?decl Homeomorph.applyMulAction?>
:::

**Definition (Properly discontinuous action).** The action of $\Gamma$ on $T$ is properly discontinuous if, for all compact sets $K, L \subseteq T$, the set

$$\{\gamma \in \Gamma : \gamma K \cap L \ne \emptyset\}$$

is finite.

The definition says that a compact set can meet only finitely many translates of another compact set. Here are the first properties.

1. An action of a finite group is properly discontinuous, since each subset of $\Gamma$ is finite.
2. The stabilizer of each point $x$ is finite. Take $K = L = \{x\}$: then $\gamma K \cap L \ne \emptyset$ if and only if $\gamma \cdot x = x$.
3. If $\Gamma$ acts properly discontinuously on $T$, then each subgroup of $\Gamma$ acts properly discontinuously, since a subset of a finite set is finite.
4. Let $T$ be Hausdorff. Then each orbit $\Gamma \cdot x$ meets each compact set $L$ in a finite set. Take $K = \{x\}$.

::: mathlib
`ProperlyDiscontinuousSMul` · `Mathlib.Topology.Algebra.ConstMulAction`

A class for `[TopologicalSpace T] [SMul Γ T]` with one field, `ProperlyDiscontinuousSMul.finite_disjoint_inter_image`, that states the finiteness for compact `K` and `L`. The lemma `properlyDiscontinuousSMul_iff` gives the definition in the notation `m • K`. The additive form is `ProperlyDiscontinuousVAdd`.

<?decl ProperlyDiscontinuousSMul?>
:::

### Theorems and proofs

Let $\pi : T \to T/\Gamma$ be the quotient map onto the space of orbits. A set $V \subseteq T/\Gamma$ is open if and only if $\pi^{-1}(V)$ is open.

**Proposition.** Let the action of the group $\Gamma$ on $T$ have continuous translations. Then $\pi : T \to T/\Gamma$ is an open map.

*Proof.* Let $U \subseteq T$ be open. A point $y$ is in $\pi^{-1}(\pi(U))$ if and only if $y$ is in the orbit of a point of $U$, that is $y \in \gamma U$ for some $\gamma$. So $\pi^{-1}(\pi(U)) = \bigcup_{\gamma \in \Gamma} \gamma U$. Each $\gamma U$ is open, because the translation by $\gamma$ is a homeomorphism. So the union is open, and $\pi(U)$ is open by the definition of the quotient topology. $\square$

::: mathlib
`isOpenMap_quotient_mk'_mul` · `Mathlib.Topology.Algebra.ConstMulAction`

The statement is `IsOpenMap Quotient.mk'` for the quotient by `MulAction.orbitRel Γ T`. The identity for the saturation is `MulAction.quotient_preimage_image_eq_union_mul`. The lemma `MulAction.isOpenQuotientMap_quotientMk` packs openness, continuity and surjectivity.

<?decl isOpenMap_quotient_mk'_mul?>
:::

An open map sends a neighbourhood of $x$ to a neighbourhood of $\pi(x)$. The proof of the main theorem uses $\pi$ in this form.

**Theorem (Orbit spaces are Hausdorff).** Let $T$ be a locally compact Hausdorff space, and let the group $\Gamma$ act on $T$ with continuous translations and properly discontinuously. Then the orbit space $T/\Gamma$ is Hausdorff.

*Proof.* Let $x_0, y_0 \in T$ with $\pi(x_0) \ne \pi(y_0)$. Then $\gamma \cdot x_0 \ne y_0$ for each $\gamma \in \Gamma$. The task is to find a neighbourhood $U_0$ of $x_0$ and a neighbourhood $V_0$ of $y_0$ such that no point of $U_0$ has the same orbit as a point of $V_0$. Then $\pi(U_0)$ and $\pi(V_0)$ are disjoint, and they are neighbourhoods of $\pi(x_0)$ and $\pi(y_0)$ by the proposition.

Step 1: finitely many bad elements. Since $T$ is locally compact, $x_0$ has a compact neighbourhood $K_0$ and $y_0$ has a compact neighbourhood $L_0$. Let $B = \{\gamma : \gamma K_0 \cap L_0 \ne \emptyset\}$. Since the action is properly discontinuous, $B$ is finite.

Step 2: separation for each bad element. For each $\gamma \in B$, the points $\gamma \cdot x_0$ and $y_0$ are distinct. Since $T$ is Hausdorff, there are disjoint open sets $u_\gamma \ni \gamma \cdot x_0$ and $v_\gamma \ni y_0$. The set $\gamma^{-1} u_\gamma$ is a neighbourhood of $x_0$, because the translation by $\gamma$ is continuous.

Step 3: the neighbourhoods. Put

$$U_0 = K_0 \cap \bigcap_{\gamma \in B} \gamma^{-1} u_\gamma, \qquad V_0 = L_0 \cap \bigcap_{\gamma \in B} v_\gamma.$$

These are finite intersections of neighbourhoods, so $U_0$ is a neighbourhood of $x_0$ and $V_0$ is a neighbourhood of $y_0$.

Step 4: no common orbit. Let $x \in U_0$, $y \in V_0$ and $\gamma \in \Gamma$ with $\gamma \cdot x = y$. If $\gamma \notin B$, then $\gamma K_0 \cap L_0 = \emptyset$, but $\gamma \cdot x \in \gamma K_0$ and $y \in L_0$, a contradiction. If $\gamma \in B$, then $\gamma \cdot x \in u_\gamma$ and $y \in v_\gamma$, and these sets are disjoint, a contradiction. So no such $\gamma$ exists, and the proof is complete. $\square$

The hypotheses have clear roles. Proper discontinuity makes the set $B$ finite, and a finite intersection of neighbourhoods is a neighbourhood. Local compactness gives the compact sets $K_0$ and $L_0$ to which the definition applies. The Hausdorff property of $T$ separates $\gamma \cdot x_0$ from $y_0$ for each single $\gamma$.

::: mathlib
`t2Space_of_properlyDiscontinuousSMul_of_t2Space` · `Mathlib.Topology.Algebra.ConstMulAction`

An instance `T2Space (Quotient (MulAction.orbitRel Γ T))` from `[T2Space T] [LocallyCompactSpace T] [ContinuousConstSMul Γ T] [ProperlyDiscontinuousSMul Γ T]`. Since it is an instance, Lean finds it for each such orbit space. The additive form is `t2Space_of_properlyDiscontinuousVAdd_of_t2Space`.

<?decl t2Space_of_properlyDiscontinuousSMul_of_t2Space?>
:::

### Examples

**Example (Lattices in $\mathbb{R}^n$).** Let $\mathbb{Z}^n$ act on $\mathbb{R}^n$ by translation, $m \cdot x = m + x$. Each translation is continuous. Let $K, L$ be compact, so $K \cup L \subseteq \{x : |x| \le R\}$ for some $R$. If $(m + K) \cap L \ne \emptyset$, then $m + k = l$ with $k \in K$ and $l \in L$, so $|m| = |l - k| \le 2R$. Only finitely many integer vectors satisfy $|m| \le 2R$, so the action is properly discontinuous. The space $\mathbb{R}^n$ is locally compact and Hausdorff, so the torus $\mathbb{R}^n / \mathbb{Z}^n$ is Hausdorff by the theorem. For $n = 1$ this is the circle of Section 3.

**Example (A finite group).** Let $\{\pm 1\}$ act on the sphere $S^n \subseteq \mathbb{R}^{n+1}$ by $\pm 1 \cdot x = \pm x$. Each map is continuous, and the group is finite, so the action is properly discontinuous. The sphere is compact and Hausdorff, so the real projective space $S^n / \{\pm 1\}$ is Hausdorff. In Mathlib the finite case is the instance `Finite.to_properlyDiscontinuousSMul`.

**Counterexample (Free, but not properly discontinuous).** Let $\mathbb{Z}$ act on $T = \mathbb{R}^2 \setminus \{0\}$ by $m \cdot (x, y) = (2^m x, 2^{-m} y)$. The space $T$ is locally compact and Hausdorff, the translations are continuous, and no point has a nontrivial stabilizer. The orbit space is not Hausdorff. Let $U$ be a neighbourhood of $(1, 0)$ and $V$ a neighbourhood of $(0, 1)$. For large $n$ the point $(1, 2^{-n})$ is in $U$, and $(-n) \cdot (1, 2^{-n}) = (2^{-n}, 1)$ is in $V$. So $\pi(U) \cap \pi(V) \ne \emptyset$, while $\pi(1, 0) \ne \pi(0, 1)$, since the orbit of $(1, 0)$ stays on the $x$-axis. By the theorem, the action is not properly discontinuous. Exercise 5 asks for the two compact sets.

**Counterexample (An irrational rotation).** Let $\alpha$ be irrational, and let $\mathbb{Z}$ act on the circle $S^1 = \mathbb{R}/\mathbb{Z}$ by $m \cdot x = x + m \alpha$. Take $K = L = S^1$: then $(m + K) \cap L = S^1$ for each $m$, so the action is not properly discontinuous. Each orbit is dense, by the theorem on dense subgroups of Section 3. Let $V$ be a nonempty open set of the orbit space. Then $\pi^{-1}(V)$ is open and nonempty, and its complement is a closed union of orbits. A nonempty union of orbits is dense, so a closed one is all of $S^1$. So the complement is empty, and $V$ is the whole orbit space. The orbit space has infinitely many points and only two open sets, so it is not Hausdorff.

### The library around it

The module `Mathlib.Topology.Algebra.ConstMulAction` also states the following facts.

- `ProperlyDiscontinuousSMul.finite_stabilizer`: the stabilizer of a point under a properly discontinuous group action is finite.
- `ProperlyDiscontinuousSMul.exists_nhds_disjoint_image`: on a locally compact Hausdorff space, each $x$ has a neighbourhood $U$ such that $\gamma U \cap U = \emptyset$ whenever $\gamma \cdot x \ne x$.
- `ContinuousConstSMul.secondCountableTopology`: the orbit space of a second countable space is second countable. The proof uses that $\pi$ is open.
- `smul_mem_nhds_smul_iff₀`: for $c \ne 0$ in a group with zero, $c s$ is a neighbourhood of $c x$ if and only if $s$ is a neighbourhood of $x$.

For a discrete group the lemma `properlyDiscontinuousSMul_iff_properSMul` of Section 4 says that a properly discontinuous action with continuous translations on a suitable Hausdorff space is the same as a proper action. So the theorem of this section and the lemma `t2Space_quotient_mulAction_of_properSMul` of Section 4 give the same conclusion in that case.

### Exercises

1. (A) Let $c \ne 0$ be a real number and $U \subseteq \mathbb{R}^n$ open. Use `Homeomorph.smulOfNeZero` to show that $c U$ is open, and show that the statement fails for $c = 0$ and $n \ge 1$.
2. (A) Let $\Gamma$ act properly discontinuously on $T$, and let $\Gamma' \subseteq \Gamma$ be a subgroup. Show that $\Gamma'$ acts properly discontinuously on $T$.
3. (B) Let $\mathbb{Z}$ act on $\mathbb{R}_{>0}$ by $m \cdot x = 2^m x$. Show that the action is properly discontinuous, and show that the orbit space is homeomorphic to a circle. *Hint:* use the logarithm to reduce to the first example.
4. (B) Let $\Gamma$ act properly discontinuously on a locally compact Hausdorff space $T$. Show that each orbit is closed and discrete in $T$.
5. (B) In the free counterexample, find compact sets $K$ and $L$ in $\mathbb{R}^2 \setminus \{0\}$ such that $m K \cap L \ne \emptyset$ for infinitely many $m$.
6. (B) Show that an action of $\Gamma$ on $X$ with continuous translations is the same as a group homomorphism $\Gamma \to \operatorname{Homeo}(X)$. Explain how `Homeomorph.applyMulAction` and `Homeomorph.smul` give the two directions.
7. (B) Show that the orbit space of a second countable space by a group action with continuous translations is second countable. *Hint:* the images of the sets of a countable basis under the open map $\pi$ form a basis.
8. (C) Let $\Gamma$ act freely, properly discontinuously and with continuous translations on a locally compact Hausdorff space $T$. Show that each $x \in T$ has an open neighbourhood $U$ such that the sets $\gamma U$, $\gamma \in \Gamma$, are pairwise disjoint, and that $\pi$ maps $U$ homeomorphically onto an open set of $T/\Gamma$. So $\pi$ is a covering map.

### Notes and history

Properly discontinuous groups first appeared in complex analysis and geometry, as the groups of fractional linear transformations that act on the upper half plane or on the unit disc, such as the modular group. Their orbit spaces are Riemann surfaces. The terminology is not uniform in the textbooks. Some books call the condition of this section a proper action of a discrete group. Others ask only that each point has a neighbourhood $U$ such that $\gamma U \cap U \ne \emptyset$ for finitely many $\gamma$, and this weaker condition does not give a Hausdorff quotient in general. Exercise 8 is the step from a properly discontinuous free action to a covering space, which is the setting of the fundamental group in algebraic topology.

### Reference

<?reference?>
