---
title: Weak topologies and the double dual
kind: theory
modules:
  - Mathlib.Analysis.Normed.Module.WeakDual
  - Mathlib.Analysis.Normed.Module.DoubleDual
explains:
  E2: [WeakDual.seminormFamily, WeakDual.polar, WeakDual.instBornology, NormedSpace.inclusionInDoubleDualWeak, NormedSpace.isEmbedding_inclusionInDoubleDualWeak, NormedSpace.isCompact_closure_of_isBounded]
  E1: auto
lower:
  WeakDual.seminormFamily: "a family of seminorms that gives the weak-* topology; it serves the API of WithSeminorms of Chapter 8, and the section states it with a short proof"
  WeakDual.polar: "the polar StrongDual.polar read in the type WeakDual; the E3 theorem WeakDual.isCompact_polar of Section 2 uses it"
  WeakDual.instBornology: "an instance that copies the norm bornology of StrongDual to WeakDual; its use is the hypothesis of WeakDual.isCompact_of_bounded_of_closed"
  NormedSpace.inclusionInDoubleDualWeak: "the map NormedSpace.inclusionInDoubleDual of Section 2 between the weak topologies"
  NormedSpace.isEmbedding_inclusionInDoubleDualWeak: "a short consequence of the E3 isometry NormedSpace.inclusionInDoubleDualLi and of the definitions of the weak topologies"
  NormedSpace.isCompact_closure_of_isBounded: "a corollary of the E3 theorem WeakDual.isCompact_polar of Section 2 and of NormedSpace.isEmbedding_inclusionInDoubleDualWeak"
families: []
requires: [V13, V16.C01, V16.C02, V16.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Weak topologies and the double dual

### Overview

The theorem of Hahn-Banach gives a normed space $E$ many bounded functionals. Each functional defines a continuous map $E \to \mathbb{K}$, and the coarsest topology that keeps all of them continuous is the weak topology of $E$. In the same way the weak-* topology of $E^*$ is the coarsest topology that keeps each evaluation $f \mapsto f(x)$ continuous. Section 2 proves the theorem of Banach-Alaoglu for the weak-* topology. This section describes the weak-* topology by seminorms, gives the bounded sets of the weak dual, and shows that the canonical map $J : E \to E^{**}$ of Section 2 is an embedding for the weak topology of $E$ and the weak-* topology of $E^{**}$. With the theorem of Banach-Alaoglu this gives a test for weak compactness in $E$. As in Section 2, $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$.

### Definitions

**Definition (Weak topology).** Let $E$ be a normed space over $\mathbb{K}$. The *weak topology* on $E$ is the coarsest topology for which each $f \in E^*$ is continuous. The *weak-* topology* on $E^*$ is the coarsest topology for which each evaluation $f \mapsto f(x)$, $x \in E$, is continuous.

Each set that is open for the weak topology is open in norm, since each $f \in E^*$ is continuous in norm. A net $x_i$ converges weakly to $x$ if and only if $f(x_i) \to f(x)$ for each $f \in E^*$. In Mathlib the type `WeakSpace 𝕜 E` is a copy of $E$ with the weak topology, with the linear equivalence `toWeakSpace`, and the type `WeakDual 𝕜 E` is a copy of the dual with the weak-* topology, with the maps `StrongDual.toWeakDual` and `WeakDual.toStrongDual`.

**Definition (Seminorms of the weak-* topology).** For $x \in E$ let $p_x(f) = |f(x)|$ on $E^*$. Each $p_x$ is a seminorm. The family $(p_x)_{x \in E}$ is the *seminorm family* of the weak-* topology.

::: mathlib
`WeakDual.seminormFamily` · `Mathlib.Analysis.Normed.Module.WeakDual`

`WeakDual.seminormFamily 𝕜 E : SeminormFamily 𝕜 (WeakDual 𝕜 E) E` is built from the pairing `topDualPairing 𝕜 E`, and `WeakDual.seminormFamily_apply` gives `seminormFamily 𝕜 E x f = ‖f x‖`. The lemma `WeakDual.withSeminorms` states that the family gives the weak-* topology. Chapter 8 studies the topologies given by families of seminorms.

<?decl WeakDual.seminormFamily?>
:::

**Definition (Polar).** The *polar* of a set $s \subseteq E$ is $s^\circ = \{f \in E^* : |f(x)| \le 1 \text{ for all } x \in s\}$, here seen as a subset of $E^*$ with the weak-* topology.

The polar is an intersection of the sets $\{f : p_x(f) \le 1\}$, which are weak-* closed, so it is weak-* closed. It is convex and balanced. The theorem of Banach-Alaoglu of Section 2 states that the polar of a neighbourhood of $0$ is weak-* compact.

::: mathlib
`WeakDual.polar` · `Mathlib.Analysis.Normed.Module.WeakDual`

`WeakDual.polar 𝕜 s` is the preimage under `WeakDual.toStrongDual` of `StrongDual.polar 𝕜 s`, and `WeakDual.polar_def` gives `{f | ∀ x ∈ s, ‖f x‖ ≤ 1}`. The definition needs only a topological module `M`. The closure is `WeakDual.isClosed_polar`.

<?decl WeakDual.polar?>
:::

**Definition (Bounded sets of the weak dual).** A set $S \subseteq E^*$ is *bounded* if $\sup_{f \in S}\|f\| < \infty$. This is the boundedness of the norm, also when $E^*$ carries the weak-* topology.

The choice matters. A topological vector space has its own bounded sets, the sets that each neighbourhood of $0$ absorbs. For the weak-* topology these are the sets with $\sup_{f \in S}|f(x)| < \infty$ for each $x$. When $E$ is a Banach space the two notions agree by the uniform boundedness principle of Chapter 4, Section 2.

::: mathlib
`WeakDual.instBornology` · `Mathlib.Analysis.Normed.Module.WeakDual`

The instance gives `WeakDual 𝕜 E` the bornology of `StrongDual 𝕜 E`. So `IsBounded s` for `s : Set (WeakDual 𝕜 E)` means boundedness in norm, and `WeakDual.isBounded_iff_isVonNBounded` states the agreement with the bornology of the weak-* topology when `[CompleteSpace E]`. With this instance the theorem `WeakDual.isCompact_of_bounded_of_closed` reads like the textbook form of Banach-Alaoglu.

<?decl WeakDual.instBornology?>
:::

**Definition (Canonical map for the weak topologies).** The *weak canonical map* $J_w$ is the map $J$ of Section 2, $J(x)(f) = f(x)$, from $E$ with the weak topology to $E^{**}$ with the weak-* topology of the dual of $E^*$.

::: mathlib
`NormedSpace.inclusionInDoubleDualWeak` · `Mathlib.Analysis.Normed.Module.DoubleDual`

`inclusionInDoubleDualWeak 𝕜 X : WeakSpace 𝕜 X →L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 X)` is `NormedSpace.inclusionInDoubleDual` with the topologies changed by `toWeakSpace` and `StrongDual.toWeakDual`. Its continuity is part of the definition, and it holds over each nontrivially normed field.

<?decl NormedSpace.inclusionInDoubleDualWeak?>
:::

### Theorems and proofs

**Proposition (The weak-* topology by seminorms).** A set $U \subseteq E^*$ is weak-* open if and only if for each $f_0 \in U$ there are $x_1, \dots, x_n \in E$ and $\varepsilon > 0$ with
$$\{f \in E^* : p_{x_k}(f - f_0) < \varepsilon \text{ for } k = 1, \dots, n\} \subseteq U.$$

*Proof.* The coarsest topology that makes a family of maps continuous has as a base the finite intersections of preimages of open sets (Volume 13). For the evaluations $f \mapsto f(x)$ with values in $\mathbb{K}$, the sets $\{f : |f(x) - f_0(x)| < \varepsilon\}$ form a base at $f_0$ of the preimages, and $|f(x) - f_0(x)| = p_x(f - f_0)$. A finite intersection of such sets contains the set of the statement with the least $\varepsilon$, and conversely. $\square$

This is the statement `WeakDual.withSeminorms` for the family `WeakDual.seminormFamily`.

**Theorem (The canonical map is a weak embedding).** The map $J_w$ is injective and continuous, and it is a homeomorphism of $E$ with the weak topology onto $J(E)$ with the topology induced by the weak-* topology of $E^{**}$.

*Proof.* $J$ is an isometry by the theorem of Section 2, so $J_w$ is injective. The weak-* topology of $E^{**}$ is induced by the evaluations $\varphi \mapsto \varphi(f)$ for $f \in E^*$. A topology induced by a family of maps, pulled back by a map, is induced by the composites (Volume 13). Here the composites are the maps $x \mapsto J(x)(f) = f(x)$, for $f \in E^*$, and they induce the weak topology of $E$. So the weak topology of $E$ is the topology that $J_w$ induces from $E^{**}$. An injective map that induces the topology of its domain is a homeomorphism onto its image, and in particular it is continuous. $\square$

::: mathlib
`NormedSpace.isEmbedding_inclusionInDoubleDualWeak` · `Mathlib.Analysis.Normed.Module.DoubleDual`

The statement is `IsEmbedding (inclusionInDoubleDualWeak 𝕜 X)` over an `RCLike` field, where `Topology.IsEmbedding` asks for an injective map that induces the topology. The proof of the topology is `induced_compose`, the rule for composites in the proof, and the injectivity comes from `NormedSpace.inclusionInDoubleDualLi`.

<?decl NormedSpace.isEmbedding_inclusionInDoubleDualWeak?>
:::

**Theorem (A test for weak compactness).** Let $S$ be a bounded subset of $E$, and let the weak-* closure of $J(S)$ in $E^{**}$ be a subset of $J(E)$. Then the weak closure of $S$ is weakly compact.

*Proof.* Let $\|x\| \le R$ for $x \in S$. Since $J$ is an isometry, $J(S)$ lies in the closed ball $\bar B$ of radius $R$ of $E^{**}$. By the theorem of Banach-Alaoglu of Section 2, applied to the normed space $E^*$, the ball $\bar B$ is weak-* compact, and it is weak-* closed as a polar. So the weak-* closure $K$ of $J(S)$ is a closed subset of $\bar B$, and it is weak-* compact. Let $\bar S$ be the weak closure of $S$. Since $J_w$ is a homeomorphism onto $J(E)$ by the last theorem, $J_w(\bar S)$ is the closure of $J(S)$ in $J(E)$, which is $K \cap J(E) = K$. So $\bar S = J_w^{-1}(K)$ is the image of the compact set $K$ under the inverse homeomorphism, and it is weakly compact. $\square$

::: mathlib
`NormedSpace.isCompact_closure_of_isBounded` · `Mathlib.Analysis.Normed.Module.DoubleDual`

For `S : Set (WeakSpace 𝕜 X)` the hypotheses are `hb : IsBounded ((toWeakSpace 𝕜 X) ⁻¹' S)`, the boundedness in norm, and `hrange : closure (inclusionInDoubleDualWeak 𝕜 X '' S) ⊆ Set.range (inclusionInDoubleDualWeak 𝕜 X)`. The result is `IsCompact (closure S)`, with the closure in the weak topology. The proof combines `WeakDual.isCompact_of_bounded_of_closed`, `WeakDual.isBounded_closure` and the embedding.

<?decl NormedSpace.isCompact_closure_of_isBounded?>
:::

**Corollary (Reflexive spaces).** Let $E$ be reflexive, so that $J(E) = E^{**}$. Then each bounded subset of $E$ has a weakly compact weak closure, and the closed unit ball of $E$ is weakly compact.

*Proof.* The hypothesis on the closure holds, since $J(E)$ is all of $E^{**}$. The closed unit ball is bounded, and it is weakly closed: by the corollary on the norm from the dual of Section 2 it is the intersection of the weakly closed sets $\{x : |f(x)| \le 1\}$ for $\|f\| \le 1$. So it is its own weak closure. $\square$

### Examples

**Example (Weak convergence of the unit vectors).** In $\ell^2$ the unit vectors $e_n$ converge weakly to $0$, and not in norm, since $\|e_n\| = 1$. Let $f \in (\ell^2)^*$ and $a_n = f(e_n)$. For $N \ge 0$ put $x = \sum_{n \le N}\overline{a_n}\,e_n$. Then $f(x) = \sum_{n \le N}|a_n|^2$ and $\|x\| = (\sum_{n \le N}|a_n|^2)^{1/2}$, so $|f(x)| \le \|f\|\,\|x\|$ gives $\sum_{n \le N}|a_n|^2 \le \|f\|^2$. So $\sum_n|a_n|^2$ converges, and $f(e_n) = a_n \to 0$.

**Example (Finite dimension).** Let $E$ have finite dimension with a basis $v_1, \dots, v_n$ and the coordinate functionals $c_1, \dots, c_n$, which are bounded by Chapter 3. A neighbourhood $\{x : |c_k(x - x_0)| < \varepsilon \text{ for all } k\}$ of the weak topology is a ball of the norm $\max_k|c_k(x)|$, and all norms on $E$ are equivalent. So the weak topology and the norm topology agree, and the closed unit ball is weakly compact, as the corollary also gives.

**Example (A seminorm of the family).** In $E = \mathbb{R}^2$ with $\|\cdot\|_\infty$, a functional is $f(a, b) = ua + vb$, and $E^*$ is $\mathbb{R}^2$ with the norm $|u| + |v|$. For $x = (1, 0)$ the seminorm is $p_x(f) = |u|$. It is zero on the line $u = 0$, so it is not a norm, while $p_{(1, 0)} + p_{(0, 1)}$ is the norm of $E^*$.

### The library around it

The two modules of this section complete the description of Section 2. The type `WeakSpace 𝕜 E` and the type `WeakDual 𝕜 E` of `Mathlib.Topology.Algebra.Module.Spaces.WeakDual` exist for each topological module, and the module `Mathlib.Analysis.Normed.Module.WeakDual` adds the facts that need a norm. The lemma `WeakDual.isBounded_closure` states that the weak-* closure of a bounded set is bounded, and `WeakDual.isClosed_polar` that a polar is weak-* closed. `NormedSpace.inclusionInDoubleDual` is the bounded linear map $J$ for the norm topologies, and `NormedSpace.inclusionInDoubleDualLi` is the same map as a linear isometry.

Common errors:

- Using the bornology of the weak-* topology. `IsBounded` on `WeakDual 𝕜 E` is boundedness in norm, by `WeakDual.instBornology`. Use `Bornology.IsVonNBounded` for the other notion.
- Expecting `WeakSpace 𝕜 E` to share the lemmas of `E`. It is a type synonym with another topology, and each passage goes through `toWeakSpace`.

### Exercises

1. (A) Show that each weakly open set of a normed space is open in norm, and that a sequence that converges in norm converges weakly.
2. (A) Show that $p_x$ is a seminorm on $E^*$ for each $x \in E$, and that $p_x = 0$ only for $x = 0$.
3. (B) Show that a weakly convergent sequence in a normed space is bounded. Hint: the theorem of Section 2 on weakly bounded sets.
4. (B) Use the example on weak convergence to show that each $f \in (\ell^2)^*$ has the form $f(x) = \sum_n a_nx_n$ with $(a_n) \in \ell^2$.
5. (B) Show that the weak-* topology on the dual of an infinite dimensional normed space is not given by a norm. Hint: each weak-* neighbourhood of $0$ contains a subspace of finite codimension.
6. (C) Show that the unit sphere $\{x : \|x\| = 1\}$ of an infinite dimensional normed space is weakly dense in the closed unit ball.

### Notes and history

The weak topology and the weak-* topology are the topologies of pointwise convergence on $E^*$ and on $E$. The test of this section reduces weak compactness to the theorem of Banach-Alaoglu through the canonical map. The converse of the corollary, that a Banach space with a weakly compact unit ball is reflexive, is the theorem of Kakutani, and it uses the theorem of Goldstine on the density of $J(\bar B)$.

### Reference

<?reference?>
