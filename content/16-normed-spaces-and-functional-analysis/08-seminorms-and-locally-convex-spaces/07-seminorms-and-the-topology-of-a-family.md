---
title: Seminorms and the topology of a family of seminorms
kind: theory
modules:
  - Mathlib.Analysis.Normed.Group.Seminorm
  - Mathlib.Analysis.Normed.Module.Seminorm.Basic
  - Mathlib.Analysis.LocallyConvex.WithSeminorms
explains:
  E3: [Seminorm]
  E2: [GroupNorm, NonarchAddGroupNorm, SeminormFamily.basisSets, SeminormFamily.moduleFilterBasis, WithSeminorms.toLocallyConvexSpace, Seminorm.IsBounded]
  E1: auto
lower:
  GroupNorm: "the multiplicative form of a group norm, with the same axioms as an additive group norm"
  NonarchAddGroupNorm: "a group norm with the ultrametric inequality, a special case of a group norm"
  SeminormFamily.basisSets: "the set of balls of finite suprema, an auxiliary set for the topology of a family"
  SeminormFamily.moduleFilterBasis: "the packaging of the balls as a filter basis, checked in a few lines from the axioms of a seminorm"
  WithSeminorms.toLocallyConvexSpace: "a direct consequence of the convexity of the balls of a seminorm"
  Seminorm.IsBounded: "the condition of boundedness for linear maps, a definition that serves the continuity criterion"
families: []
requires: [V05, V07, V13, V14, V16.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Seminorms and the topology of a family of seminorms

### Overview

A seminorm is a norm that can vanish on nonzero vectors. A single seminorm is a weak tool: it gives a topology that is not Hausdorff in general. A family of seminorms is a strong one. The space of continuous functions on $\mathbb{R}$ with uniform convergence on compact sets, the space of smooth functions and each weak topology come from a family of seminorms and from no single norm.

This section defines seminorms on groups and on vector spaces, proves their first properties, and builds the topology of a family of seminorms. The main result is that this topology makes the space a locally convex topological vector space, and that a linear map is continuous when each seminorm of the target is bounded by a finite supremum of seminorms of the source.

Section 1 of this chapter lists the library of seminorms and Section 2 lists the library of the predicate `WithSeminorms`. This section proves the main facts in full.

### Definitions

**Definition (group seminorms and group norms).** Let $G$ be an additive group. A group seminorm on $G$ is a function $f : G \to \mathbb{R}$ with $f(0) = 0$, $f(x + y) \le f(x) + f(y)$ and $f(-x) = f(x)$. It is nonarchimedean if $f(x + y) \le \max(f(x), f(y))$. A group norm is a group seminorm with $f(x) = 0$ only for $x = 0$. For a group $G$ with multiplication, the axioms are $f(1) = 0$, $f(x y) \le f(x) + f(y)$, $f(x^{-1}) = f(x)$, and for a norm, $f(x) = 0$ only for $x = 1$.

**Definition (seminorm).** Let $\mathbb{K}$ be a normed field and $E$ a vector space over $\mathbb{K}$. A seminorm on $E$ is a function $p : E \to \mathbb{R}$ such that, for all $x, y \in E$ and $a \in \mathbb{K}$,
$$p(x + y) \le p(x) + p(y), \qquad p(a x) = |a| \, p(x).$$

A seminorm is a group seminorm: $p(0) = p(0 \cdot 0) = 0$, and $p(-x) = |-1| \, p(x) = p(x)$. A norm is a seminorm with $p(x) = 0$ only for $x = 0$. For a seminorm $p$, a point $x$ and $r \in \mathbb{R}$, the open ball is $B_p(x, r) = \{y \mid p(y - x) < r\}$.

::: mathlib
`Seminorm` · `Mathlib.Analysis.Normed.Module.Seminorm.Basic`

The structure `Seminorm 𝕜 E` extends `AddGroupSeminorm E` with the field `smul'`, the equality $p(a \cdot x) = \|a\| \, p(x)$. It is defined over a seminormed ring `𝕜`, for an additive group `E` with a scalar action. The class `SeminormClass` covers all types of bundled seminorms. To build a seminorm without the fields of the group seminorm, use `Seminorm.of`, or `Seminorm.ofSMulLE` over a normed field. The ball is `Seminorm.ball p x r`, and `Seminorm.mem_ball_zero` gives its form at $0$.

<?decl Seminorm?>
:::

::: mathlib
`GroupNorm` · `Mathlib.Analysis.Normed.Group.Seminorm`

The six structures `AddGroupSeminorm`, `GroupSeminorm`, `NonarchAddGroupSeminorm`, `AddGroupNorm`, `GroupNorm` and `NonarchAddGroupNorm` follow the definition above. Each norm structure extends the seminorm structure with one field, for example `GroupNorm` extends `GroupSeminorm` with `eq_one_of_map_eq_zero'`. The classes `GroupNormClass`, `AddGroupNormClass` and `NonarchAddGroupSeminormClass` let general lemmas apply to all of them. The construction `GroupNorm.toNormedGroup` turns a group norm into the norm of a normed group, with the distance $d(x, y) = f(x y^{-1})$.

<?decl GroupNorm?>
<?decl NonarchAddGroupNorm?>
:::

**Definition (topology of a family of seminorms).** Let $(p_i)_{i \in I}$ be a family of seminorms on $E$. For a finite set $s \subseteq I$, let $p_s = \max_{i \in s} p_i$, with $p_\emptyset = 0$. The basis sets of the family are the balls $B_{p_s}(0, r)$ for $s$ finite and $r > 0$. The topology of the family is the topology in which a set $U$ is open when for each $x \in U$ there is a basis set $B$ with $x + B \subseteq U$.

A finite maximum of seminorms is a seminorm, so each basis set is a ball of one seminorm. A space whose topology is the topology of a family is said to have its topology given by the family.

::: mathlib
`SeminormFamily.basisSets` · `Mathlib.Analysis.LocallyConvex.WithSeminorms`

A `SeminormFamily 𝕜 E ι` is a function `ι → Seminorm 𝕜 E`. The set `SeminormFamily.basisSets p` is the set of balls `(s.sup p).ball 0 r` for `s : Finset ι` and `0 < r`, as `SeminormFamily.basisSets_iff` states. The finite supremum `s.sup p` is the supremum in the lattice of seminorms, which is the pointwise maximum.

<?decl SeminormFamily.basisSets?>
:::

**Definition (bounded linear map).** Let $(p_i)_{i \in I}$ be a family of seminorms on $E$ and $(q_j)_{j \in J}$ a family on $F$. A linear map $f : E \to F$ is bounded for the two families if for each $j \in J$ there are a finite set $s \subseteq I$ and a constant $C \ge 0$ with $q_j(f(x)) \le C \, p_s(x)$ for all $x \in E$.

::: mathlib
`Seminorm.IsBounded` · `Mathlib.Analysis.LocallyConvex.WithSeminorms`

The predicate `Seminorm.IsBounded p q f` is `∀ i, ∃ s : Finset ι, ∃ C : ℝ≥0, (q i).comp f ≤ C • s.sup p`, for a semilinear map `f`. The lemma `Seminorm.IsBounded.of_real` accepts a real constant, and `Seminorm.isBounded_sup` gives the bound for a finite supremum of the target seminorms.

<?decl Seminorm.IsBounded?>
:::

### Theorems and proofs

**Proposition (first properties of a seminorm).** Let $p$ be a seminorm on $E$. Then $p(x) \ge 0$ and $|p(x) - p(y)| \le p(x - y)$ for all $x, y$. The function $p$ is convex. For $r > 0$, the ball $B_p(0, r)$ is convex, balanced and absorbent. The set $\{x \mid p(x) = 0\}$ is a subspace of $E$.

*Proof.* First, $0 = p(0) = p(x - x) \le p(x) + p(-x) = 2 p(x)$. Next, $p(x) \le p(x - y) + p(y)$, and by symmetry $p(y) \le p(y - x) + p(x) = p(x - y) + p(x)$, which gives the second claim. For $0 \le t \le 1$, $p(t x + (1 - t) y) \le t \, p(x) + (1 - t) \, p(y)$, so $p$ is convex, and the ball, a sublevel set of a convex function, is convex. If $p(x) < r$ and $|a| \le 1$, then $p(a x) = |a| \, p(x) < r$, so the ball is balanced. For $x \in E$ and $|c| > p(x) / r$, the vector $c^{-1} x$ is in the ball, so $x \in c \, B_p(0, r)$, and the ball is absorbent. Last, if $p(x) = p(y) = 0$, then $0 \le p(a x + b y) \le |a| p(x) + |b| p(y) = 0$. $\square$

**Proposition (group norms).** (1) Let $f$ be a group norm on a group $G$ with multiplication. Then $f \ge 0$, and $d(x, y) = f(x y^{-1})$ is a metric on $G$. (2) Let $f$ be a nonarchimedean group norm on an additive group $G$. Then $d(x, y) = f(x - y)$ is a metric that satisfies $d(x, z) \le \max(d(x, y), d(y, z))$.

*Proof.* (1) First, $0 = f(1) = f(x x^{-1}) \le f(x) + f(x^{-1}) = 2 f(x)$. Then $d(x, x) = f(1) = 0$, and $d(x, y) = 0$ gives $x y^{-1} = 1$, so $x = y$. Since $(x y^{-1})^{-1} = y x^{-1}$, $d$ is symmetric. Since $x z^{-1} = (x y^{-1})(y z^{-1})$, the triangle inequality for $f$ gives the triangle inequality for $d$. (2) The same steps apply, with $x - z = (x - y) + (y - z)$ and the maximum in place of the sum. $\square$

::: mathlib
`NonarchAddGroupNorm` · `Mathlib.Analysis.Normed.Group.Seminorm`

The structure `NonarchAddGroupNorm G` extends `NonarchAddGroupSeminorm G` with `eq_zero_of_map_eq_zero'`. The field of the ultrametric inequality is `add_le_max'`. The $p$-adic norm on $\mathbb{Z}$ in the examples below is of this kind.
:::

**Theorem (topology of a family of seminorms).** Let $(p_i)_{i \in I}$ be a family of seminorms on a vector space $E$ over a normed field $\mathbb{K}$. Then:
1. the basis sets of the family form a basis of the neighborhoods of $0$ for the topology of the family, and their translates $x + B$ form a basis at $x$;
2. with this topology, $E$ is a topological vector space;
3. each $p_i$ is continuous;
4. if $\mathbb{K}$ is $\mathbb{R}$ or $\mathbb{C}$, then $E$ is a locally convex space: $0$ has a basis of convex neighborhoods.

*Proof.* Let $\mathcal{B}$ be the set of basis sets. A general criterion of the theory of topological vector spaces states that a set $\mathcal{B}$ of subsets of $E$ is a basis at $0$ of a unique topology that satisfies (1) and makes $E$ a topological vector space, if $\mathcal{B}$ has the six properties below. Check each of them, with $U = B_{p_s}(0, r) \in \mathcal{B}$.

(a) $\mathcal{B}$ is not empty, each $B \in \mathcal{B}$ contains $0$, and the intersection of two sets of $\mathcal{B}$ contains a third. For two sets $B_{p_s}(0, r)$ and $B_{p_t}(0, r')$, the set $B_{p_{s \cup t}}(0, \min(r, r'))$ is in both, since $p_{s \cup t} \ge p_s$ and $p_{s \cup t} \ge p_t$.

(b) There is $V \in \mathcal{B}$ with $V + V \subseteq U$. Take $V = B_{p_s}(0, r / 2)$, by the triangle inequality.

(c) There is $V \in \mathcal{B}$ with $-V \subseteq U$. Take $V = U$, since $p_s(-x) = p_s(x)$.

(d) There are $V \in \mathcal{B}$ and $\varepsilon > 0$ with $a V \subseteq U$ for $|a| < \varepsilon$. Take $V = U$ and $\varepsilon = 1$, since $p_s(a x) = |a| \, p_s(x)$.

(e) For each $x \in E$, $a x \in U$ for all small $a$. Indeed $p_s(a x) = |a| \, p_s(x) < r$ when $|a| \, (p_s(x) + 1) < r$.

(f) For each scalar $a$, there is $V \in \mathcal{B}$ with $a V \subseteq U$. If $a = 0$, take $V = U$, since $0 \in U$. If not, take $V = B_{p_s}(0, r / |a|)$.

This gives (1) and (2). For (3), let $x \in E$ and $\varepsilon > 0$. The set $B = B_{p_i}(0, \varepsilon)$ is in $\mathcal{B}$, with $s = \{i\}$. For $y \in x + B$, the proposition above gives $|p_i(y) - p_i(x)| \le p_i(y - x) < \varepsilon$. So $p_i$ is continuous at $x$. For (4), view $E$ as a real vector space. Each set of $\mathcal{B}$ is a ball of the seminorm $p_s$, so it is convex by the proposition above, and $\mathcal{B}$ is a basis of convex neighborhoods of $0$. $\square$

The topology of the family is also the coarsest topology on $E$ that makes each map $x \mapsto p_i(x - y)$ continuous. The library states the form at $0$ as `SeminormFamily.filter_eq_iInf`: the filter of neighborhoods of $0$ is the infimum of the inverse images under the $p_i$ of the neighborhoods of $0$ in $\mathbb{R}$.

::: mathlib
`SeminormFamily.moduleFilterBasis` · `Mathlib.Analysis.LocallyConvex.WithSeminorms`

The criterion of the proof is the structure `ModuleFilterBasis`, and `ModuleFilterBasis.topology` is its topology. The properties (a) to (f) are the lemmas `SeminormFamily.basisSets_intersect`, `SeminormFamily.basisSets_add`, `SeminormFamily.basisSets_smul` and their neighbors, and `SeminormFamily.addGroupFilterBasis` is the intermediate structure for the group. The predicate `WithSeminorms p` states that the topology of `E` is `p.moduleFilterBasis.topology`, by its field `WithSeminorms.topology_eq_withSeminorms`. The continuity of each $p_i$ is `WithSeminorms.continuous_seminorm`.

<?decl SeminormFamily.moduleFilterBasis?>
:::

::: mathlib
`WithSeminorms.toLocallyConvexSpace` · `Mathlib.Analysis.LocallyConvex.WithSeminorms`

The statement gives `LocallyConvexSpace ℝ E` from `WithSeminorms p`, over a normed field `𝕜` that is a normed algebra over $\mathbb{R}$. The proof applies `LocallyConvexSpace.ofBasisZero` to the basis sets and `Seminorm.convex_ball` to each of them.

<?decl WithSeminorms.toLocallyConvexSpace?>
:::

**Theorem (continuity criterion).** Let the topology of $E$ be given by a family $(p_i)_{i \in I}$ and the topology of $F$ by a family $(q_j)_{j \in J}$. If a linear map $f : E \to F$ is bounded for the two families, then $f$ is continuous.

*Proof.* By linearity, $f(x + y) - f(x) = f(y)$, so it is enough to prove continuity at $0$. Let $U = B_{q_t}(0, r)$ be a basis set of $F$, with $t \subseteq J$ finite. For each $j \in t$, choose a finite set $s_j \subseteq I$ and $C_j \ge 0$ with $q_j \circ f \le C_j \, p_{s_j}$. Let $s$ be the union of the sets $s_j$ and $C = 1 + \max_{j \in t} C_j$. Then $p_{s_j} \le p_s$, so $q_j(f(x)) \le C \, p_s(x)$ for each $j \in t$. If $p_s(x) < r / C$, then $q_t(f(x)) < r$. So $f$ maps the basis set $B_{p_s}(0, r / C)$ into $U$, and $f$ is continuous at $0$. $\square$

The converse also holds. If $f$ is continuous, then each $q_j \circ f$ is a continuous seminorm on $E$, and `Seminorm.bound_of_continuous` bounds a continuous seminorm by $C \, p_s$ for a finite set $s$.

::: mathlib
`WithSeminorms.continuous_of_isBounded` · `Mathlib.Analysis.LocallyConvex.WithSeminorms`

The statement takes `WithSeminorms p`, `WithSeminorms q`, a semilinear map `f` and `Seminorm.IsBounded p q f`, and gives `Continuous f`. The proof in the library reduces to the continuity of each `(q i).comp f` and uses `Seminorm.continuous_of_le`.

<?decl WithSeminorms.continuous_of_isBounded?>
:::

### Examples

**Example (a linear functional).** For a linear functional $\varphi : E \to \mathbb{K}$, the function $p(x) = |\varphi(x)|$ is a seminorm, since $\varphi$ is linear and $|\cdot|$ is a norm. The set where $p = 0$ is the kernel of $\varphi$. A family of such seminorms gives the weak topologies of Section 4: for the family of the coordinates $x \mapsto |x_i|$ on $\mathbb{K}^I$, a basis set is $\{x \mid \max_{i \in s} |x_i| < r\}$, and the topology is the product topology.

**Example (uniform convergence on compact sets).** On the space $C(\mathbb{R})$ of continuous functions $\mathbb{R} \to \mathbb{R}$, the function $p_n(f) = \sup_{|t| \le n} |f(t)|$ is a seminorm for each $n \in \mathbb{N}$, and not a norm, since it is $0$ on each function that vanishes on $[-n, n]$. The family is increasing, so $p_s = p_{\max s}$ and the balls $B_{p_n}(0, r)$ are a basis at $0$. A sequence converges for the topology if and only if it converges uniformly on each $[-n, n]$. The evaluation $f \mapsto f(t)$ is bounded, with $|f(t)| \le p_n(f)$ for $n \ge |t|$, so it is continuous by the criterion. Multiplication by a fixed $g \in C(\mathbb{R})$ is bounded, with $p_n(g f) \le p_n(g) \, p_n(f)$.

**Example (functions that are not seminorms).** On $\mathbb{R}$, the function $x \mapsto x^2$ is not a seminorm, since $(2 x)^2 \ne 2 x^2$ for $x \ne 0$. The function $x \mapsto \min(|x|, 1)$ is a group norm on the additive group $\mathbb{R}$ and not a seminorm, since it is bounded.

**Example (group norms).** For a prime $\ell$, the function $f(n) = \ell^{-v(n)}$ on $\mathbb{Z}$, with $v(n)$ the exponent of $\ell$ in $n$ and $f(0) = 0$, is a nonarchimedean group norm: $v(n + m) \ge \min(v(n), v(m))$ gives $f(n + m) \le \max(f(n), f(m))$. On the multiplicative group of positive reals, $f(x) = |\log x|$ is a group norm, and its metric is $d(x, y) = |\log x - \log y|$.

### The library around it

Section 1 of this chapter lists the lattice of seminorms, their balls and the rescaling lemmas. Section 2 lists the predicate `WithSeminorms` and its lemmas on bases, convergence and products. The lemmas used in this section are:

- `Seminorm.convex_ball`, `Seminorm.balanced_ball_zero` and `Seminorm.absorbent_ball_zero`: a ball of a seminorm at $0$ is convex, balanced and absorbent.
- `abs_sub_map_le_sub`: the inequality $|f(x) - f(y)| \le f(x - y)$ for each group seminorm.
- `Seminorm.continuous_of_le`: a seminorm below a continuous seminorm is continuous.
- `Seminorm.bound_of_continuous`: a continuous seminorm is bounded by a multiple of a finite supremum of the family.

### Exercises

1. (A) Show that the maximum of two seminorms is a seminorm, and that the minimum of the seminorms $|x|$ and $|y|$ on $\mathbb{R}^2$ is not a seminorm.
2. (A) Show that a seminorm $p$ is a norm if and only if the topology of the family $\{p\}$ is Hausdorff.
3. (B) Let $f$ be a nonarchimedean group seminorm. Show that $f(x + y) = \max(f(x), f(y))$ when $f(x) \ne f(y)$.
4. (B) On $C(\mathbb{R})$ with the family $(p_n)$, show that the map $f \mapsto \int_0^1 f(t) \, dt$ is bounded, and find $n$ and $C$.
5. (B) Show that the topology of a family $(p_i)$ is Hausdorff if and only if for each $x \ne 0$ there is $i$ with $p_i(x) > 0$.
6. (C) On $C(\mathbb{R})$, show that no single seminorm $q$ gives the topology of the family $(p_n)$. Use the continuity criterion and its converse to bound $q$ by $C \, p_n$, and find a function on which this bound fails.

### Notes and history

In the books of Bourbaki and of Schaefer, the topology of a family of seminorms is built from a basis at $0$, as in this section. Mathlib builds the topology of a family with the same construction, as a filter basis of the module.

### Reference

<?reference?>
