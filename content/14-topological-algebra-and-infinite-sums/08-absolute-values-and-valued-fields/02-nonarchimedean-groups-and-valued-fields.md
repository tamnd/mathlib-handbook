---
title: Nonarchimedean groups and valued fields
kind: theory
modules:
  - Mathlib.Topology.Algebra.Nonarchimedean.Basic
  - Mathlib.Topology.Algebra.Nonarchimedean.Bases
  - Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
  - Mathlib.Topology.Algebra.Nonarchimedean.Completion
  - Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
  - Mathlib.Topology.Algebra.Valued.ValuationTopology
  - Mathlib.Topology.Algebra.Valued.ValuedField
  - Mathlib.Topology.Algebra.Valued.NormedValued
  - Mathlib.Topology.Algebra.WithZeroTopology
  - Mathlib.Topology.Algebra.LinearTopology
  - Mathlib.Topology.Algebra.TopologicallyNilpotent
  - Mathlib.Topology.Algebra.IsOpenUnits
  - Mathlib.Topology.Algebra.ValuativeRel.Completion
explains:
  E3: [NonarchimedeanAddGroup, Ideal.adicTopology, Valued, Valued.locally_const, Valued.valuedCompletion]
  E2: [NonarchimedeanRing, NonarchimedeanRing.mul_subset, NonarchimedeanAddGroup.nonarchimedean_of_emb, NonarchimedeanAddGroup.prod_subset, NonarchimedeanAddGroup.exists_openAddSubgroup_separating, NonarchimedeanAddGroup.instTotallySeparated, instNonarchimedeanAddGroupCompletion, RingSubgroupsBasis, RingSubgroupsBasis.topology, RingSubgroupsBasis.hasBasis_nhds_zero, Ideal.hasBasis_nhds_zero_adic, Ideal.nonarchimedean, IsAdic, isAdic_iff, Valued.v, Valued.mk', Valued.mem_nhds_zero, Valued.isClopen_ball, Valued.isOpen_sphere, Valued.isClopen_integer, Valued.discreteTopology_of_forall_map_eq_one, Valuation.subgroups_basis, Valued.continuous_valuation, Valued.extension_extends, Valued.continuous_extension, Valued.completable, ValuedRing.separated, NormedField.toValued, WithZeroTopology.isOpen_iff, WithZeroTopology.nhds_of_ne_zero, WithZeroTopology.hasBasis_nhds_zero, NonarchimedeanGroup.instTotallySeparated, Valuation.hasBasis_nhds_coe_zero, UniformSpace.Completion.isValuativeTopology, Valuation.compatible_extension, Valuation.isEquiv_extension]
  E1: auto
lower:
  NonarchimedeanGroup.instTotallySeparated: "the multiplicative form of NonarchimedeanAddGroup.instTotallySeparated, with the same proof by cosets of open subgroups"
  Valuation.hasBasis_nhds_coe_zero: "the balls at 0 of the extended valuation, the form for a compatible valuation of the neighbourhoods in Valued.valuedCompletion"
  UniformSpace.Completion.isValuativeTopology: "the valuative form of Valued.valuedCompletion: the completion has the topology of its relation"
  Valuation.compatible_extension: "the compatibility of the extension, a consequence of Valuation.isEquiv_extension for the canonical valuation"
  Valuation.isEquiv_extension: "the extension of Valued.valuedCompletion keeps the equivalence of two compatible valuations, by closure of one set of pairs"
families: []
requires: [V06, V13, V14.C01, V14.C02, V14.C03, V14.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Nonarchimedean groups and valued fields

### Overview

The $p$-adic absolute value satisfies the strong triangle inequality $|x + y|_p \le \max(|x|_p, |y|_p)$. As a result, the ball $\{x : |x|_p < r\}$ is an additive subgroup, every point of a ball is a centre of it, and every ball is both open and closed. This section studies the topologies with this property. A nonarchimedean group is a topological group in which every neighbourhood of $0$ contains an open subgroup. The main sources of such groups are the $I$-adic topology of a commutative ring and the topology of a valuation.

### Definitions

A topological additive group $G$ is *nonarchimedean* when every neighbourhood of $0$ contains an open subgroup. A topological ring is *nonarchimedean* when its additive group is.

Let $R$ be a commutative ring and $I$ an ideal. The *$I$-adic topology* on $R$ is the topology in which the neighbourhoods of $x$ are the sets that contain $x + I^n$ for some $n$. A topology on $R$ is *$I$-adic* when it is this topology.

Let $\Gamma_0$ be a linearly ordered commutative group with a zero adjoined, such as $\{0\} \cup \{\gamma^k : k \in \mathbb{Z}\}$ or $[0, \infty)$ under multiplication. A *valuation* $v : R \to \Gamma_0$ satisfies $v(0) = 0$, $v(1) = 1$, $v(xy) = v(x)v(y)$ and $v(x + y) \le \max(v(x), v(y))$. Its *topology* is the group topology on $R$ in which a set is a neighbourhood of $0$ when it contains a ball $\{x : v(x) < \gamma\}$ for some $\gamma \ne 0$ in the value group. A ring with this topology is a *valued ring*. The set $\Gamma_0$ carries the topology in which a set $U$ is open when $0 \notin U$ or $U$ contains an interval $\{\delta : \delta < \gamma\}$ with $\gamma \ne 0$; every nonzero point is isolated.

::: mathlib
`NonarchimedeanAddGroup` · `Mathlib.Topology.Algebra.Nonarchimedean.Basic`

The class `NonarchimedeanAddGroup G`, which extends `IsTopologicalAddGroup G` with the field `is_nonarchimedean : ∀ U ∈ 𝓝 0, ∃ V : OpenAddSubgroup G, (V : Set G) ⊆ U`. The class `NonarchimedeanRing R` is the same condition for a ring. The multiplicative form is `NonarchimedeanGroup`.

<?decl NonarchimedeanAddGroup?>
<?decl NonarchimedeanRing?>
:::

::: mathlib
`Ideal.adicTopology` · `Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology`

The definition `Ideal.adicTopology I : TopologicalSpace R`, built from the basis `Ideal.adic_basis` of submodules. The predicate `IsAdic I` says that the given topology on `R` is this topology, and `isAdic_iff` tests it by `(∀ n, IsOpen (I ^ n)) ∧ ∀ s ∈ 𝓝 0, ∃ n, (I ^ n : Set R) ⊆ s`.

<?decl Ideal.adicTopology?>
<?decl isAdic_iff?>
:::

::: mathlib
`Valued` · `Mathlib.Topology.Algebra.Valued.ValuationTopology`

The class `Valued R Γ₀` holds a valuation `Valued.v : Valuation R Γ₀`, a uniform structure and the field `is_topological_valuation`, which says that the neighbourhoods of `0` are the sets that contain a ball `{x | v.restrict x < γ}`. The map `v.restrict` takes values in the value group of `v`, the part of `Γ₀` that `v` reaches. The constructor `Valued.mk'` builds the instance from a valuation. The topology on `Γ₀` is `WithZeroTopology`, with the test `WithZeroTopology.isOpen_iff`.

<?decl Valued?>
<?decl Valued.mk'?>
<?decl WithZeroTopology.isOpen_iff?>
:::

### Theorems and proofs

**Theorem (Nonarchimedean groups are totally separated).** Let $G$ be a Hausdorff nonarchimedean group and $a \ne b$ in $G$. Then there is a set that is open and closed, contains $a$ and does not contain $b$. So $G$ is totally separated, and in particular totally disconnected.

*Proof.* Since $G$ is Hausdorff, there is a neighbourhood $U$ of $0$ with $b - a \notin U$. Choose an open subgroup $V \subseteq U$. The coset $a + V$ is open, since translation is a homeomorphism. Its complement is the union of the other cosets of $V$, each of them open, so $a + V$ is also closed. It contains $a$ and does not contain $b$, because $b - a \notin V$. A set $C$ that is open and closed separates $G$ into $C$ and $G \setminus C$, so the connected component of $a$ lies in $C$, and it does not contain $b$. $\square$

::: mathlib
`NonarchimedeanAddGroup.instTotallySeparated` · `Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected`

The instance `TotallySeparatedSpace G` for a Hausdorff nonarchimedean group. The step of the proof is `NonarchimedeanAddGroup.exists_openAddSubgroup_separating`, with the conclusion `∃ V, Disjoint (a +ᵥ ↑V) (b +ᵥ ↑V)`.

<?decl NonarchimedeanAddGroup.instTotallySeparated?>
<?decl NonarchimedeanAddGroup.exists_openAddSubgroup_separating?>
:::

**Corollary.** Let $G$ be a Hausdorff group, written multiplicatively, in which each neighbourhood of $1$ contains an open subgroup. Then $G$ is totally separated.

*Proof.* The proof of the theorem applies word for word: replace $b - a$ by $a^{-1}b$, the neighbourhood of $0$ by a neighbourhood of $1$, and the coset $a + V$ by $aV$. $\square$

**Theorem (The adic topology is nonarchimedean).** Let $I$ be an ideal of a commutative ring $R$. Then the $I$-adic topology makes $R$ a nonarchimedean topological ring, and each $I^n$ is an open subgroup.

*Proof.* The sets $I^n$ are additive subgroups and they decrease, so they form a filter basis at $0$, and the sets $x + I^n$ define a group topology on $(R, +)$ by the criterion of Chapter 1. Multiplication is continuous at $(x, y)$: from $(x + a)(y + b) - xy = xb + ay + ab$ and $a, b \in I^n$, the difference lies in $I^n$, since $I^n$ is an ideal. Each $I^n$ is a neighbourhood of every one of its points, so it is open, and every neighbourhood of $0$ contains some $I^n$. $\square$

::: mathlib
`Ideal.nonarchimedean` · `Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology`

The statement `NonarchimedeanRing R` for the topology `Ideal.adicTopology I`. The neighbourhoods of $0$ are given by `Ideal.hasBasis_nhds_zero_adic`. The general device behind it is `RingSubgroupsBasis` of `Mathlib.Topology.Algebra.Nonarchimedean.Bases`: a family of additive subgroups with the conditions of the proof defines a ring topology, by `RingSubgroupsBasis.topology`.

<?decl Ideal.nonarchimedean?>
<?decl RingSubgroupsBasis.topology?>
:::

**Theorem (Balls and spheres of a valuation).** Let $R$ be a valued ring and $\gamma \ne 0$ in the value group. Then the ball $B_\gamma = \{x : v(x) < \gamma\}$ is an open and closed subgroup, and the sphere $S_\gamma = \{x : v(x) = \gamma\}$ is open. So $R$ is a nonarchimedean ring, and $v$ is locally constant on $R \setminus \{0\}$.

*Proof.* The ball is a subgroup: $v(0) = 0 < \gamma$, $v(-x) = v(x)$, and $v(x + y) \le \max(v(x), v(y)) < \gamma$. It is a neighbourhood of $0$, so the subgroup $B_\gamma$ is open: for $x \in B_\gamma$, the set $x + B_\gamma = B_\gamma$ is a neighbourhood of $x$. An open subgroup is closed. For the sphere, let $v(x) = \gamma$ and $v(y - x) < \gamma$. Then $v(y) \le \max(v(x), v(y - x)) = \gamma$, and $\gamma = v(x) \le \max(v(y), v(x - y))$ forces $v(y) \ge \gamma$. So $x + B_\gamma \subseteq S_\gamma$, and $S_\gamma$ is open. Every $x$ with $v(x) \ne 0$ lies in the open set $S_{v(x)}$, on which $v$ is constant. $\square$

::: mathlib
`Valued.locally_const` · `Mathlib.Topology.Algebra.Valued.ValuationTopology`

The statement `v x ≠ 0 → {y | v y = v x} ∈ 𝓝 x`. The other facts of the theorem are `Valued.isClopen_ball`, `Valued.isOpen_sphere` and `Valued.isClopen_integer`, the last for the ring of integers $\{x : v(x) \le 1\}$. The criterion of neighbourhoods is `Valued.mem_nhds_zero`, and `Valued.continuous_valuation` gives the continuity of $v$ into $\Gamma_0$ on a division ring.

<?decl Valued.locally_const?>
<?decl Valued.isClopen_ball?>
<?decl Valued.continuous_valuation?>
:::

**Theorem (Extension to the completion).** Let $K$ be a valued field and $\hat K$ its completion. Then $v$ extends to a continuous valuation $\hat v : \hat K \to \Gamma_0$, and $\hat K$ is a valued field with $\hat v$.

*Proof.* Let $(x_n)$ be a Cauchy sequence in $K$ with limit $\xi \in \hat K$. The proof for Cauchy filters is the same. If $x_n \to 0$, set $\hat v(\xi) = 0$. Otherwise there is $\gamma \ne 0$ such that $v(x_n) \ge \gamma$ for infinitely many $n$. Since the sequence is Cauchy, $v(x_n - x_m) < \gamma$ for $n, m \ge N$. For such $n, m$ with $v(x_n) \ge \gamma$, the sphere argument of the previous proof gives $v(x_m) = v(x_n)$. So $v(x_n)$ is constant for $n \ge N$, and $\hat v(\xi)$ is this value. It does not depend on the sequence, since two sequences with the same limit have differences that tend to $0$. The rules of a valuation pass to the limit, as each holds for the terms. Continuity of $\hat v$ follows because $\hat v$ is constant on the closure of each sphere $S_\gamma$ with $\gamma \ne 0$. The fact that $\hat K$ is a field is the theorem of Chapter 3 on completions of fields: the valuation topology satisfies its condition, since a Cauchy filter that does not tend to $0$ has its valuations bounded below. $\square$

::: mathlib
`Valued.valuedCompletion` · `Mathlib.Topology.Algebra.Valued.ValuedField`

The instance `Valued (UniformSpace.Completion K) Γ₀` for a valued field `K`. The extension is `Valued.extension`, with `Valued.extension_extends` and `Valued.continuous_extension`. The condition of Chapter 3 is `Valued.completable : CompletableTopField K`, and `ValuedRing.separated` gives the Hausdorff property.

<?decl Valued.valuedCompletion?>
<?decl Valued.completable?>
<?decl Valued.continuous_extension?>
:::

**Proposition (The completion with a valuative relation).** Let $K$ be a field with a valuative relation and a uniform structure for which $K$ is a uniform additive group with a valuative topology. Let $v$ and $v'$ be valuations of $K$ that are compatible with the relation, with the extensions $\hat v$ and $\hat v'$ to $\hat K$ of Section 3, and give $\hat K$ the relation of the extension of the canonical valuation.

1. The balls $\{\xi \in \hat K : \hat v(\xi) < \gamma\}$, for $\gamma \ne 0$ in the value group of $\hat v$, form a basis of neighbourhoods of $0$ in $\hat K$.
2. The topology of $\hat K$ is the valuative topology of its relation.
3. The extensions are equivalent: $\hat v(\xi) \le \hat v(\eta)$ if and only if $\hat v'(\xi) \le \hat v'(\eta)$. In particular, $\hat v$ is compatible with the relation of $\hat K$.

*Proof idea.* For part 1, the balls $B_\gamma$ of $v$ form a basis at $0$ in $K$. The map $K \to \hat K$ is a dense embedding into a regular space, so the closures $\overline{B_\gamma}$ form a basis at $0$ in $\hat K$. Since $\hat v$ is locally constant away from $0$ and extends $v$, the closure $\overline{B_\gamma}$ is the ball of $\hat v$ with the same radius. Part 2 is part 1 for the canonical valuation. For part 3, the set $\{(x, y) \in K^2 : v(x) \le v(y)\}$ is the set for $v'$, because both valuations are compatible with the same relation. Its closure in $\hat K^2$ is $\{(\xi, \eta) : \hat v(\xi) \le \hat v(\eta)\}$, by the same local constancy, and the same holds for $v'$. So the two relations on $\hat K$ are equal. The relation of $\hat K$ comes from the extension of the canonical valuation, so the equivalence gives the compatibility of $\hat v$. $\square$

::: mathlib
`Valuation.isEquiv_extension` · `Mathlib.Topology.Algebra.ValuativeRel.Completion`

The statement `v.extension.IsEquiv v'.extension` for two valuations with `[v.Compatible]` and `[v'.Compatible]`, and its proof uses `Valuation.closure_image_coe_le`. Part 1 is `Valuation.hasBasis_nhds_coe_zero`, part 2 is the instance `UniformSpace.Completion.isValuativeTopology`, and the compatibility is the instance `Valuation.compatible_extension`. The step on closures of a basis is `Filter.HasBasis.hasBasis_of_isDenseInducing`.

<?decl Valuation.isEquiv_extension?>
<?decl Valuation.hasBasis_nhds_coe_zero?>
<?decl UniformSpace.Completion.isValuativeTopology?>
<?decl Valuation.compatible_extension?>
:::

### Examples

**Example (The p-adic topology on the integers).** On $\mathbb{Z}$ the $(p)$-adic topology has the neighbourhoods $x + p^n \mathbb{Z}$. It is Hausdorff, because $\bigcap_n p^n \mathbb{Z} = 0$, and it is the topology of the valuation $v(x) = p^{-\operatorname{ord}_p x}$. The sequence $1, 1 + p, 1 + p + p^2, \dots$ is Cauchy and has no limit in $\mathbb{Z}$; the completion is the ring $\mathbb{Z}_p$ of $p$-adic integers, `PadicInt p` of `Mathlib.NumberTheory.Padics.PadicIntegers`. The group $\mathbb{Z}_p$ is totally separated, as is every nonarchimedean Hausdorff group, but it is compact.

**Example (Ultrametric normed fields).** A normed field whose distance is ultrametric is a valued field with values in $[0, \infty)$. This applies to $\mathbb{Q}_p$. Conversely, a valued field whose value group embeds in $(0, \infty)$ carries a norm.

::: mathlib
`NormedField.toValued` · `Mathlib.Topology.Algebra.Valued.NormedValued`

The definition `[NormedField K] [IsUltrametricDist K] → Valued K ℝ≥0`. It is a definition and not an instance, to avoid two uniform structures on one field. The converse is `Valued.toNormedField`, under `Valued.v.RankOne`.

<?decl NormedField.toValued?>
<?decl Valued.toNormedField?>
:::

**Example (A counterexample: groups that are not nonarchimedean).** The real line is not nonarchimedean. An open subgroup of $\mathbb{R}$ contains an interval $(-\varepsilon, \varepsilon)$ and so all of $\mathbb{R}$, and the neighbourhood $(-1, 1)$ of $0$ contains no open subgroup. A second counterexample concerns the adic topology: for the ideal $I = R$, every $I^n$ equals $R$, and the $I$-adic topology is the indiscrete topology, which is nonarchimedean and not Hausdorff. The $I$-adic topology is Hausdorff exactly when $\bigcap_n I^n = 0$.

**Remark (Common errors).** The class `Valued` holds data: a uniform structure and a valuation. On a field that already has a topology, such as `ℚ_[p]` or `ℝ`, an instance from `Valued.mk'` gives a second topology, and lemmas about the two do not match. Use `NormedField.toValued` or the instance of the library for the field, and build `Valued.mk'` only on a type synonym such as `WithVal v` of `Mathlib.Topology.Algebra.Valued.WithVal`. A second error is to compare valuations in `Γ₀` when the lemmas are stated with `v.restrict`, which takes values in the value group of `v`.

### The library around it

The modules `Nonarchimedean.Basic`, `Bases` and `AdicTopology` treat nonarchimedean groups and rings, their bases of subgroups, and the adic topology. The lemmas `NonarchimedeanAddGroup.nonarchimedean_of_emb` and `NonarchimedeanAddGroup.prod_subset` show that the class passes to open embeddings and products, and `instNonarchimedeanAddGroupCompletion` that it passes to completions. The modules `Valued.ValuationTopology` and `Valued.ValuedField` treat valued rings and fields and their completions. Further modules treat the synonym `WithVal` and the locally compact valued fields (`Valued.LocallyCompact`).

- `NonarchimedeanGroup.instTotallySeparated`: the instance `TotallySeparatedSpace G` for a Hausdorff group with the class `NonarchimedeanGroup G`, the multiplicative form of the theorem.

Linear topologies are in `Mathlib.Topology.Algebra.LinearTopology`. A topology on an $R$-module $M$ is $R$-linear (`IsLinearTopology R M`) when the submodules of $M$ that are neighbourhoods of $0$ form a basis of $\mathcal{N}(0)$. For a ring, `IsLinearTopology R R` asks for a basis of left ideals, and the pair `IsLinearTopology R R` and `IsLinearTopology Rᵐᵒᵖ R` asks for a basis of two-sided ideals (`isLinearTopology_iff_hasBasis_twoSidedIdeal`). The lemma `isLinearTopology_iff_hasBasis_submodule` restates the definition, and `isLinearTopology_iff_hasBasis_open_ideal` is the form for a topological ring, with open ideals. A discrete topology is linear (`IsLinearTopology.instOfDiscreteTopology`), and the $I$-adic topology is linear, because its basis $I^n$ consists of ideals. In a linear topology on $R$, $a_n b_n \to 0$ as soon as $b_n \to 0$, with no condition on $a_n$ (`IsLinearTopology.tendsto_mul_zero_of_right`): when $b_n$ lies in a left ideal $J$, so does $a_n b_n$.

The module `Mathlib.Topology.Algebra.TopologicallyNilpotent` calls $a$ topologically nilpotent when $a^n \to 0$ (`IsTopologicallyNilpotent`). A nilpotent element is topologically nilpotent (`IsNilpotent.isTopologicallyNilpotent`), and a continuous homomorphism of monoids with zero preserves the property (`IsTopologicallyNilpotent.map`). In a commutative ring with a linear topology, the topologically nilpotent elements form an ideal, the `topologicalNilradical`. The key step is the sum (`IsTopologicallyNilpotent.add`). Let $J$ be an open ideal. Choose $m$ and $n$ with $a^k \in J$ for $k \ge m$ and $b^k \in J$ for $k \ge n$; this holds for all large $k$ because $J$ is an ideal. For $k \ge m + n$, each term $\binom{k}{i} a^i b^{k-i}$ of $(a + b)^k$ has $i \ge m$ or $k - i \ge n$, so it lies in $J$. In the $p$-adic integers, $p$ is topologically nilpotent and not nilpotent.

The module `Mathlib.Topology.Algebra.IsOpenUnits` defines the class `IsOpenUnits M` for a topological monoid: the group of units is open in $M$ and has the subspace topology, that is, $M^\times \to M$ is an open embedding (`isOpenUnits_iff`). Topological groups, discrete monoids and $T_1$ groups with zero with continuous inversion have open units, and so does a ring with an $I$-adic topology when $I$ lies in the Jacobson radical (`IsOpenUnits.of_isAdic`). Products of two monoids with open units have open units.

### Exercises

1. (A) Show that in a nonarchimedean group every open subgroup is closed, and every coset of it is open and closed.
2. (A) Show that the $3$-adic sequence $\sum_{k < n} 3^k$ is Cauchy in $\mathbb{Z}$ and that its limit $\xi$ in $\mathbb{Z}_3$ satisfies $2\xi = -1$.
3. (A) Let $v$ be a valuation and $v(x) \ne v(y)$. Show that $v(x + y) = \max(v(x), v(y))$.
4. (B) Show that a nonarchimedean ring $R$ has, for every open subgroup $U$, an open subgroup $V$ with $V \cdot V \subseteq U$.
5. (B) Show that the $I$-adic topology on $R$ is Hausdorff exactly when $\bigcap_n I^n = 0$.
6. (B) Show that the trivial valuation, with $v(x) = 1$ for $x \ne 0$, gives the discrete topology. *Hint:* the ball $\{x : v(x) < 1\}$ is $\{0\}$.
7. (B) Show that $\mathbb{Z}_p$ has no connected subset with more than one point, and that it is not discrete.
8. (C) Let $K$ be a valued field and $\hat K$ its completion. Show that the value group of $\hat v$ equals the value group of $v$. *Hint:* use that $\hat v$ is locally constant away from $0$ and that $K$ is dense in $\hat K$.

### Notes and history

The $p$-adic numbers are the first example of a field with a nonarchimedean absolute value. Valuations with values in ordered groups extend the theory of absolute values. The Krull intersection theorem says that $\bigcap_n I^n = 0$ for a proper ideal $I$ of a Noetherian local ring, so the $I$-adic topology of such a ring is Hausdorff.

### Reference

<?reference?>
