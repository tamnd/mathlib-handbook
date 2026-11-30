---
title: Computing with filter bases
kind: theory
modules:
  - Mathlib.Order.Filter.Bases.Basic
explains:
  E2: [Filter.basis_sets, Filter.HasBasis.mem_of_mem, Filter.HasBasis.mem_of_superset, Filter.HasBasis.le_iff, Filter.HasBasis.ge_iff, Filter.HasBasis.le_basis_iff, Filter.HasBasis.map, Filter.HasBasis.comap, Filter.HasBasis.inf, Filter.HasBasis.inf_principal, Filter.HasBasis.prod, Filter.HasBasis.prod_self, Filter.HasBasis.tendsto_left_iff, Filter.HasBasis.tendsto_right_iff]
  E1: auto
lower:
  Filter.basis_sets: "the trivial basis of a filter by all its sets; it lets each rule on Filter.HasBasis apply to a filter with no chosen basis"
  Filter.HasBasis.mem_of_mem: "the direction of Filter.HasBasis.mem_iff that puts a basic set in the filter"
  Filter.HasBasis.mem_of_superset: "the direction of Filter.HasBasis.mem_iff that puts a superset of a basic set in the filter"
  Filter.HasBasis.le_iff: "the order of filters read through a basis of the smaller filter, a consequence of Filter.HasBasis.mem_iff"
  Filter.HasBasis.ge_iff: "the order of filters read through a basis of the larger filter, a consequence of Filter.HasBasis.mem_iff"
  Filter.HasBasis.le_basis_iff: "the combination of Filter.HasBasis.le_iff and Filter.HasBasis.ge_iff for two bases"
  Filter.HasBasis.map: "the basis of the image filter Filter.map, the images of the basic sets"
  Filter.HasBasis.comap: "the basis of the preimage filter Filter.comap, the preimages of the basic sets"
  Filter.HasBasis.inf: "the basis of an infimum of two filters, the pairwise intersections of the basic sets"
  Filter.HasBasis.inf_principal: "the case of Filter.HasBasis.inf with a principal filter, which needs no second index"
  Filter.HasBasis.prod: "the basis of the product filter, by Filter.HasBasis.comap and Filter.HasBasis.inf"
  Filter.HasBasis.prod_self: "the diagonal form of Filter.HasBasis.prod for the square of one filter"
  Filter.HasBasis.tendsto_left_iff: "the limit statement Filter.Tendsto read through a basis of the source filter"
  Filter.HasBasis.tendsto_right_iff: "the limit statement Filter.Tendsto read through a basis of the target filter"
families: []
requires: [V04, V13.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Computing with filter bases

### Overview

A filter has many sets. A proof about a filter usually needs only a few of them. The neighbourhood filter of a point of $\mathbb{R}$ contains all sets that contain an open interval around the point, but a proof of a limit uses only the intervals $(x - \varepsilon, x + \varepsilon)$. Section 1 of this chapter calls such a family a basis of the filter. It defines `Filter.HasBasis`, and it proves the membership rule `Filter.HasBasis.mem_iff`: a set is in the filter if and only if it contains a basic set.

This section collects the rules that make bases useful. They fall into three groups. The rules of the first group compare two filters through their bases. The rules of the second group compute a basis of a filter that comes from other filters: an image, a preimage, an infimum or a product. The rules of the third group read the limit statement `Filter.Tendsto` through bases. Together they turn the abstract limit "the image of $F$ is finer than $G$" back into the familiar form "for each $\varepsilon > 0$ there is a $\delta > 0$". So the $\varepsilon$-$\delta$ definitions of analysis come back as the basis form of each statement.

### Definitions

The section uses the notation of Section 1. A filter $F$ on $X$ has the basis $(s_i)_{p(i)}$ if, for each $t \subseteq X$,
$$t \in F \iff \exists i,\ p(i) \text{ and } s_i \subseteq t.$$
The predicate $p$ on the index set $I$ selects the indices that count. For the neighbourhoods of $x \in \mathbb{R}$, the index set is $\mathbb{R}$, the predicate is $\varepsilon > 0$ and the set $s_\varepsilon$ is the interval $(x - \varepsilon, x + \varepsilon)$.

For a map $m : X \to Y$, a filter $F$ on $X$ and a filter $G$ on $Y$, the image filter $m_{*}F$ and the preimage filter $m^{*}G$ are those of Section 1. The infimum $F \sqcap F'$ of two filters on $X$ is their greatest lower bound for the order of Section 1. Its members are the sets that contain $A \cap A'$ with $A \in F$ and $A' \in F'$. For a filter $F$ on $X$ and a filter $G$ on $Y$, the product filter $F \times G$ on $X \times Y$ is
$$F \times G = \mathrm{pr}_1^{*} F \sqcap \mathrm{pr}_2^{*} G,$$
the coarsest filter for which both projections tend to the given filters. Section 7 of this chapter describes its library. A map $f : X \to Y$ tends to $G$ along $F$ if $f_{*}F \le G$, that is, if $f^{-1}(t) \in F$ for each $t \in G$. Section 2 of this chapter studies this notion.

::: mathlib
`Filter.prod_eq_inf` · `Mathlib.Order.Filter.Defs`

The product filter `f ×ˢ g` is the infimum of the two preimage filters under the projections. The rules for bases of a product reduce to the rules for `comap` and for `⊓` through this equality.

<?decl Filter.prod_eq_inf?>
:::

### Theorems and proofs

#### Membership

The first rule says that each filter has a basis: the family of all its sets.

**Proposition.** Let $F$ be a filter on $X$. The sets $t$ with $t \in F$ form a basis of $F$, with the identity as the family of sets.

*Proof.* Let $u \subseteq X$. If $u \in F$, then $u$ is a member of $F$ that is contained in $u$. If some $t \in F$ satisfies $t \subseteq u$, then $u \in F$ by axiom 2 of a filter. $\square$

::: mathlib
`Filter.basis_sets` · `Mathlib.Order.Filter.Bases.Basic`

`l.HasBasis (fun s ↦ s ∈ l) id`. The index type is `Set α` and the predicate is membership in `l`.

<?decl Filter.basis_sets?>
:::

The membership rule of Section 1 has two easy directions that the proofs use all the time.

**Proposition.** Let $F$ have the basis $(s_i)_{p(i)}$. If $p(i)$, then $s_i \in F$. If $p(i)$ and $s_i \subseteq t$, then $t \in F$.

*Proof.* For the second claim, the index $i$ is a witness for the right side of the membership rule for $t$. The first claim is the case $t = s_i$. $\square$

::: mathlib
`Filter.HasBasis.mem_of_mem` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s` and `p i`, the rule gives `s i ∈ l`.

<?decl Filter.HasBasis.mem_of_mem?>
:::

::: mathlib
`Filter.HasBasis.mem_of_superset` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s`, `p i` and `s i ⊆ t`, the rule gives `t ∈ l`.

<?decl Filter.HasBasis.mem_of_superset?>
:::

#### Comparison of filters

Recall that $F \le G$ means $G \subseteq F$ as families of sets: $F$ is finer than $G$. A basis of either filter gives a test for this inclusion that uses only the basic sets.

**Proposition.** Let $F$ have the basis $(s_i)_{p(i)}$, and let $G$ be a filter on $X$. Then $F \le G$ if and only if each $t \in G$ contains some $s_i$ with $p(i)$.

*Proof.* Assume $F \le G$, and let $t \in G$. Then $t \in F$, and the membership rule gives $i$ with $p(i)$ and $s_i \subseteq t$. Conversely, assume the condition, and let $t \in G$. A set $s_i \subseteq t$ with $p(i)$ exists, so $t \in F$ by the last proposition. $\square$

::: mathlib
`Filter.HasBasis.le_iff` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s`, the rule gives `l ≤ l' ↔ ∀ t ∈ l', ∃ i, p i ∧ s i ⊆ t`.

<?decl Filter.HasBasis.le_iff?>
:::

**Proposition.** Let $G$ have the basis $(s'_j)_{p'(j)}$, and let $F$ be a filter on $X$. Then $F \le G$ if and only if $s'_j \in F$ for each $j$ with $p'(j)$.

*Proof.* If $F \le G$, then each basic set $s'_j$ is in $G$, so it is in $F$. Conversely, assume the condition, and let $t \in G$. The membership rule for $G$ gives $j$ with $p'(j)$ and $s'_j \subseteq t$. Then $s'_j \in F$, and $t \in F$ by axiom 2. $\square$

::: mathlib
`Filter.HasBasis.ge_iff` · `Mathlib.Order.Filter.Bases.Basic`

From `l'.HasBasis p' s'`, the rule gives `l ≤ l' ↔ ∀ i', p' i' → s' i' ∈ l`.

<?decl Filter.HasBasis.ge_iff?>
:::

**Proposition.** Let $F$ have the basis $(s_i)_{p(i)}$ and $G$ the basis $(s'_j)_{p'(j)}$. Then $F \le G$ if and only if for each $j$ with $p'(j)$ there is $i$ with $p(i)$ and $s_i \subseteq s'_j$.

*Proof.* By the last proposition, $F \le G$ if and only if $s'_j \in F$ for each $j$ with $p'(j)$. By the membership rule for $F$, the statement $s'_j \in F$ means that some $s_i$ with $p(i)$ is contained in $s'_j$. $\square$

::: mathlib
`Filter.HasBasis.le_basis_iff` · `Mathlib.Order.Filter.Bases.Basic`

From bases of `l` and `l'`, the rule gives `l ≤ l' ↔ ∀ i', p' i' → ∃ i, p i ∧ s i ⊆ s' i'`.

<?decl Filter.HasBasis.le_basis_iff?>
:::

The last proposition, applied once to $F \le G$ and once to $G \le F$, says when two bases give the same filter: each basic set of each family must contain a basic set of the other family.

#### Bases of constructed filters

The next rules compute a basis of a filter that comes from other filters. In each case the basic sets of the new filter are the obvious ones: images, preimages, intersections or products of basic sets.

**Proposition.** Let $m : X \to Y$, and let $F$ on $X$ have the basis $(s_i)_{p(i)}$. Then $m_{*}F$ has the basis $(m(s_i))_{p(i)}$.

*Proof.* Let $B \subseteq Y$. Then $B \in m_{*}F$ if and only if $m^{-1}(B) \in F$, that is, if and only if $s_i \subseteq m^{-1}(B)$ for some $i$ with $p(i)$. The inclusion $s_i \subseteq m^{-1}(B)$ is equivalent to $m(s_i) \subseteq B$. $\square$

::: mathlib
`Filter.HasBasis.map` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s`, the rule gives `(map f l).HasBasis p fun i ↦ f '' s i`, with the same index set and the same predicate.

<?decl Filter.HasBasis.map?>
:::

**Proposition.** Let $m : X \to Y$, and let $G$ on $Y$ have the basis $(s_i)_{p(i)}$. Then $m^{*}G$ has the basis $(m^{-1}(s_i))_{p(i)}$.

*Proof.* Let $A \subseteq X$. If $A \in m^{*}G$, then $A \supseteq m^{-1}(B)$ for some $B \in G$. The set $B$ contains some $s_i$ with $p(i)$, so $A \supseteq m^{-1}(B) \supseteq m^{-1}(s_i)$. Conversely, if $A \supseteq m^{-1}(s_i)$ with $p(i)$, then $s_i \in G$ witnesses $A \in m^{*}G$. $\square$

::: mathlib
`Filter.HasBasis.comap` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s`, the rule gives `(comap f l).HasBasis p fun i ↦ f ⁻¹' s i`.

<?decl Filter.HasBasis.comap?>
:::

**Proposition.** Let $F$ have the basis $(s_i)_{p(i)}$ and $F'$ the basis $(s'_j)_{p'(j)}$, both on $X$. Then $F \sqcap F'$ has the basis $(s_i \cap s'_j)$, indexed by the pairs $(i, j)$ with $p(i)$ and $p'(j)$.

*Proof.* A set $t$ is in $F \sqcap F'$ if and only if $t \supseteq A \cap A'$ for some $A \in F$ and $A' \in F'$. If so, $A \supseteq s_i$ and $A' \supseteq s'_j$ for suitable indices, so $t \supseteq s_i \cap s'_j$. Conversely, $s_i \in F$ and $s'_j \in F'$, so a superset of $s_i \cap s'_j$ is in $F \sqcap F'$. $\square$

::: mathlib
`Filter.HasBasis.inf` · `Mathlib.Order.Filter.Bases.Basic`

The index set of the new basis is the product `ι × ι'`. For this reason the rule asks for index types in `Type`. The variant `Filter.HasBasis.inf'` accepts index types in `Sort`.

<?decl Filter.HasBasis.inf?>
:::

**Proposition.** Let $F$ have the basis $(s_i)_{p(i)}$, and let $t \subseteq X$. Then $F \sqcap \mathcal{P}(t)$ has the basis $(s_i \cap t)_{p(i)}$.

*Proof.* The principal filter $\mathcal{P}(t)$ has the basis with one index and the one set $t$. The last proposition gives the basis $s_i \cap t$, indexed by the pairs of $i$ with $p(i)$ and the one index. These pairs are in bijection with the $i$ with $p(i)$. $\square$

::: mathlib
`Filter.HasBasis.inf_principal` · `Mathlib.Order.Filter.Bases.Basic`

From `l.HasBasis p s`, the rule gives `(l ⊓ 𝓟 s').HasBasis p fun i ↦ s i ∩ s'`, with the old index set. The basis of the principal filter is `Filter.hasBasis_principal`.

<?decl Filter.HasBasis.inf_principal?>
:::

The filter $\mathcal{N}(x) \sqcap \mathcal{P}(t)$ is the filter of the neighbourhoods of $x$ within $t$, the filter of one-sided limits and of limits on a subset. So this rule gives the basis of these filters at once.

**Proposition.** Let $F$ on $X$ have the basis $(s_i)_{p(i)}$ and $G$ on $Y$ the basis $(s'_j)_{p'(j)}$. Then $F \times G$ has the basis $(s_i \times s'_j)$, indexed by the pairs $(i, j)$ with $p(i)$ and $p'(j)$.

*Proof.* By definition $F \times G = \mathrm{pr}_1^{*}F \sqcap \mathrm{pr}_2^{*}G$. The rule for preimages gives the bases $\mathrm{pr}_1^{-1}(s_i) = s_i \times Y$ and $\mathrm{pr}_2^{-1}(s'_j) = X \times s'_j$. The rule for infima gives the basis of the sets $(s_i \times Y) \cap (X \times s'_j) = s_i \times s'_j$. $\square$

::: mathlib
`Filter.HasBasis.prod` · `Mathlib.Order.Filter.Bases.Basic`

From bases of `la` and `lb`, the rule gives a basis of `la ×ˢ lb` indexed by `ι × ι'`, with the sets `sa i.1 ×ˢ sb i.2`.

<?decl Filter.HasBasis.prod?>
:::

**Proposition.** Let $F$ on $X$ have the basis $(s_i)_{p(i)}$. Then $F \times F$ on $X \times X$ has the basis $(s_i \times s_i)_{p(i)}$.

*Proof.* Each $s_i \times s_i$ is in $F \times F$, as a product of two members of $F$. Let $u \in F \times F$. The last proposition gives $i, j$ with $p(i)$, $p(j)$ and $s_i \times s_j \subseteq u$. The set $s_i \cap s_j$ is in $F$, so it contains some $s_k$ with $p(k)$. Then $s_k \times s_k \subseteq s_i \times s_j \subseteq u$. $\square$

::: mathlib
`Filter.HasBasis.prod_self` · `Mathlib.Order.Filter.Bases.Basic`

From `la.HasBasis pa sa`, the rule gives `(la ×ˢ la).HasBasis pa fun i ↦ sa i ×ˢ sa i`. The index set is the old one, not its square.

<?decl Filter.HasBasis.prod_self?>
:::

The diagonal basis gives one threshold for both coordinates. On $\mathbb{N}$, a property of pairs holds eventually along $\mathrm{atTop} \times \mathrm{atTop}$ if and only if it holds for all pairs $(m, n)$ with $m, n \ge N$, for some $N$. This is the form of the Cauchy condition for sequences.

#### Limits through bases

A map $f : X \to Y$ tends to $G$ along $F$ if $f^{-1}(t) \in F$ for each $t \in G$. A basis of $F$ simplifies the condition $f^{-1}(t) \in F$, and a basis of $G$ reduces the sets $t$ to test.

**Proposition.** Let $F$ on $X$ have the basis $(s_i)_{p(i)}$, let $G$ be a filter on $Y$ and let $f : X \to Y$. Then $f$ tends to $G$ along $F$ if and only if for each $t \in G$ there is $i$ with $p(i)$ and $f(s_i) \subseteq t$.

*Proof.* The map $f$ tends to $G$ along $F$ if and only if $f^{-1}(t) \in F$ for each $t \in G$. By the membership rule, $f^{-1}(t) \in F$ if and only if $s_i \subseteq f^{-1}(t)$ for some $i$ with $p(i)$, that is, $f(s_i) \subseteq t$. $\square$

::: mathlib
`Filter.HasBasis.tendsto_left_iff` · `Mathlib.Order.Filter.Bases.Basic`

The rule states the inclusion $f(s_i) \subseteq t$ as `Set.MapsTo f (sa i) t`.

<?decl Filter.HasBasis.tendsto_left_iff?>
:::

**Proposition.** Let $G$ on $Y$ have the basis $(s'_j)_{p'(j)}$, let $F$ be a filter on $X$ and let $f : X \to Y$. Then $f$ tends to $G$ along $F$ if and only if, for each $j$ with $p'(j)$, eventually along $F$ the value $f(x)$ is in $s'_j$.

*Proof.* The map tends to $G$ if and only if $f_{*}F \le G$. By the rule for a basis of the larger filter, this holds if and only if $s'_j \in f_{*}F$ for each $j$ with $p'(j)$. By the definition of the image filter, $s'_j \in f_{*}F$ means $f^{-1}(s'_j) \in F$, that is, $f(x) \in s'_j$ eventually along $F$. $\square$

::: mathlib
`Filter.HasBasis.tendsto_right_iff` · `Mathlib.Order.Filter.Bases.Basic`

From `lb.HasBasis pb sb`, the rule gives `Tendsto f la lb ↔ ∀ i, pb i → ∀ᶠ x in la, f x ∈ sb i`.

<?decl Filter.HasBasis.tendsto_right_iff?>
:::

With bases on both sides, the two rules combine into `Filter.HasBasis.tendsto_iff` of Section 2: for each basic set $s'_j$ of the target there is a basic set $s_i$ of the source with $f(s_i) \subseteq s'_j$. This is the shape of each $\varepsilon$-$\delta$ definition.

### Examples

**Example (The epsilon delta definition).** Let $f : \mathbb{R} \to \mathbb{R}$ and $a, b \in \mathbb{R}$. The filter $\mathcal{N}(a)$ has the basis of the intervals $(a - \delta, a + \delta)$ with $\delta > 0$, and $\mathcal{N}(b)$ has the basis of the intervals $(b - \varepsilon, b + \varepsilon)$ with $\varepsilon > 0$. The rule for a basis of the target says: $f$ tends to $b$ at $a$ if and only if for each $\varepsilon > 0$, eventually near $a$, $|f(x) - b| < \varepsilon$. The rule for a basis of the source turns "eventually near $a$" into "for some $\delta > 0$ and each $x$ with $|x - a| < \delta$". The result is the classical definition. In Mathlib this is `Metric.tendsto_nhds_nhds`, and its proof uses the basis `Metric.nhds_basis_ball`.

**Example (A one-sided limit).** Let $t = (0, \infty) \subseteq \mathbb{R}$. The rule for $F \sqcap \mathcal{P}(t)$ gives a basis of $\mathcal{N}(0) \sqcap \mathcal{P}(t)$: the sets $(-\delta, \delta) \cap (0, \infty) = (0, \delta)$ with $\delta > 0$. So $f$ tends to $b$ along this filter if and only if for each $\varepsilon > 0$ there is $\delta > 0$ with $|f(x) - b| < \varepsilon$ for each $x \in (0, \delta)$. This is the limit from the right at $0$. For $f(x) = x / |x|$ the limit from the right is $1$, since $f = 1$ on each set $(0, \delta)$.

**Example (An image filter).** Let $m : \mathbb{N} \to \mathbb{N}$, $m(n) = 2n$. The filter $\mathrm{atTop}$ on $\mathbb{N}$ has the basis of the tails $\{k : k \ge n\}$. The rule for images gives the basis $\{2k : k \ge n\}$ of $m_{*}\mathrm{atTop}$. So a set $B$ is in $m_{*}\mathrm{atTop}$ if and only if it contains all large even numbers. The set of even numbers is in $m_{*}\mathrm{atTop}$ and not in $\mathrm{atTop}$. So $m_{*}\mathrm{atTop}$ is strictly finer than $\mathrm{atTop}$: the test of the comparison rule fails for $\mathrm{atTop} \le m_{*}\mathrm{atTop}$, since no tail is a set of even numbers.

**Example (A double limit).** Let $u(m, n) = 1/(m + n + 1)$ on $\mathbb{N} \times \mathbb{N}$. The rule for $F \times F$ gives the basis $\{(m, n) : m, n \ge N\}$ of $\mathrm{atTop} \times \mathrm{atTop}$. For $\varepsilon > 0$, choose $N$ with $1/(2N + 1) < \varepsilon$. Then $u(m, n) \le 1/(2N + 1) < \varepsilon$ for $m, n \ge N$. The rule for a basis of the source then shows that $u$ tends to $0$ along $\mathrm{atTop} \times \mathrm{atTop}$.

### The library around it

All the rules of this section are in `Mathlib.Order.Filter.Bases.Basic`. Its other rules follow the same pattern. `Filter.HasBasis.eventually_iff` and `Filter.HasBasis.frequently_iff` read the two filter quantifiers through a basis, and `Filter.HasBasis.neBot_iff` says that a filter is proper if and only if each basic set is nonempty. `Filter.HasBasis.sup` gives the basis of the unions $s_i \cup s'_j$ of a supremum. `Filter.HasBasis.to_hasBasis` moves a basis to a second family when each family refines the other, and `Filter.HasBasis.ext` proves that two filters are equal from bases that refine each other. `Filter.HasBasis.restrict` shrinks the index set to the indices with an extra property. For neighbourhoods in a product space, `Filter.HasBasis.prod_nhds` combines `Filter.HasBasis.prod` with `nhds_prod_eq`.

Common errors:

1. The index set of `Filter.HasBasis.inf` and `Filter.HasBasis.prod` is a product type. A proof that destructs an index must use its two components `i.1` and `i.2`.
2. `Filter.HasBasis.prod_self` needs one basis of one filter. For two filters, the diagonal family $(s_i \times s'_i)$ with a common index need not be a basis (Exercise 4).

### Exercises

1. (A) Show that the sets $\{n, n + 2, n + 4, \dots\}$ with $n$ even do not form a basis of $\mathrm{atTop}$ on $\mathbb{N}$, while the tails $\{k : k \ge n\}$ with $n$ even do.
2. (A) Use the rule for products to give a basis of $\mathcal{N}(x) \times \mathcal{N}(y)$ in $\mathbb{R} \times \mathbb{R}$ by open squares.
3. (B) Prove the rule for suprema: if $F$ and $F'$ have the bases $(s_i)_{p(i)}$ and $(s'_j)_{p'(j)}$, then $F \sqcup F'$ has the basis of the sets $s_i \cup s'_j$.
4. (B) On $\mathbb{Z}$, let $F = \mathrm{atTop}$ with the basis $[n, \infty)$ and $G = \mathrm{atBot}$ with the basis $(-\infty, n]$, both indexed by $n \in \mathbb{Z}$. Show that the sets $[n, \infty) \times (-\infty, n]$ do not form a basis of $F \times G$.
5. (B) Let $F$ have a basis $(s_n)_{n \in \mathbb{N}}$. Show that the sets $t_n = s_0 \cap \dots \cap s_n$ form a decreasing basis of $F$.
6. (B) Use the comparison rule for two bases to prove that the cofinite filter on $\mathbb{N}$ equals $\mathrm{atTop}$.
7. (C) Let $F$ be a filter on $X$ with a basis indexed by $\mathbb{N}$, and let $f : X \to Y$. Show that $f_{*}F$ and, for each $m : Z \to X$, the filter $m^{*}F$ have bases indexed by $\mathbb{N}$. Deduce that a product of two such filters has a basis indexed by $\mathbb{N}$.

### Notes and history

Bases of filters appear in the General Topology of Bourbaki, Chapter I, together with filters themselves. The textbook definition asks for a family of sets in which the intersection of two members contains a member. Mathlib separates two notions: `Filter.IsBasis` is this textbook notion, and `Filter.HasBasis` says that a given filter has the family as a basis. The indexed form with a predicate fits the bases of analysis, where the index is a radius $\varepsilon$ and the predicate is $\varepsilon > 0$.

### Reference

<?reference?>
