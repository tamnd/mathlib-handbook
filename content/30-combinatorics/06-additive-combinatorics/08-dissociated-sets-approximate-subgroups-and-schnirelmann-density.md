---
title: Dissociated sets, approximate subgroups and Schnirelmann density
kind: theory
modules:
  - Mathlib.Combinatorics.Additive.Dissociation
  - Mathlib.Combinatorics.Additive.ApproximateSubgroup
  - Mathlib.Combinatorics.Additive.FreimanHom
  - Mathlib.Combinatorics.Schnirelmann
explains:
  E3: [AddDissociated]
  E2: [MulDissociated, Finset.addSpan, Finset.mulSpan, isApproximateSubgroup_one, IsApproximateSubgroup.image, IsApproximateSubgroup.pow_inter_pow, IsMulFreimanHom, IsMulFreimanIso, isMulFreimanHom_two, schnirelmannDensity_nonneg, schnirelmannDensity_le_one, schnirelmannDensity_le_of_notMem]
  E1: auto
lower:
  MulDissociated: "the multiplicative form of AddDissociated; the attribute to_additive makes one from the other"
  Finset.addSpan: "a tool for AddDissociated: the span that Finset.exists_subset_addSpan_card_le_of_forall_addDissociated uses"
  Finset.mulSpan: "the multiplicative form of Finset.addSpan, the span that Finset.exists_subset_mulSpan_card_le_of_forall_mulDissociated uses"
  isApproximateSubgroup_one: "the API of the definition IsApproximateSubgroup: the case K = 1, where it is a subgroup"
  IsApproximateSubgroup.image: "the API of the definition IsApproximateSubgroup: its image by a group homomorphism"
  IsApproximateSubgroup.pow_inter_pow: "the API of the definition IsApproximateSubgroup: an intersection of powers, a substitute for the intersection of subgroups"
  IsMulFreimanHom: "the multiplicative form of IsAddFreimanHom, which Section 6 treats at E3"
  IsMulFreimanIso: "the multiplicative form of IsAddFreimanIso of Section 6"
  isMulFreimanHom_two: "the multiplicative form of isAddFreimanHom_two: the direct form of IsMulFreimanHom of order 2"
  schnirelmannDensity_nonneg: "the API of the definition schnirelmannDensity: its lower bound"
  schnirelmannDensity_le_one: "the API of the definition schnirelmannDensity: its upper bound"
  schnirelmannDensity_le_of_notMem: "the API of the definition schnirelmannDensity: a missing element bounds it, a step to add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity"
families: []
requires: [V03.C03, V03.C06, V05.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Dissociated sets, approximate subgroups and Schnirelmann density

### Overview

Section 4 of this chapter lists the tools of additive combinatorics in Mathlib beyond sumsets. This section proves the basic facts about three of them. The first is the dissociated set, the analogue of a linearly independent set when the coefficients are only $0$ and $\pm 1$. The second is the approximate subgroup, the analogue of a subgroup when the closure under products holds only up to a bounded number of translates. The third is the Schnirelmann density of a set of natural numbers.

Each notion copies a notion of algebra and makes it weaker. Dissociated sets come with a span, and a maximal dissociated subset spans the whole set, as for a basis. Approximate subgroups keep two properties of subgroups: images by homomorphisms, and intersections in a weaker form. A $1$-approximate subgroup is exactly a subgroup. The Schnirelmann density is a number in $[0, 1]$ that measures how much of $\mathbb{N}$ a set fills from the start.

The section also states the multiplicative forms of the Freiman homomorphisms of Section 6. Mathlib states most notions of this chapter first for a multiplicative group, and the attribute `to_additive` makes the additive form. So each name here has a twin: `MulDissociated` and `AddDissociated`, `Finset.mulSpan` and `Finset.addSpan`, `IsMulFreimanHom` and `IsAddFreimanHom`.

### Definitions

In this part, $G$ is an abelian group, written additively when nothing else is said. For a finite set $t \subseteq G$, write $\Sigma t = \sum_{x \in t} x$, with $\Sigma \emptyset = 0$.

**Definition (Dissociated set).** A set $A \subseteq G$ is dissociated when the sums $\Sigma t$ of its finite subsets $t$ are pairwise different: $\Sigma t = \Sigma u$ for finite $t, u \subseteq A$ gives $t = u$.

A dissociated set is the analogue of a linearly independent set. The condition says that a sum $\sum_{a \in A} \varepsilon_a a$ with $\varepsilon_a \in \{-1, 0, 1\}$, almost all zero, is $0$ only when all $\varepsilon_a$ are $0$: put $t = \{a : \varepsilon_a = 1\}$ and $u = \{a : \varepsilon_a = -1\}$. Dissociated sets appear in harmonic analysis on finite groups, where the characters of a dissociated set behave like independent random variables.

The first properties are these.

1. A subset of a dissociated set is dissociated, and the empty set is dissociated.
2. A dissociated set does not contain $0$, since $\Sigma \{0\} = \Sigma \emptyset$. A single point $\{a\}$ is dissociated exactly when $a \neq 0$.
3. The set $-A$ is dissociated exactly when $A$ is, since $\Sigma(-t) = -\Sigma t$.

::: mathlib
`AddDissociated` · `Mathlib.Combinatorics.Additive.Dissociation`

`AddDissociated s` for `s : Set α` in an `AddCommGroup α` states that `fun t ↦ ∑ x ∈ t, x` is injective on the finsets `t` with `↑t ⊆ s`. Mathlib defines `MulDissociated` first and gets `AddDissociated` by `to_additive`. The first properties are `AddDissociated.subset`, `addDissociated_empty`, `addDissociated_singleton` and `addDissociated_neg`, and `addDissociated_iff_sum_eq_subsingleton` restates the definition.

<?decl AddDissociated?>
:::

**Definition (Multiplicative form).** In an abelian group written multiplicatively, a set $A$ is dissociated when the products $\prod_{x \in t} x$ of its finite subsets are pairwise different.

::: mathlib
`MulDissociated` · `Mathlib.Combinatorics.Additive.Dissociation`

`MulDissociated s` needs a `CommGroup α`. The lemmas have the same names with `mul` in place of `add`, such as `MulDissociated.subset` and `mulDissociated_singleton`.

<?decl MulDissociated?>
:::

**Definition (Span).** Let $G$ be finite and $s \subseteq G$ a finite set. The span of $s$ is the set of the sums $\sum_{a \in s} \varepsilon(a)\, a$ with $\varepsilon(a) \in \{-1, 0, 1\}$ for each $a$.

The span is the analogue of the linear span for the coefficients $0, \pm 1$. It contains $s$ and $0$, and it is symmetric.

::: mathlib
`Finset.addSpan` · `Mathlib.Combinatorics.Additive.Dissociation`

`s.addSpan` is the image of the finite set of functions `ε : α → ℤ` with values in `{-1, 0, 1}` under `fun ε ↦ ∑ a ∈ s, ε a • a`. It needs `[Fintype α]` for this finite set of functions. The membership lemma is `Finset.mem_addSpan`, and `Finset.subset_addSpan` gives $s \subseteq$ `s.addSpan`.

<?decl Finset.addSpan?>
:::

::: mathlib
`Finset.mulSpan` · `Mathlib.Combinatorics.Additive.Dissociation`

`s.mulSpan` is the multiplicative form, the set of the products `∏ a ∈ s, a ^ ε a`. Section 4 proves `Finset.exists_subset_mulSpan_card_le_of_forall_mulDissociated` with it.

<?decl Finset.mulSpan?>
:::

**Definition (Freiman homomorphism, multiplicative form).** Let $\alpha$ and $\beta$ be commutative monoids, $A \subseteq \alpha$, $B \subseteq \beta$ and $n \in \mathbb{N}$. A map $f : \alpha \to \beta$ is a Freiman homomorphism of order $n$ from $A$ to $B$ when $f(A) \subseteq B$ and $a_1 \cdots a_n = b_1 \cdots b_n$ with all $a_i, b_i \in A$ gives $f(a_1) \cdots f(a_n) = f(b_1) \cdots f(b_n)$. It is a Freiman isomorphism of order $n$ when also $f$ is a bijection from $A$ to $B$ and the converse implication holds.

These are the definitions of Section 6 in multiplicative notation, and Section 6 explains their use.

::: mathlib
`IsMulFreimanHom` · `Mathlib.Combinatorics.Additive.FreimanHom`

`IsMulFreimanHom n A B f` has the fields `IsMulFreimanHom.mapsTo` and `IsMulFreimanHom.map_prod_eq_map_prod`, for two multisets of $n$ elements of $A$ with equal products. The additive form `IsAddFreimanHom` comes from it by `to_additive`.

<?decl IsMulFreimanHom?>
:::

::: mathlib
`IsMulFreimanIso` · `Mathlib.Combinatorics.Additive.FreimanHom`

`IsMulFreimanIso n A B f` has the fields `IsMulFreimanIso.bijOn` and `IsMulFreimanIso.map_prod_eq_map_prod`, an equivalence of the two equalities. `IsMulFreimanIso.isMulFreimanHom` forgets the converse, and `IsMulFreimanIso.comp` composes.

<?decl IsMulFreimanIso?>
:::

**Definition (Schnirelmann density).** For $A \subseteq \mathbb{N}$, the Schnirelmann density is
$$\sigma(A) = \inf_{n \ge 1} \frac{|A \cap \{1, \dots, n\}|}{n}.$$

Section 4 gives the Mathlib form `schnirelmannDensity` and its main theorem on $A + B$.

### Theorems and proofs

#### Dissociated sets

**Proposition.** A set $A \subseteq G$ is not dissociated exactly when it has two finite subsets $t \neq u$ that are disjoint and have $\Sigma t = \Sigma u$.

*Proof.* If such $t$ and $u$ exist, $A$ is not dissociated by definition. Conversely, let $t \neq u$ be finite subsets of $A$ with $\Sigma t = \Sigma u$. Put $c = t \cap u$, $t' = t \setminus c$ and $u' = u \setminus c$. Then $\Sigma t = \Sigma t' + \Sigma c$ and $\Sigma u = \Sigma u' + \Sigma c$, so $\Sigma t' = \Sigma u'$. The sets $t'$ and $u'$ are disjoint. They are different, since $t' = u'$ together with $t' \cap u' = \emptyset$ gives $t' = u' = \emptyset$ and then $t = c = u$. $\square$

In Mathlib this is `not_addDissociated_iff_exists_disjoint`, and `not_addDissociated` is the form without disjointness.

**Proposition.** Let $G$ be a group with $x + x = 0$ for all $x$, for example $G = \mathbb{F}_2^n$. Then a set $A \subseteq G$ is dissociated exactly when it is linearly independent over $\mathbb{F}_2$.

*Proof.* A linear combination over $\mathbb{F}_2$ is a sum $\Sigma t$ over a finite set $t \subseteq A$. In $G$, the equality $\Sigma t = \Sigma u$ is the same as $\Sigma t - \Sigma u = 0$, and $\Sigma t - \Sigma u = \Sigma t + \Sigma u = \Sigma (t \mathbin{\triangle} u)$, because the elements of $t \cap u$ appear twice. Hence $A$ is not dissociated exactly when $\Sigma w = 0$ for some non-empty finite $w = t \mathbin{\triangle} u \subseteq A$, that is, when $A$ is linearly dependent. For the converse direction, a non-empty $w$ with $\Sigma w = 0$ gives $t = w$ and $u = \emptyset$. $\square$

**Proposition.** A dissociated set $A$ in a finite group $G$ has at most $\log_2 |G|$ elements.

*Proof.* The set $A$ is finite, because it is a subset of $G$. Its $2^{|A|}$ subsets have pairwise different sums in $G$. So $2^{|A|} \le |G|$. $\square$

**Lemma.** Let $G$ be finite and $t, u \subseteq s$. Then $\Sigma t - \Sigma u$ is in the span of $s$.

*Proof.* Put $\varepsilon = 1_t - 1_u$, the difference of the indicator functions. Its values are in $\{-1, 0, 1\}$, and $\sum_{a \in s} \varepsilon(a)\, a = \Sigma t - \Sigma u$. $\square$

This is `Finset.sum_sub_sum_mem_addSpan`. With this lemma, the theorem of Section 4 on a maximal dissociated subset follows: if each dissociated subset of $s$ has at most $d$ elements, then $s$ lies in the span of a subset with at most $d$ elements. Its additive form is `Finset.exists_subset_addSpan_card_le_of_forall_addDissociated`.

#### Freiman homomorphisms of order 2

**Proposition.** A map $f$ is a Freiman homomorphism of order $2$ from $A$ to $B$ exactly when $f(A) \subseteq B$ and $a b = c d$ with $a, b, c, d \in A$ gives $f(a) f(b) = f(c) f(d)$.

*Proof.* A multiset of $2$ elements of $A$ is $\{a, b\}$ with $a, b \in A$, and its product is $a b$. So the condition on multisets of $2$ elements is the condition on the equalities $a b = c d$. $\square$

::: mathlib
`isMulFreimanHom_two` · `Mathlib.Combinatorics.Additive.FreimanHom`

The statement is `IsMulFreimanHom 2 A B f ↔ Set.MapsTo f A B ∧ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a * b = c * d → f a * f b = f c * f d`. The direction from left to right is also `IsMulFreimanHom.mul_eq_mul`, the order $1$ form is `isMulFreimanHom_one_iff`, and the form for isomorphisms is `isMulFreimanIso_two`.

<?decl isMulFreimanHom_two?>
:::

#### Approximate subgroups

Recall from Section 4 that a $K$-approximate subgroup of a group $G$ is a set $A$ with $1 \in A$, $A^{-1} = A$, and a finite set $F \subseteq G$ with $|F| \le K$ and $A^2 \subseteq F A$. Here $A^2 = \{a b : a, b \in A\}$ and $F A = \{x a : x \in F,\ a \in A\}$.

**Proposition.** A set $A$ is a $1$-approximate subgroup exactly when it is a subgroup.

*Proof.* A subgroup $H$ has $1 \in H$, $H^{-1} = H$ and $H^2 = H = \{1\} H$, so it is a $1$-approximate subgroup. Conversely, let $A$ be a $1$-approximate subgroup with the set $F$. Since $1 \in A$, the set $A^2$ is not empty, so $F$ is not empty, and $|F| \le 1$ gives $F = \{x\}$. So $A^2 \subseteq x A$, that is, $x^{-1} A^2 \subseteq A$. First, $x^{-1} = x^{-1} \cdot 1 \cdot 1 \in A$, and so $x \in A$ by symmetry. Second, $(x x)^{-1} = x^{-1} \cdot x^{-1} \cdot 1 \in x^{-1} A^2 \subseteq A$, so $x x \in A$. Now
$$A^2 \subseteq x A = x^{-1} (x x) A \subseteq x^{-1} A^2 \subseteq A.$$
So $A$ is closed under products. With $1 \in A$ and $A^{-1} = A$, it is a subgroup. $\square$

::: mathlib
`isApproximateSubgroup_one` · `Mathlib.Combinatorics.Additive.ApproximateSubgroup`

The statement is `IsApproximateSubgroup 1 A ↔ ∃ H : Subgroup G, ↑H = A`. The direction from right to left also has the form `IsApproximateSubgroup.subgroup` for any subgroup class. The additive form is `isApproximateAddSubgroup_zero`.

<?decl isApproximateSubgroup_one?>
:::

**Proposition.** Let $\varphi : G \to H$ be a group homomorphism and $A$ a $K$-approximate subgroup of $G$. Then $\varphi(A)$ is a $K$-approximate subgroup of $H$.

*Proof.* First, $1 = \varphi(1) \in \varphi(A)$ and $\varphi(A)^{-1} = \varphi(A^{-1}) = \varphi(A)$. Let $F$ be the set for $A$. Then $\varphi(A)^2 = \varphi(A^2) \subseteq \varphi(F A) = \varphi(F) \varphi(A)$, and $|\varphi(F)| \le |F| \le K$. $\square$

::: mathlib
`IsApproximateSubgroup.image` · `Mathlib.Combinatorics.Additive.ApproximateSubgroup`

The map is any `f : F` with `[MonoidHomClass F G H]`, and the image is the set image `f '' A`. The additive form is `IsApproximateAddSubgroup.image`.

<?decl IsApproximateSubgroup.image?>
:::

The intersection of two subgroups is a subgroup. For approximate subgroups this fails in general, but it holds for powers. The proof needs a small lemma on translates.

**Lemma.** Let $A$ and $B$ be symmetric sets in $G$ and $x, y \in G$. Then $x A \cap y B \subseteq z (A^2 \cap B^2)$ for some $z \in G$.

*Proof.* If $x A \cap y B$ is empty, any $z$ works. Otherwise let $z \in x A \cap y B$, so $z = x a_0 = y b_0$ with $a_0 \in A$ and $b_0 \in B$. An element $x a = y b$ of the intersection is $z \cdot a_0^{-1} a = z \cdot b_0^{-1} b$. Here $a_0^{-1} a \in A^{-1} A = A^2$ and $b_0^{-1} b \in B^2$, and the two are the same element $z^{-1} x a$. $\square$

**Proposition.** Let $A$ be a $K$-approximate subgroup and $B$ an $L$-approximate subgroup of $G$, and let $m, n \ge 2$. Then $A^m \cap B^n$ is a $K^{2m - 1} L^{2n - 1}$-approximate subgroup.

*Proof.* The set $C = A^m \cap B^n$ contains $1$, and it is symmetric because $(A^m)^{-1} = (A^{-1})^m = A^m$ and the same holds for $B$. Let $F_1$ and $F_2$ be the sets for $A$ and $B$. As in the proof of the bound on powers in Section 4, $A^j \subseteq F_1^{j-1} A$ for $j \ge 1$, and $B^j \subseteq F_2^{j-1} B$. Now $C^2 \subseteq A^{2m} \cap B^{2n}$, so
$$C^2 \subseteq F_1^{2m-1} A \cap F_2^{2n-1} B = \bigcup_{x \in F_1^{2m-1},\ y \in F_2^{2n-1}} (x A \cap y B).$$
By the lemma, each set $x A \cap y B$ lies in one translate $z_{x,y} (A^2 \cap B^2)$. There are at most $|F_1|^{2m-1} |F_2|^{2n-1} \le K^{2m-1} L^{2n-1}$ pairs $(x, y)$. Finally $A^2 \subseteq A^m$ and $B^2 \subseteq B^n$, since $1 \in A$, $1 \in B$ and $m, n \ge 2$. So $A^2 \cap B^2 \subseteq C$, and $C^2$ is covered by at most $K^{2m-1} L^{2n-1}$ translates of $C$. $\square$

::: mathlib
`IsApproximateSubgroup.pow_inter_pow` · `Mathlib.Combinatorics.Additive.ApproximateSubgroup`

The statement is `IsApproximateSubgroup (K ^ (2 * m - 1) * L ^ (2 * n - 1)) (A ^ m ∩ B ^ n)` from `2 ≤ m` and `2 ≤ n`. The covering step is `IsApproximateSubgroup.pow_inter_pow_covBySMul_sq_inter_sq`, which covers $A^m \cap B^n$ by $K^{m-1} L^{n-1}$ translates of $A^2 \cap B^2$.

<?decl IsApproximateSubgroup.pow_inter_pow?>
:::

#### Schnirelmann density

**Proposition.** For each $A \subseteq \mathbb{N}$, $0 \le \sigma(A) \le 1$. If $k \ge 1$ and $k \notin A$, then $\sigma(A) \le 1 - 1/k$.

*Proof.* Each quotient $|A \cap \{1, \dots, n\}|/n$ lies in $[0, 1]$, so the infimum is at least $0$, and it is at most the quotient for $n = 1$, which is at most $1$. If $k \notin A$, then $A \cap \{1, \dots, k\}$ has at most $k - 1$ elements, and the quotient for $n = k$ is at most $(k - 1)/k = 1 - 1/k$. $\square$

::: mathlib
`schnirelmannDensity_le_of_notMem` · `Mathlib.Combinatorics.Schnirelmann`

The statement is `k ∉ A → schnirelmannDensity A ≤ 1 - (↑k)⁻¹`, with no hypothesis on $k$. For $k = 0$ the inverse is $0$ in Mathlib, and the bound is the upper bound $1$. The quotient for one $n$ is `schnirelmannDensity_le_div`.

<?decl schnirelmannDensity_le_of_notMem?>
:::

The two bounds are `schnirelmannDensity_nonneg` and `schnirelmannDensity_le_one`. The upper bound is what makes the main theorem of Section 4 useful: $\sigma(A) + \sigma(B) \ge 1$ is a strong condition when each density is at most $1$.

::: mathlib
`schnirelmannDensity_nonneg` · `Mathlib.Combinatorics.Schnirelmann`

The statement is `0 ≤ schnirelmannDensity A`, with the instance `DecidablePred (· ∈ A)` that the definition needs.

<?decl schnirelmannDensity_nonneg?>
:::

::: mathlib
`schnirelmannDensity_le_one` · `Mathlib.Combinatorics.Schnirelmann`

The statement is `schnirelmannDensity A ≤ 1`. The equality case is `schnirelmannDensity_eq_one_iff`.

<?decl schnirelmannDensity_le_one?>
:::

### Examples

**Example (powers of $2$).** The set $A = \{1, 2, 4, 8, \dots\}$ of powers of $2$ in $\mathbb{Z}$ is dissociated. A finite subset $t \subseteq A$ has the sum whose binary digits are the indicator of $t$, and binary expansions are unique.

**Example (small sets that are not dissociated).** In $\mathbb{Z}$, the set $\{1, 2, 3\}$ is not dissociated, since $\Sigma \{1, 2\} = \Sigma \{3\}$. In $\mathbb{Z}/3$, the set $\{1, 2\}$ is not dissociated, since $1 + 2 = 0 = \Sigma \emptyset$. Each of these sets has two disjoint subsets with equal sums, as the first proposition says.

**Example (the standard basis).** In $\mathbb{F}_2^n$ the standard basis vectors $e_1, \dots, e_n$ are linearly independent, so by the second proposition they form a dissociated set of $n = \log_2 |\mathbb{F}_2^n|$ elements. This is the largest size that the third proposition allows.

**Example (an interval).** A subgroup is a $1$-approximate subgroup. The set $A = \{-1, 0, 1\} \subseteq \mathbb{Z}$ is not a subgroup, but it is a $2$-approximate subgroup with $F = \{-1, 1\}$: $A + A = \{-2, \dots, 2\} = F + A$.

**Example (Schnirelmann density).** The even numbers do not contain $1$, so their density is $0$, as `schnirelmannDensity_setOfPred_even` states. The set $\mathbb{N}$ has density $1$ (`schnirelmannDensity_univ`). The set of squares contains $1$ but not $2$, so the bound of the last proposition gives $\sigma \le \tfrac12$, and with $k = 3$ it gives $\sigma \le \tfrac13$. In fact the density of the squares is $0$, because the quotient at $n = m^2$ is $m / m^2 = 1/m$.

### The library around it

- `AddDissociated`: the definition on `Set α` in an additive commutative group, with `addDissociated_iff_sum_eq_subsingleton` as the form with finsets.
- `MulDissociated`: the multiplicative form, with `mulDissociated_singleton`, `MulDissociated.subset` and `mulDissociated_inv`.
- `Finset.addSpan`: the set of sums $\sum_{a \in s} \varepsilon(a)\, a$ with $\varepsilon(a) \in \{-1, 0, 1\}$, for a finset `s` in a finite group. The membership is `Finset.mem_addSpan`, and `Finset.subset_addSpan` gives $s \subseteq$ span.
- `Finset.mulSpan`: the multiplicative form, with `Finset.prod_div_prod_mem_mulSpan`.
- `IsMulFreimanHom`: the Freiman homomorphism of order `n` from a set `A` to a set `B`, in a commutative monoid. The basic API is `isMulFreimanHom_id`, `IsMulFreimanHom.comp`, `IsMulFreimanHom.mapsTo` and `IsMulFreimanHom.map_prod_eq_map_prod`.
- `IsMulFreimanIso`: the Freiman isomorphism, a bijection between `A` and `B` that keeps the equalities of products of `n` elements in both directions. Its fields give `IsMulFreimanIso.bijOn`, and `IsMulFreimanIso.isMulFreimanHom` forgets the inverse direction. `IsMulFreimanIso.comp` and `IsMulFreimanIso.mono` are the composition and the change of order.
- `IsApproximateSubgroup.one_mem`, `IsApproximateSubgroup.inv_eq_self` and `IsApproximateSubgroup.sq_covBySMul` are the three fields of the definition. The covering relation is `CovBySMul`.
- `schnirelmannDensity_eq_zero_of_one_notMem` and `schnirelmannDensity_eq_one_iff` give the two extreme values.

### Exercises

1. (A) Show that a dissociated set in $\mathbb{Z}$ with $n$ positive elements has an element of size at least $2^n / n$. Use that its $2^n$ subset sums are distinct and lie in $[0, n \max A]$.
2. (A) Show that $\{3, 5, 7, 9\} \subseteq \mathbb{Z}$ is not dissociated, and find two disjoint subsets with equal sums.
3. (B) Show that if $A$ is a $K$-approximate subgroup and $B$ is an $L$-approximate subgroup of an abelian group, then $A + B$ is a $K L$-approximate subgroup.
4. (B) Find the Schnirelmann density of the set $\{1\} \cup \{n : n \ge 3\}$, and show that it attains the bound of the last proposition with $k = 2$.
5. (C) Let $M \ge 2$ and $A = \{0, 1, M, M + 1\} \subseteq \mathbb{Z}$. Let $\varphi : A \to \mathbb{Z}^2$ send $0, 1, M, M + 1$ to $(0, 0), (1, 0), (0, 1), (1, 1)$. Show that $\varphi$ is a Freiman isomorphism of order $n$ onto its image exactly when $M > n$.

### Notes and history

Dissociated sets come from harmonic analysis, where a set of characters with distinct subset products behaves like a set of independent random signs. The bound of the third proposition and the spanning lemma are the facts that Chang's lemma and the proofs of Bogolyubov type use. Approximate subgroups are the objects of the structure theory of sets with small doubling in non-abelian groups. The fact that $A^2$ of a set with small tripling is an approximate subgroup is the first step of that theory. The Schnirelmann density gives an elementary proof that each natural number is a sum of a bounded number of primes, once the density of the set of sums of two primes is known to be positive.

### Reference

<?reference?>
