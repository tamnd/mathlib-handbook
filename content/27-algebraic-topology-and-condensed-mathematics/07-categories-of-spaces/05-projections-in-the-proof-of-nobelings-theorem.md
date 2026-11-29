---
title: Projections in the proof of Nöbeling's theorem
kind: theory
modules:
  - Mathlib.Topology.Category.Profinite.Nobeling.Basic
  - Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit
explains:
  E3: []
  E2: [Profinite.NobelingProof.ProjRestrict, Profinite.NobelingProof.ProjRestricts, Profinite.NobelingProof.πs', Profinite.NobelingProof.Products.evalFacProp, Profinite.NobelingProof.Products.evalFacProps, Profinite.NobelingProof.Products.isGood_mono, Profinite.NobelingProof.GoodProducts.smaller, Profinite.NobelingProof.GoodProducts.range_equiv, Profinite.NobelingProof.GoodProducts.linearIndependent_iff_union_smaller]
  E1: auto
lower:
  Profinite.NobelingProof.ProjRestrict: "the restriction map behind Profinite.NobelingProof.πs in the proof of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.ProjRestricts: "the transition map behind Profinite.NobelingProof.πs' in the proof of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.πs': "a step of the limit case of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.Products.evalFacProp: "a computation rule for Profinite.NobelingProof.Products.eval along Profinite.NobelingProof.ProjRestrict"
  Profinite.NobelingProof.Products.evalFacProps: "a computation rule for Profinite.NobelingProof.Products.eval along Profinite.NobelingProof.ProjRestricts"
  Profinite.NobelingProof.Products.isGood_mono: "a step of the limit case of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.GoodProducts.smaller: "an auxiliary set of the limit case of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.GoodProducts.range_equiv: "a step of the limit case of Profinite.NobelingProof.GoodProducts.linearIndependent"
  Profinite.NobelingProof.GoodProducts.linearIndependent_iff_union_smaller: "the reduction step of the limit case of Profinite.NobelingProof.GoodProducts.linearIndependent"
families: []
requires: [V07, V13.C05, V13.C06, V31.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Projections in the proof of Nöbeling's theorem

### Overview

The proof of Nöbeling's theorem in Section 3 moves between a closed set $C \subseteq \{0,1\}^I$ and its projections $\pi_J(C)$. The limit step of that proof needs three facts. A function on a projection pulls back to a function on $C$, and this pull back is injective. The evaluation of a product does not change under a projection that keeps its entries. A product that is good for a small projection stays good for a larger one. This section states these facts with the maps that Mathlib uses, and it proves the description of the good products of $C$ at a limit ordinal as a union over smaller ordinals. The section reads as a commentary on the proof of the limit step of Section 3.

### Definitions

The notation is that of Section 3. The set $I$ has a well order, $C \subseteq \{0, 1\}^I$ is closed, and $\mathrm{LC}(C)$ is the group of locally constant maps $C \to \mathbb{Z}$. For $J \subseteq I$ the map $\mathrm{Proj}_J$ keeps the coordinates in $J$ and sets the others to $0$, and $\pi_J(C) = \mathrm{Proj}_J(C)$. For an ordinal $o$, $\pi_{<o}$ is $\pi_J$ for $J = \{ i \mid \mathrm{ord}(i) < o \}$.

**Definition (Restriction to a projection).** For $J \subseteq I$, the map $\rho_J : C \to \pi_J(C)$ is $\rho_J(x) = \mathrm{Proj}_J(x)$. It is continuous and surjective. It is the corestriction of $\mathrm{Proj}_J$ to its image, and it lets a function on $\pi_J(C)$ act on $C$.

**Definition (Restriction between projections).** For $J \subseteq K \subseteq I$, the map $\rho_{KJ} : \pi_K(C) \to \pi_J(C)$ is $\rho_{KJ}(y) = \mathrm{Proj}_J(y)$. It is well defined because $\mathrm{Proj}_J \circ \mathrm{Proj}_K = \mathrm{Proj}_J$. It is continuous and surjective, and $\rho_{KJ} \circ \rho_K = \rho_J$.

**Definition (Pull back between ordinals).** For ordinals $o_1 \leq o_2$, let $\rho$ be the restriction from $\pi_{<o_2}(C)$ to $\pi_{<o_1}(C)$. The linear map $$\pi^\ast_{o_1, o_2} : \mathrm{LC}(\pi_{<o_1}(C)) \to \mathrm{LC}(\pi_{<o_2}(C)), \qquad h \mapsto h \circ \rho,$$ is the pull back. For $C$ itself in place of $\pi_{<o_2}(C)$ this is the map $\pi^\ast$ of the limit step in Section 3.

**Definition (The smaller set).** For an ordinal $o$, the *smaller set* $\mathrm{Sm}(C, o) \subseteq \mathrm{LC}(C)$ is the image under $\pi^\ast$ of the set of evaluations of the good products of $\pi_{<o}(C)$. It is the part of the good products of $C$ that is visible below $o$.

### Theorems and proofs

**Lemma (Pull backs are injective).** The map $\pi^\ast_{o_1, o_2}$ is injective.

*Proof.* If $h \circ \rho = h' \circ \rho$, then $h = h'$ because $\rho$ is surjective. $\square$

**Lemma (Evaluation along a restriction).** Let $l$ be a product whose entries lie in $J$. Then $\mathrm{ev}_{\pi_J(C)}(l) \circ \rho_J = \mathrm{ev}_C(l)$.

*Proof.* For $i \in J$ and $x \in C$, the coordinate $i$ of $\mathrm{Proj}_J(x)$ is $x_i$. So $e_i(\rho_J(x)) = e_i(x)$. The evaluation of $l$ is the product of the $e_i$ for the entries $i$ of $l$, and all of them lie in $J$. $\square$

**Lemma (Evaluation along a restriction between projections).** Let $J \subseteq K$ and let $l$ be a product whose entries lie in $J$. Then $\mathrm{ev}_{\pi_J(C)}(l) \circ \rho_{KJ} = \mathrm{ev}_{\pi_K(C)}(l)$.

*Proof.* The same computation applies on $\pi_K(C)$: for $i \in J$ and $y \in \pi_K(C)$, the coordinate $i$ of $\mathrm{Proj}_J(y)$ is $y_i$. $\square$

**Proposition (Good products move up).** Let $o_1 \leq o_2$, and let $l$ be good for $\pi_{<o_1}(C)$. Then $l$ is good for $\pi_{<o_2}(C)$.

*Proof.* First, each entry $i$ of $l$ has $\mathrm{ord}(i) < o_1$. Otherwise $e_i = 0$ on $\pi_{<o_1}(C)$, so $\mathrm{ev}(l) = 0$ is in every span, and $l$ is not good. Each product $m < l$ has head at most the head of $l$, so its entries also have order less than $o_1$. By the previous lemma, $\mathrm{ev}_{\pi_{<o_2}(C)}(m) = \pi^\ast_{o_1, o_2}(\mathrm{ev}_{\pi_{<o_1}(C)}(m))$ for $m = l$ and for all $m < l$. Assume that $\mathrm{ev}_{\pi_{<o_2}(C)}(l)$ is a combination of the $\mathrm{ev}_{\pi_{<o_2}(C)}(m)$ with $m < l$. The map $\pi^\ast_{o_1, o_2}$ is linear and injective, so the same combination holds on $\pi_{<o_1}(C)$. This contradicts the goodness of $l$ for $\pi_{<o_1}(C)$. $\square$

**Proposition (Good products at a limit ordinal).** Let $o$ be a limit ordinal and let $C$ be contained in $o$. Then the set $R(C)$ of evaluations of the good products of $C$ equals $\bigcup_{o' < o} \mathrm{Sm}(C, o')$. In particular there is a bijection between $R(C)$ and this union.

*Proof.* Since $C$ is contained in $o$, $\pi_{<o}(C) = C$. Let $l$ be good for $C$. As in Section 3, its entries have order less than $o$, and $o' = \mathrm{ord}(\mathrm{head}(l)) + 1 < o$, since $o$ is a limit; for the empty product take $o' = 0$. The limit step of Section 3 shows that $l$ is good for $\pi_{<o'}(C)$, and the lemma on evaluations gives $\mathrm{ev}_C(l) = \pi^\ast(\mathrm{ev}_{\pi_{<o'}(C)}(l))$. So $\mathrm{ev}_C(l) \in \mathrm{Sm}(C, o')$. Conversely, let $l$ be good for $\pi_{<o'}(C)$ with $o' < o$. By the previous proposition, $l$ is good for $\pi_{<o}(C) = C$, and again $\pi^\ast(\mathrm{ev}_{\pi_{<o'}(C)}(l)) = \mathrm{ev}_C(l)$. So the two sets are equal. $\square$

**Corollary (Independence through the smaller sets).** Let $o$ and $C$ be as in the proposition. The evaluations of the good products of $C$ are linearly independent if and only if the family of the elements of $\bigcup_{o' < o} \mathrm{Sm}(C, o')$ is linearly independent.

*Proof.* Distinct good products $l < l'$ have distinct evaluations: if $\mathrm{ev}(l) = \mathrm{ev}(l')$, then $\mathrm{ev}(l')$ is in the span of the evaluations of the products $m < l'$, and $l'$ is not good. So the family of evaluations of the good products is injective, and it is linearly independent exactly when its image $R(C)$ is. By the proposition, $R(C)$ is the union. $\square$

The limit step of Section 3 then ends as follows. Each $\mathrm{Sm}(C, o')$ is independent by $P(o')$ and the injectivity of $\pi^\ast$. The sets increase with $o'$, by the proposition on good products, and a union of a chain of independent sets is independent.

### Examples

**Example (Three points).** Take the example of Section 3: $I = \{0, 1\}$, $C = \{a, b, c\}$ with $a = (0,0)$, $b = (1,0)$, $c = (1,1)$. Here $\mathrm{ord}(0) = 0$ and $\mathrm{ord}(1) = 1$. The projection $\pi_{<1}(C)$ keeps the coordinate $0$, so it is $\{(0,0), (1,0)\}$, and $\rho$ sends $a \mapsto (0,0)$ and $b, c \mapsto (1,0)$. On $\pi_{<1}(C)$ the function $e_0$ has the values $(0, 1)$, and $e_0 \circ \rho$ has the values $(0, 1, 1)$ on $(a, b, c)$. This is $e_0$ on $C$, as the lemma on evaluations says. The good products of $\pi_{<1}(C)$ are $[\,]$ and $[0]$. Both are good for $C$, as the proposition says. The product $[1]$ is good for $C$ but not for $\pi_{<1}(C)$, where $e_1 = 0$. So good products move up and not down.

**Example (A convergent sequence).** Let $I = \mathbb{N}$, let $e_n \in \{0,1\}^{\mathbb{N}}$ have a single $1$ at the place $n$, and let $C = \{e_n \mid n \in \mathbb{N}\} \cup \{0\}$, which is contained in $\omega$. On $C$, $e_i(e_n) = 1$ exactly for $i = n$, and $e_i(0) = 0$. A product of two or more entries evaluates to $0$. The good products of $C$ are $[\,]$ and $[n]$ for all $n$. For $m < \omega$, $\pi_{<m}(C) = \{e_0, \dots, e_{m-1}, 0\}$, whose good products are $[\,], [0], \dots, [m-1]$. So $\mathrm{Sm}(C, m)$ is $\{1, e_0, \dots, e_{m-1}\}$, and the union over $m$ is the set of evaluations of the good products of $C$.

### The library around it

::: mathlib
`Profinite.NobelingProof.GoodProducts.linearIndependent_iff_union_smaller` · `Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit`

For `ho : Order.IsSuccLimit o` and `hsC : contained C o`, the linear independence of `GoodProducts.eval C` is equivalent to that of the family of elements of `⋃ e, GoodProducts.smaller C e`, with `e` running over the ordinals below `o`. It is the corollary above, and `GoodProducts.Plimit` uses it.

<?decl Profinite.NobelingProof.GoodProducts.linearIndependent_iff_union_smaller?>
:::

- `Profinite.NobelingProof.ProjRestrict`: the map $\rho_J$, from `C` to `π C J`. `Profinite.NobelingProof.continuous_projRestrict` gives its continuity.
- `Profinite.NobelingProof.ProjRestricts`: the map $\rho_{KJ}$, from `π C K` to `π C J` for `hJK : ∀ i, J i → K i`; `Profinite.NobelingProof.surjective_projRestricts` says it is surjective.
- `Profinite.NobelingProof.πs'`: the linear map $\pi^\ast_{o_1, o_2}$ for `h : o₁ ≤ o₂`, injective by `Profinite.NobelingProof.injective_πs'`. The map to `C` is `Profinite.NobelingProof.πs`.
- `Profinite.NobelingProof.Products.evalFacProp`: the lemma on evaluation along $\rho_J$, as an equation of functions `l.eval (π C J) ∘ ProjRestrict C J = l.eval C`.
- `Profinite.NobelingProof.Products.evalFacProps`: the lemma on evaluation along $\rho_{KJ}$.
- `Profinite.NobelingProof.Products.isGood_mono`: the proposition that good products move up.
- `Profinite.NobelingProof.GoodProducts.smaller`: the set $\mathrm{Sm}(C, o)$, the image under `πs C o` of `GoodProducts.range` of the projection.
- `Profinite.NobelingProof.GoodProducts.range_equiv`: the bijection of the proposition, built from the equality `Profinite.NobelingProof.GoodProducts.union`.

Common errors of a learner: The projections in Mathlib are subsets of $\{0,1\}^I$, not of $\{0,1\}^J$; the coordinates outside $J$ are set to `false`. The lemmas on evaluations need the hypothesis that every entry of `l` lies in `J`. The order $o$ is an ordinal, and `ord I i` compares the place of `i` with it.

### Exercises

1. (A) Show that $\mathrm{Proj}_J \circ \mathrm{Proj}_K = \mathrm{Proj}_J$ for $J \subseteq K$. *Hint:* compare coordinates.
2. (A) Show that $\pi_J(\pi_K(C)) = \pi_J(C)$ for $J \subseteq K$. *Hint:* use the first exercise.
3. (B) Show that a product with an entry outside $J$ is never good for $\pi_J(C)$. *Hint:* the function $e_i$ vanishes on $\pi_J(C)$ for $i \notin J$.
4. (B) In the example of the convergent sequence, show that each $h \in \mathrm{LC}(C)$ equals $h(0) \cdot 1 + \sum_{n < N} (h(e_n) - h(0))\, e_n$ for some $N$. *Hint:* a locally constant function is constant on a neighbourhood of $0$.
5. (C) Let $C = \{0, 1\}^{\mathbb{N}}$ and $o = \omega$. Show that every product is good for $C$, and describe $\mathrm{Sm}(C, m)$ for $m < \omega$. *Hint:* on $\{0,1\}^m$ the $2^m$ products of distinct $e_i$ form a basis.

### Notes and history

The steps of this section are the limit case of the inductive proof of Theorem 5.4 of the lecture notes of Scholze on condensed mathematics, which the source files follow. The notation $\mathrm{Sm}(C, o)$ is local to this section; Mathlib calls the set `smaller`.

The Mathlib Author of `Nobeling.Basic` and `Nobeling.ZeroLimit` is Dagur Asgeirsson.

### Reference

<?reference?>
