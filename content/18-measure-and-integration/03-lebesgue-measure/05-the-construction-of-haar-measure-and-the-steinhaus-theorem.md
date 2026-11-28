---
title: The construction of Haar measure and the Steinhaus theorem
kind: theory
modules:
  - Mathlib.MeasureTheory.Measure.Haar.Basic
  - Mathlib.MeasureTheory.Measure.Haar.OfBasis
explains:
  E3: [MeasureTheory.Measure.haarMeasure, MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos, Real.measureSpace]
  E2: []
  E1: auto
families: []
requires: [V07, V13, V18.C01, V18.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The construction of Haar measure and the Steinhaus theorem

### Overview

Section 2 states the theorem of Haar: a locally compact Hausdorff group has a left invariant regular measure, finite on compact sets and positive on open sets, unique up to a factor. This section gives the construction of that measure by covering numbers, as Mathlib does it, and proves the combinatorial lemmas on which it rests. It then proves the theorem of Steinhaus: for a set $E$ of positive Haar measure, the set $E E^{-1}$ of the quotients is a neighbourhood of the identity. The section ends with the volume of the real line, which Mathlib defines as a Haar measure, and shows that it is the Lebesgue measure of Section 1.

The groups here are written multiplicatively, as in the Mathlib name `haarMeasure`. The additive form, with $E - E$ in place of $E E^{-1}$, is the same proof.

### Definitions

Let $G$ be a locally compact Hausdorff topological group. For a compact $K \subseteq G$ and a set $V$ with nonempty interior, the *covering number* $(K : V)$ is the least $n$ such that $K \subseteq g_1 V \cup \dots \cup g_n V$ for some $g_1, \dots, g_n \in G$. It is finite: the translates $g \operatorname{int} V$ with $g \in G$ are open and cover $G$, so finitely many of them cover $K$.

Fix a compact $K_0$ with nonempty interior. For an open neighbourhood $V$ of $1$, put
$$h_V(K) = \frac{(K : V)}{(K_0 : V)}$$
for each compact $K$. The number $h_V(K)$ compares the size of $K$ with the size of $K_0$, measured with the small set $V$ as a unit.

**Definition (the Haar measure of $K_0$).** Let $h$ be a limit point of the functions $h_V$ as $V$ shrinks to $1$, in the sense of Lemma 2 below. It is a content on the compact sets. Let $\mu_h$ be the measure of this content: the inner content of an open $U$ is $\sup\{h(K) : K \subseteq U \text{ compact}\}$, the outer measure of a set $A$ is the infimum of the inner contents of the open sets that contain $A$, and $\mu_h$ is the restriction of this outer measure to the Borel sets. The *Haar measure normalized by $K_0$* is
$$\mu_{K_0} = \frac{1}{\mu_h(K_0)} \, \mu_h.$$

The motivation is Haar's idea of counting. On $\mathbb{R}$ with $V = (-\delta, \delta)$, the number $(K : V)$ is about the length of $K$ divided by $2\delta$, and the quotient by $(K_0 : V)$ removes the unit $2\delta$. The covering numbers use only the group operation and the topology, so the construction works in every locally compact group.

The first properties of $\mu_{K_0}$ are these.

- It is left invariant, because $h$ is left invariant (Lemma 1, part 2), and the inner content and the outer measure are built from $h$ by invariant operations.
- It gives $K_0$ the value $1$, by the normalization.
- It is finite on compact sets and positive on nonempty open sets: a compact $K$ lies in an open set with compact closure $L$, and $h(L) \le (L : K_0) < \infty$; a nonempty open $U$ contains a compact $C$ with nonempty interior, and $1 = h(K_0) \le (K_0 : C) \, h(C)$ by Lemma 1, part 4, so $h(C) > 0$.
- It is regular: outer regular by the definition of the outer measure, and inner regular on open sets by the definition of the inner content.

The proof that the Borel sets are Carathéodory measurable for the outer measure of a content, and that $\mu_h$ is finite on compact sets, is the general extension of a content to a measure. Chapter 5, Section 6 describes that extension in the library, and this section does not repeat it.

::: mathlib
`MeasureTheory.Measure.haarMeasure` · `Mathlib.MeasureTheory.Measure.Haar.Basic`

`haarMeasure K₀` for `K₀ : PositiveCompacts G`, a compact set with nonempty interior. The steps of the construction are `MeasureTheory.Measure.haar.index` for $(K : V)$, `MeasureTheory.Measure.haar.prehaar` for $h_V$, `MeasureTheory.Measure.haar.chaar` for the limit $h$, and `MeasureTheory.Measure.haar.haarContent` for the content. The value at `K₀` is `1` by `MeasureTheory.Measure.haarMeasure_self`, the instances `MeasureTheory.Measure.isHaarMeasure_haarMeasure` and `MeasureTheory.Measure.regular_haarMeasure` give the other properties, and the additive form is `MeasureTheory.Measure.addHaarMeasure`.

<?decl MeasureTheory.Measure.haarMeasure?>
:::

**Definition (the volume of the real line).** The default measure on $\mathbb{R}$ is the additive Haar measure that gives the value $1$ to the parallelepiped of an orthonormal basis of $\mathbb{R}$. An orthonormal basis of $\mathbb{R}$ is $\{1\}$ or $\{-1\}$, and its parallelepiped is $[0, 1]$ or $[-1, 0]$. So the default measure is the additive Haar measure $\lambda'$ with $\lambda'([0, 1]) = 1$ or $\lambda'([-1, 0]) = 1$, and both conditions give the same measure by invariance.

The motivation is uniformity: every finite dimensional real inner product space gets its volume by the same rule, and the real line is one case. A reader expects the volume of $\mathbb{R}$ to be the length, and Theorem 6 below proves that it is. First properties: $\lambda'$ is translation invariant, finite on compact sets and positive on open intervals, by the definition of a Haar measure, and it gives each interval $[a, b]$ the value $b - a$, by Theorem 6.

::: mathlib
`Real.measureSpace` · `Mathlib.MeasureTheory.Measure.Haar.OfBasis`

The instance `MeasureSpace ℝ`, found from `measureSpaceOfInnerProductSpace`, whose volume is `(stdOrthonormalBasis ℝ E).toBasis.addHaar`. The identification with the Stieltjes measure of the identity is `Real.volume_eq_stieltjes_id`, and the values on intervals are `Real.volume_Icc` and its variants.

<?decl Real.measureSpace?>
:::

### Theorems and proofs

Throughout, $G$ is a locally compact Hausdorff group, $K, L$ are compact, and $V$ has nonempty interior.

**Lemma 1 (Covering numbers).** The covering numbers have five properties.

1. If $K \subseteq L$, then $(K : V) \le (L : V)$.
2. For $g \in G$, $(gK : V) = (K : V)$.
3. $(K \cup L : V) \le (K : V) + (L : V)$.
4. If $C$ is compact with nonempty interior, then $(K : V) \le (K : C)(C : V)$.
5. If $K V^{-1} \cap L V^{-1} = \emptyset$, then $(K \cup L : V) = (K : V) + (L : V)$.

*Proof.* Part 1: a cover of $L$ covers $K$. Part 2: if $K \subseteq \bigcup_i g_i V$, then $gK \subseteq \bigcup_i g g_i V$, so $(gK : V) \le (K : V)$; apply this to $g^{-1}$ and $gK$ for the other inequality. Part 3: the union of a cover of $K$ and a cover of $L$ covers $K \cup L$. Part 4: cover $K$ by $(K : C)$ translates $a_i C$, and $C$ by $(C : V)$ translates $b_j V$. Then the translates $a_i b_j V$ cover $K$. Part 5: let $K \cup L \subseteq g_1 V \cup \dots \cup g_n V$ with $n$ minimal. If a translate $g_i V$ meets both $K$ and $L$, say $k = g_i v$ and $l = g_i v'$, then $g_i = k v^{-1} = l v'^{-1} \in K V^{-1} \cap L V^{-1}$, which is empty. So the translates that meet $K$ and the translates that meet $L$ are two disjoint subfamilies, which cover $K$ and $L$. Thus $(K : V) + (L : V) \le n$, and part 3 gives the equality. $\square$

By part 4 with $C = K_0$, $0 \le h_V(K) \le (K : K_0)$ for each $V$, a bound that does not depend on $V$.

**Lemma 2 (The limit content).** There is a function $h$ on the compact sets with $h(K_0) = 1$ and $0 \le h(K) \le (K : K_0)$, which is monotone, left invariant and subadditive, and additive on disjoint compact sets.

*Proof.* Let $P = \prod_K [0, (K : K_0)]$, the product over all compact $K$. It is compact by the theorem of Tychonoff (Volume 13), and each $h_V$ is a point of $P$. For an open neighbourhood $U$ of $1$, let $F_U$ be the closure in $P$ of the set $\{h_V : V \subseteq U \text{ open}, 1 \in V\}$. For finitely many $U_1, \dots, U_n$, the set $F_{U_1 \cap \dots \cap U_n}$ is nonempty and lies in each $F_{U_i}$. So the closed sets $F_U$ have the finite intersection property, and by compactness their intersection contains a point $h$.

Each $h_V$ satisfies $h_V(K_0) = 1$ and the inequalities of Lemma 1, parts 1 to 3, divided by $(K_0 : V)$. Each of these conditions involves finitely many coordinates and is closed in $P$. So it holds on each $F_U$, and for $h$.

For additivity, let $K$ and $L$ be disjoint compact sets. In a Hausdorff group there is an open neighbourhood $U_0$ of $1$ with $K U_0^{-1} \cap L U_0^{-1} = \emptyset$ (Volume 14). For each open $V \ni 1$ with $V \subseteq U_0$, part 5 of Lemma 1 gives $h_V(K \cup L) = h_V(K) + h_V(L)$. The set of the points of $P$ with this equality is closed and contains the generators of $F_{U_0}$, so it contains $F_{U_0}$ and $h$. $\square$

::: mathlib
`MeasureTheory.Measure.haar.index_union_eq` · `Mathlib.MeasureTheory.Measure.Haar.Basic`

Lemma 1, part 5: under `Disjoint (K₁.carrier * V⁻¹) (K₂.carrier * V⁻¹)`, the index of the union is the sum. Part 3 is `MeasureTheory.Measure.haar.index_union_le`, part 4 is `MeasureTheory.Measure.haar.le_index_mul`, and the additivity of Lemma 2 is `MeasureTheory.Measure.haar.chaar_sup_eq`.

<?decl MeasureTheory.Measure.haar.index_union_eq?>
:::

**Lemma 3 (Small differences of translates).** Let $\mu$ be a left invariant measure on $G$, finite on compact sets, such that every measurable set of finite measure contains compact sets of measure arbitrarily close to its own. Let $K$ be compact with $\mu(K) > 0$. There is a neighbourhood $W$ of $1$ such that $\mu(gK \setminus K) < \mu(K)$ for all $g \in W$.

*Proof.* The set $K$ is closed, since $G$ is Hausdorff. As $G$ is locally compact, $K$ has a compact neighbourhood $L$, so $\mu(L) < \infty$. The set $O = \operatorname{int} L \setminus K$ is open, so measurable, with finite measure. Choose a compact $C \subseteq O$ with $\mu(O \setminus C) < \mu(K)$. Then $U = \operatorname{int} L \setminus C$ is open, it contains $K$, and $U \setminus K = O \setminus C$, so $\mu(U \setminus K) < \mu(K)$. For a compact $K$ inside an open $U$ there is a neighbourhood $W$ of $1$ with $W K \subseteq U$ (Volume 14). For $g \in W$, $gK \setminus K \subseteq U \setminus K$. $\square$

**Theorem 4 (Steinhaus).** Let $\mu$ be a Haar measure on $G$ that is inner regular: each measurable set $E$ satisfies $\mu(E) = \sup\{\mu(K) : K \subseteq E \text{ compact}\}$. If $E$ is measurable with $\mu(E) > 0$, then $E E^{-1} = \{x y^{-1} : x, y \in E\}$ is a neighbourhood of $1$.

*Proof.* By inner regularity there is a compact $K \subseteq E$ with $\mu(K) > 0$. A Haar measure is finite on compact sets, and inner regularity on all measurable sets includes the hypothesis of Lemma 3. Let $W$ be the neighbourhood of Lemma 3 and $g \in W$. Suppose $gK \cap K = \emptyset$. Then $gK \setminus K = gK$, and left invariance gives $\mu(gK \setminus K) = \mu(gK) = \mu(K)$, which contradicts $\mu(gK \setminus K) < \mu(K)$. So there are $x, y \in K$ with $g x = y$, and $g = y x^{-1} \in K K^{-1} \subseteq E E^{-1}$. Thus $W \subseteq E E^{-1}$. $\square$

::: mathlib
`MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos` · `Mathlib.MeasureTheory.Measure.Haar.Basic`

Theorem 4 with `[IsHaarMeasure μ] [LocallyCompactSpace G] [μ.InnerRegular]`, for a measurable `E` with `0 < μ E`. The conclusion is `E / E ∈ 𝓝 1`. The form `MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos_ne_top` asks only for inner regularity on sets of finite measure and for `μ E ≠ ∞`, and the additive form is `MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos`.

<?decl MeasureTheory.Measure.div_mem_nhds_one_of_haar_pos?>
:::

**Corollary 5 (Measurable subgroups).** Let $H$ be a measurable subgroup of $G$ with $\mu(H) > 0$ for an inner regular Haar measure $\mu$. Then $H$ is open. In particular a measurable additive subgroup of $\mathbb{R}$ with positive Lebesgue measure is $\mathbb{R}$.

*Proof.* Theorem 4 gives a neighbourhood $W \subseteq H H^{-1} = H$ of $1$. For $h \in H$, $hW \subseteq H$ is a neighbourhood of $h$, so $H$ is open. An open subgroup is closed too, since its complement is a union of open cosets. In $\mathbb{R}$, which is connected, a nonempty open and closed set is $\mathbb{R}$. $\square$

**Theorem 6 (The volume of the line).** The default measure $\lambda'$ on $\mathbb{R}$ is the Lebesgue measure $\lambda$ of Section 1.

*Proof.* The measure $\lambda'$ is translation invariant and finite on compact sets. Theorem 1 of Section 2 with $n = 1$ gives $\lambda' = c \lambda$ with $c = \lambda'((0, 1])$. A Haar measure on $\mathbb{R}$ gives each point the value $0$: the $k$ points $\{j/k\}$ with $0 \le j < k$ lie in $[0, 1]$ and all have the same measure, so a single point has measure at most $\lambda'([0, 1])/k$ for each $k$. Thus $c = \lambda'([0, 1]) = 1$ in the case of the basis $\{1\}$. In the case of $\{-1\}$, $\lambda'([-1, 0]) = 1$, and the translate by $1$ gives $\lambda'([0, 1]) = 1$ again. $\square$

### Examples

**Example (a finite group).** Let $G$ be a finite group with the discrete topology and $K_0 = \{1\}$. With $V = \{1\}$, which is open, $(K : V) = |K|$, the number of elements, and $(K_0 : V) = 1$. For every open $V \ni 1$ with $V \subseteq \{1\}$ the same values hold, so $h(K) = |K|$. The Haar measure normalized by $\{1\}$ is the counting measure. Normalized by $K_0 = G$, it is the uniform probability measure $A \mapsto |A|/|G|$.

**Example (the real line).** Let $G = \mathbb{R}$, $K_0 = [0, 1]$ and $V = (-\delta, \delta)$. An interval $[a, b]$ needs $\lfloor (b - a)/(2\delta) \rfloor + 1$ translates of $V$: fewer open intervals of length $2\delta$ cannot cover a closed interval of length $b - a$, and this many suffice. So
$$h_V([a, b]) = \frac{\lfloor (b - a)/(2\delta) \rfloor + 1}{\lfloor 1/(2\delta) \rfloor + 1} \to b - a \quad (\delta \to 0).$$
The limit content gives the length to intervals, and the measure is the Lebesgue measure, by Theorem 1 of Section 2.

**Example (the multiplicative group of positive reals).** Let $G = (0, \infty)$ with multiplication. The logarithm is an isomorphism of topological groups onto $(\mathbb{R}, +)$. So $\mu(A) = \lambda(\log A)$ is a left invariant measure on $G$: $\mu(gA) = \lambda(\log g + \log A) = \mu(A)$. It is a Haar measure with $\mu([1, e]) = 1$, so it is the Haar measure normalized by $[1, e]$ by the uniqueness theorem of Section 2. It gives $[a, b]$ the value $\log b - \log a$. Chapter 8 writes it as $dx/x$.

**Example (the Cantor set).** The Cantor set $C \subseteq [0, 1]$ has $\lambda(C) = 0$, but $C - C = [-1, 1]$. So the converse of Theorem 4 fails: $E - E$ can be a neighbourhood of $0$ for a null set $E$.

**Counterexample (positive measure is needed).** The set $\mathbb{Q}$ is an additive subgroup of $\mathbb{R}$, and $\mathbb{Q} - \mathbb{Q} = \mathbb{Q}$ has empty interior. Theorem 4 does not apply, because $\lambda(\mathbb{Q}) = 0$. Corollary 5 shows more: each proper measurable subgroup of $\mathbb{R}$, such as $\mathbb{Q}$ or $\mathbb{Z}$, is null.

### The library around it

The construction in `Mathlib.MeasureTheory.Measure.Haar.Basic` follows the definitions above. The product $P$ of Lemma 2 is `MeasureTheory.Measure.haar.haarProduct`, the function `MeasureTheory.Measure.haar.chaar` is the chosen limit point, with `MeasureTheory.Measure.haar.chaar_self`, `MeasureTheory.Measure.haar.chaar_mono`, `MeasureTheory.Measure.haar.chaar_sup_le` and `MeasureTheory.Measure.haar.is_left_invariant_chaar`. The value of the measure is `MeasureTheory.Measure.haarMeasure_apply`, a quotient of the outer measure of the content by the measure of `K₀`.

The uniqueness theorem `MeasureTheory.Measure.haarMeasure_unique` of Section 2 needs a second countable group. The file `Mathlib.MeasureTheory.Measure.Haar.Unique` removes this hypothesis for regular measures.

The file `Mathlib.MeasureTheory.Measure.Haar.OfBasis` defines `Module.Basis.addHaar b`, the Haar measure that gives the parallelepiped of the basis `b` the value $1$ (`Module.Basis.addHaar_self`). The instance `measureSpaceOfInnerProductSpace` uses an orthonormal basis, and `Real.measureSpace` is the case of $\mathbb{R}$, declared again so that instance search finds it fast on products.

Common errors of a learner:

- Using `div_mem_nhds_one_of_haar_pos` for a measure that is only outer regular. On a group that is not σ-compact, a Haar measure need not be inner regular on all measurable sets; the form `div_mem_nhds_one_of_haar_pos_ne_top` asks only for inner regularity on sets of finite measure.
- Expecting `haarMeasure K₀ K` to equal `chaar K₀ K` on a compact `K`. The measure of a compact set is the infimum over open neighbourhoods, which can be larger than the content.
- Writing `E - E` for `E / E` in a multiplicative group: in Mathlib, `E / E` is the set of the quotients `x / y = x * y⁻¹`.

### Exercises

1. (A) Compute $([0, 3] : (-\tfrac12, \tfrac12))$ and $([0, 1] \cup [2, 3] : (-\tfrac12, \tfrac12))$, and check part 5 of Lemma 1.
2. (A) Let $G = \mathbb{Z}$ with the discrete topology and $K_0 = \{0\}$. Show that the Haar measure normalized by $K_0$ is the counting measure.
3. (B) Prove that $(K : V) \ge \mu(K)/\mu(V)$ for each left invariant measure $\mu$ with $0 < \mu(V) < \infty$, and deduce a lower bound for $h_V(K)$.
4. (B) Let $E \subseteq \mathbb{R}$ be measurable with $\lambda(E) > 0$. Show that $E - E$ contains an interval $(-\delta, \delta)$, and that $E + E$ contains an interval.
5. (B) Let $f : \mathbb{R} \to \mathbb{R}$ be additive, $f(x + y) = f(x) + f(y)$, and bounded on a measurable set of positive measure. Show that $f$ is bounded near $0$, and deduce that $f(x) = f(1) x$. *Hint:* use Theorem 4 and $f(x - y) = f(x) - f(y)$.
6. (C) Show that the Haar measure of the multiplicative group $(0, \infty)$ normalized by $[1, e]$ gives $[a, b]$ the value $\log b - \log a$ from the covering numbers directly, with $V = (e^{-\delta}, e^{\delta})$.

### Notes and history

The construction by covering numbers is Haar's, with the limit taken by compactness in the product space; the extension of a content to a measure goes back to the work of Carathéodory on outer measures. The theorem on $E - E$ for sets of positive Lebesgue measure on the line carries the name of Hugo Steinhaus, and its extension to locally compact groups that of André Weil.

### Reference

<?reference?>
