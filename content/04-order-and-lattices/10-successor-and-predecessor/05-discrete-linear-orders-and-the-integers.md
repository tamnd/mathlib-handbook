---
title: Discrete linear orders and the integers
kind: theory
modules:
  - Mathlib.Order.SuccPred.LinearLocallyFinite
  - Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder
explains:
  E3: [orderIsoIntOfLinearSuccPredArch, LocallyFiniteOrder.orderAddMonoidEquiv]
  E2: [countable_of_linear_succ_pred_arch, orderIsoRangeToZOfLinearSuccPredArch, orderIsoRangeOfLinearSuccPredArch, LocallyFiniteOrder.orderMonoidEquiv, LocallyFiniteOrder.orderMonoidWithZeroEquiv]
  E1: auto
lower:
  countable_of_linear_succ_pred_arch: "a corollary of injective_toZ: an injective map into the integers makes the order countable"
  orderIsoRangeToZOfLinearSuccPredArch: "the corestriction of the strictly monotone map toZ to its range, the first step of orderIsoIntOfLinearSuccPredArch"
  orderIsoRangeOfLinearSuccPredArch: "the form of orderIsoIntOfLinearSuccPredArch for an order with a bottom and a top, with a Finset.range of the natural numbers in place of the integers"
  LocallyFiniteOrder.orderMonoidEquiv: "the multiplicative form of LocallyFiniteOrder.orderAddMonoidEquiv, obtained by OrderAddMonoidIso.toMultiplicative"
  LocallyFiniteOrder.orderMonoidWithZeroEquiv: "the form of LocallyFiniteOrder.orderMonoidEquiv for a group with zero, applied to the units and extended by WithZero"
families: []
requires: [V04.C01, V04.C02, V04.C07, V04.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Discrete linear orders and the integers

### Overview

The integers are the model of a discrete order: each integer has a next one and a previous one, and finitely many steps lead from any integer to any larger integer. This section proves that these properties characterise $\mathbb{Z}$. A nonempty linear order with a successor and a predecessor, with no maximum and no minimum, in which each element above $a$ is reached from $a$ in finitely many steps, is order isomorphic to $\mathbb{Z}$.

Section 2 of this chapter defines the map that the proof uses. Fix a base point $i_0$. The map $t$ counts the successor steps from $i_0$ to an element above $i_0$, and counts the predecessor steps, with a minus sign, to an element below $i_0$. This section proves that $t$ is strictly monotone, which gives the countability of these orders and an isomorphism with the image of $t$. Without end points, the image is all of $\mathbb{Z}$. With a bottom and a top, the image is a finite range $\{0, \dots, n\}$.

The second theorem of the section is the algebraic form. A nontrivial linearly ordered abelian group in which each interval $[a, b]$ is finite is isomorphic to $\mathbb{Z}$ as an ordered group. The proof uses the least positive element, which plays the part of the number $1$. The multiplicative form and the form for groups with zero, which describe the value groups of discrete valuations, follow from it.

### Definitions

Let $\iota$ be a linear order with a successor map $\operatorname{succ}$ and a predecessor map $\operatorname{pred}$, as in Section 1 of this chapter, and assume that $\iota$ is Archimedean in the sense of Section 2: for $a \le b$ there is $n \in \mathbb{N}$ with $\operatorname{succ}^{[n]} a = b$. In a linear order this property also holds for the predecessor: for $a \le b$ there is $m$ with $\operatorname{pred}^{[m]} b = a$.

**Definition (The counting map).** Fix $i_0 \in \iota$. For $i \ge i_0$, let $t(i)$ be the least $n \in \mathbb{N}$ with $\operatorname{succ}^{[n]} i_0 = i$. For $i < i_0$, let $t(i) = -m$, where $m$ is the least natural number with $\operatorname{pred}^{[m]} i_0 = i$. This defines a map $t : \iota \to \mathbb{Z}$ with $t(i_0) = 0$.

For $i < i_0$ the number $m$ is at least $1$, because $\operatorname{pred}^{[0]} i_0 = i_0 \ne i$. So $t(i) \ge 0$ exactly when $i \ge i_0$. The library calls this map `toZ i0`, and Section 2 lists its lemmas.

**Definition (Locally finite ordered group).** A linearly ordered abelian group $G$ is *locally finite* if each interval $[a, b]$ of $G$ is a finite set. It is *nontrivial* if it has an element other than $0$.

The group $\mathbb{Z}$ is locally finite, and $\mathbb{Q}$ is not, because $[0, 1]$ contains each $1/n$.

### Theorems and proofs

**Lemma (Iterates of the successor).** Let $a \in \iota$. If $\iota$ has no maximum, the map $n \mapsto \operatorname{succ}^{[n]} a$ from $\mathbb{N}$ to $\iota$ is strictly monotone. In each case, $\operatorname{succ}^{[n]} a \le \operatorname{succ}^{[m]} a$ for $n \le m$.

*Proof.* By Section 1, $x \le \operatorname{succ} x$ for each $x$, with equality only when $x$ is maximal. So the sequence $\operatorname{succ}^{[n]} a$ is increasing, which gives the second statement. If $\iota$ has no maximum, then $x < \operatorname{succ} x$ for each $x$, and the sequence is strictly increasing. $\square$

The dual statement holds for the predecessor: the sequence $\operatorname{pred}^{[m]} a$ decreases, strictly if $\iota$ has no minimum.

**Proposition (The counting map is strictly monotone).** For $i, j \in \iota$, $i < j$ gives $t(i) < t(j)$. So $t$ is injective, and $t(i) \le t(j)$ exactly when $i \le j$.

*Proof.* Let $i < j$. There are three cases, because $i \ge i_0$ and $j < i_0$ cannot both hold.

If $i_0 \le i$, write $i = \operatorname{succ}^{[n]} i_0$ and $j = \operatorname{succ}^{[m]} i_0$ with $n = t(i)$ and $m = t(j)$. If $m \le n$, the lemma gives $j \le i$, which is false. So $n < m$.

If $i < i_0 \le j$, then $t(i) < 0 \le t(j)$.

If $j < i_0$, write $i = \operatorname{pred}^{[n]} i_0$ and $j = \operatorname{pred}^{[m]} i_0$ with $t(i) = -n$ and $t(j) = -m$. If $n \le m$, the dual lemma gives $j \le i$, which is false. So $m < n$ and $-n < -m$.

A strictly monotone map from a linear order is an order embedding, by the proposition of Chapter 7, Section 7. $\square$

**Corollary (Countability and the range).** The order $\iota$ is countable, and $t$ is an order isomorphism from $\iota$ onto its image $t(\iota) \subseteq \mathbb{Z}$.

*Proof.* The map $t$ is injective into the countable set $\mathbb{Z}$. It is a bijection onto its image, and it keeps and reflects the order by the proposition. $\square$

::: mathlib
`orderIsoRangeToZOfLinearSuccPredArch` · `Mathlib.Order.SuccPred.LinearLocallyFinite`

The isomorphism `ι ≃o Set.range (toZ hι.some)` needs `[Nonempty ι]`, and chooses the base point with `Nonempty.some`. It is built from `injective_toZ` and `toZ_le_toZ`.

<?decl orderIsoRangeToZOfLinearSuccPredArch?>
:::

::: mathlib
`countable_of_linear_succ_pred_arch` · `Mathlib.Order.SuccPred.LinearLocallyFinite`

An instance with the hypotheses `[LinearOrder ι] [SuccOrder ι] [PredOrder ι] [IsSuccArchimedean ι]`. The empty case is separate, and the other case uses the isomorphism above.

<?decl countable_of_linear_succ_pred_arch?>
:::

**Theorem (Discrete linear orders without end points).** Let $\iota$ be a nonempty linear order with a successor and a predecessor, Archimedean, with no maximum and no minimum. Then $\iota$ is order isomorphic to $\mathbb{Z}$, by the counting map $t$ for any base point $i_0$. Its inverse sends $n \ge 0$ to $\operatorname{succ}^{[n]} i_0$ and $n < 0$ to $\operatorname{pred}^{[-n]} i_0$.

*Proof.* By the proposition, $t$ is an order embedding, so it remains to prove that $t$ is surjective and to compute the inverse. Let $n \ge 0$ and $i = \operatorname{succ}^{[n]} i_0$. Then $i \ge i_0$ by the lemma, and $t(i)$ is the least $k$ with $\operatorname{succ}^{[k]} i_0 = i$. Since $\iota$ has no maximum, the lemma says that $k \mapsto \operatorname{succ}^{[k]} i_0$ is injective, so $k = n$ is the only such $k$, and $t(i) = n$. Now let $n < 0$ and $i = \operatorname{pred}^{[-n]} i_0$. Since $\iota$ has no minimum, the dual lemma gives $i < i_0$, because $-n \ge 1$, and the only $m$ with $\operatorname{pred}^{[m]} i_0 = i$ is $m = -n$. So $t(i) = n$. Thus $t$ is surjective, and the formulas give the inverse. A bijection that keeps and reflects the order is an order isomorphism. $\square$

::: mathlib
`orderIsoIntOfLinearSuccPredArch` · `Mathlib.Order.SuccPred.LinearLocallyFinite`

The isomorphism `ι ≃o ℤ` needs `[NoMaxOrder ι] [NoMinOrder ι] [Nonempty ι]`, besides the successor, the predecessor and `[IsSuccArchimedean ι]`. The function is `toZ` at the point `Nonempty.some`, the surjectivity is `toZ_iterate_succ` and `toZ_iterate_pred`, and the inverse is the formula of the theorem.

<?decl orderIsoIntOfLinearSuccPredArch?>
:::

The hypothesis on the end points decides the image. With a bottom, take $i_0 = \bot$, so that $t$ takes values in $\mathbb{N}$, and Section 2 gives the isomorphism with $\mathbb{N}$ when there is no maximum.

**Corollary (Discrete linear orders with both end points).** Let $\iota$ be a linear order with a successor and a predecessor, Archimedean, with a bottom $\bot$ and a top $\top$, and let $N = t(\top)$ for the base point $\bot$. Then $\iota$ is order isomorphic to $\{0, 1, \dots, N\}$.

*Proof.* Each $i$ satisfies $\bot \le i \le \top$, so $0 \le t(i) \le N$ by the proposition. Conversely, let $0 \le k \le N$ and $i = \operatorname{succ}^{[k]} \bot$. Then $t(i) \le k$ by the definition of $t$. Suppose that $n = t(i) < k$. Then $\operatorname{succ}^{[n]} \bot = \operatorname{succ}^{[k]} \bot$, and the sequence of iterates increases, so $\operatorname{succ}^{[n]} \bot = \operatorname{succ}^{[n + 1]} \bot$. So $i$ is fixed by the successor, hence maximal, and $i = \top$. But then $n = t(\top) = N \ge k$, which contradicts $n < k$. So $t(i) = k$, and each $k \le N$ is a value of $t$. $\square$

::: mathlib
`orderIsoRangeOfLinearSuccPredArch` · `Mathlib.Order.SuccPred.LinearLocallyFinite`

The target is the subtype of `Finset.range ((toZ ⊥ ⊤).toNat + 1)`, which is the set $\{0, \dots, N\}$. The map sends $i$ to the natural number of `toZ ⊥ i`, and the inverse sends $n$ to $\operatorname{succ}^{[n]} \bot$.

<?decl orderIsoRangeOfLinearSuccPredArch?>
:::

In the rest of this part, $G$ is a nontrivial, locally finite, linearly ordered abelian group, written additively.

**Lemma (The least positive element).** The group $G$ has a least element $e$ with $e > 0$.

*Proof.* Since $G$ is nontrivial, it has an element $g \ne 0$, and $g > 0$ or $-g > 0$. So there is an element $a > 0$. The set $(0, a]$ is a subset of the finite set $[0, a]$, and it contains $a$, so it is finite and nonempty, and it has a least element $e$ because the order is linear. Let $b > 0$. If $b \le a$, then $b \in (0, a]$ and $e \le b$. If $a < b$, then $e \le a < b$. $\square$

**Theorem (Locally finite ordered groups are the integers).** Let $e$ be the least positive element of $G$. The map $\varphi : \mathbb{Z} \to G$, $\varphi(n) = n e$, is an isomorphism of ordered groups. So $G$ is isomorphic to $\mathbb{Z}$ as an ordered group, by the inverse of $\varphi$, which sends $e$ to $1$.

*Proof.* The map $\varphi$ is a group homomorphism, because $n e + m e = (n + m) e$. It is strictly monotone: if $n < m$, then $\varphi(m) - \varphi(n) = (m - n) e$ is a sum of $m - n \ge 1$ copies of $e > 0$, and a sum of positive elements is positive, because the addition is monotone. So $\varphi$ is injective, and it keeps and reflects the order, by the proposition of Chapter 7, Section 7.

For the surjectivity, let $g \ge 0$. The elements $k e$ with $k \ge 0$ and $k e \le g$ lie in the finite set $[0, g]$, and they are distinct, because $\varphi$ is injective. So there are finitely many such $k$, and there is at least one, $k = 0$. Let $n$ be the largest. Then $n e \le g < (n + 1) e$, so $0 \le g - n e < e$. By the minimality of $e$, the element $g - n e$ is not positive, so $g = n e$. If $g < 0$, then $-g > 0$, so $-g = n e$ for some $n$, and $g = (-n) e$.

So $\varphi$ is a bijective homomorphism that keeps and reflects the order. Its inverse is a homomorphism, and it keeps and reflects the order also. $\square$

::: mathlib
`LocallyFiniteOrder.orderAddMonoidEquiv` · `Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder`

The isomorphism `G ≃+o ℤ` needs `[AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [LocallyFiniteOrder G] [Nontrivial G]`. Mathlib goes in the other direction: its map sends $a$ to $|[0, a)| - |[0, -a)|$, which is the number $n$ with $a = n e$ in the proof above, since $[0, n e) = \{0, e, \dots, (n - 1) e\}$ for $n \ge 0$.

<?decl LocallyFiniteOrder.orderAddMonoidEquiv?>
:::

**Corollary (The multiplicative form).** Let $H$ be a nontrivial, locally finite, linearly ordered abelian group, written multiplicatively. Then $H$ is isomorphic as an ordered group to the integers with the addition written as a multiplication, by an isomorphism that sends the least element above $1$ to the generator.

*Proof.* The same set $H$ with the product written as a sum is an additive group with the same order, and it satisfies the hypotheses of the theorem. An additive isomorphism with $\mathbb{Z}$ is the same map as a multiplicative isomorphism with the multiplicative copy of $\mathbb{Z}$. $\square$

::: mathlib
`LocallyFiniteOrder.orderMonoidEquiv` · `Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder`

The target is `Multiplicative ℤ`. The definition applies `LocallyFiniteOrder.orderAddMonoidEquiv` to `Additive G` and translates the result with `OrderAddMonoidIso.toMultiplicative`.

<?decl LocallyFiniteOrder.orderMonoidEquiv?>
:::

**Corollary (Groups with zero).** Let $M$ be a linearly ordered commutative group with zero, such that its group of units $M \setminus \{0\}$ is nontrivial and locally finite. Then $M$ is isomorphic, as an ordered monoid with zero, to the multiplicative copy of $\mathbb{Z}$ with a zero adjoined below each element.

*Proof.* In $M$ the element $0$ is the least element, and the other elements form the group of units. So $M$ is the group of units with a least element $0$ adjoined, with $0 \cdot x = 0$. The previous corollary gives an isomorphism of the units with the multiplicative copy of $\mathbb{Z}$. Extend it by $0 \mapsto 0$. The extension keeps the products with $0$ and the order, because $0$ is the least element on both sides. $\square$

::: mathlib
`LocallyFiniteOrder.orderMonoidWithZeroEquiv` · `Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder`

The hypotheses are `LinearOrderedCommGroupWithZero` on $G$, and `LocallyFiniteOrder` and `Nontrivial` on the group of units of $G$. The target is `WithZero (Multiplicative ℤ)`. The proof composes `OrderMonoidIso.withZeroUnits` with the extension of `LocallyFiniteOrder.orderMonoidEquiv` to the adjoined zero.

<?decl LocallyFiniteOrder.orderMonoidWithZeroEquiv?>
:::

### Examples

**Example (The odd integers).** Let $\iota$ be the set of odd integers with the order of $\mathbb{Z}$. The successor of $x$ is $x + 2$ and the predecessor is $x - 2$, there is no maximum and no minimum, and from $a$ to $b \ge a$ there are $(b - a)/2$ steps. So the theorem applies. With the base point $i_0 = 1$, the counting map is $t(x) = (x - 1)/2$: for example $t(7) = 3$, because $7 = 1 + 2 + 2 + 2$, and $t(-5) = -3$. Its inverse is $n \mapsto 2 n + 1$.

**Counterexample (The lexicographic plane).** Let $\iota = \mathbb{Z} \times \mathbb{Z}$ with the lexicographic order: $(a, b) < (c, d)$ when $a < c$, or $a = c$ and $b < d$. The successor of $(a, b)$ is $(a, b + 1)$ and the predecessor is $(a, b - 1)$, and there is no maximum and no minimum. But $\iota$ is not Archimedean: the steps from $(0, 0)$ give only the points $(0, n)$, and never reach $(1, 0)$. And $\iota$ is not isomorphic to $\mathbb{Z}$, because the interval from $(0, 0)$ to $(1, 0)$ is infinite, while each interval of $\mathbb{Z}$ is finite. With the componentwise addition, $\iota$ is also a linearly ordered abelian group that is not locally finite, so the hypothesis of the theorem about groups is also necessary.

**Example (The powers of a prime).** Fix a prime $p$. The set $\{p^k \mid k \in \mathbb{Z}\}$ of positive rational numbers is a linearly ordered abelian group under multiplication. Each interval $[p^a, p^b]$ contains the $b - a + 1$ elements $p^a, \dots, p^b$, so the group is locally finite. The least element above $1$ is $p$, and the isomorphism of the multiplicative corollary sends $p^k$ to $k$. With $0$ adjoined, the set $\{0\} \cup \{p^k \mid k \in \mathbb{Z}\}$ contains the values of the $p$-adic absolute value on $\mathbb{Q}$, and the corollary about groups with zero identifies it with the integers with a zero adjoined.

### The library around it

The lemmas about the counting map are in `Mathlib.Order.SuccPred.LinearLocallyFinite`. The value at the base point is `toZ_of_eq`, the sign is given by `toZ_nonneg` and `toZ_neg`, and `iterate_succ_toZ` and `iterate_pred_toZ` say that the iterates reach $i$ in $t(i)$ steps. The lemma `toZ_iterate_succ_of_not_isMax` computes the value on an iterate without the hypothesis of no maximum, and is the key step of the bounded case. A locally finite linear order has a successor and a predecessor, by `LinearLocallyFiniteOrder.succOrder` and its dual, so `Countable.of_linearOrder_locallyFiniteOrder` follows from the countability above.

In `Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder`, the homomorphism without the hypothesis of nontriviality is `LocallyFiniteOrder.orderAddMonoidHom`, and `LocallyFiniteOrder.orderAddMonoidHom_bijective` is the bijectivity. The lemma `LocallyFiniteOrder.orderAddMonoidEquiv_apply` gives the value of the isomorphism. The multiplicative forms without nontriviality are `LocallyFiniteOrder.orderMonoidHom` and `LocallyFiniteOrder.orderMonoidWithZeroHom`, which are strictly monotone but need not be onto. For a general strictly monotone surjection between linear orders, `StrictMono.orderIsoOfSurjective` builds the order isomorphism.

### Exercises

1. (A) In the odd integers with the base point $-3$, compute the counting map at $5$ and at $-11$.
2. (B) Let $\iota$ satisfy the hypotheses of the theorem about orders without end points, and let $t_0$ and $t_1$ be the counting maps for the base points $i_0$ and $i_1$. Prove that $t_1(i) = t_0(i) - t_0(i_1)$ for each $i$.
3. (B) Prove that the lexicographic plane of the counterexample has the successor and the predecessor that the counterexample states, and that it has no maximum and no minimum.
4. (B) Let $\iota$ be a linear order with a successor and a predecessor, Archimedean, with a bottom and no maximum. Prove that the counting map for the base point $\bot$ is an order isomorphism from $\iota$ to $\mathbb{N}$.
5. (B) Let $\iota$ be a linear order with a successor and a predecessor that is Archimedean. Prove that $[a, b] = \{\operatorname{succ}^{[k]} a \mid k \le t(b)\}$ for the base point $a$ and $a \le b$, and deduce that $\iota$ is locally finite.
6. (B) Let $G$ be a nontrivial, locally finite, linearly ordered abelian group with least positive element $e$. Prove that the interval $[0, n e]$ has $n + 1$ elements for each $n \ge 0$.
7. (C) Prove that the subgroup $\{m + n \sqrt{2} \mid m, n \in \mathbb{Z}\}$ of $\mathbb{R}$ has no least positive element, and deduce that it is not locally finite.

### Notes and history

The characterisation of $\mathbb{Z}$ as the discrete linear order without end points in which each interval is finite is a classical result of order theory, and the same method classifies the finite linear orders and the order of $\mathbb{N}$. The group form is the discrete case of a theorem of Hölder: each Archimedean linearly ordered group embeds into $\mathbb{R}$. A locally finite group is Archimedean, and its image in $\mathbb{R}$ is a subgroup with a least positive element, so it is the cyclic group generated by that element.

The form with zero is the main source of these groups in algebra. A discrete valuation of a field takes its values in a linearly ordered group with zero whose units are isomorphic to $\mathbb{Z}$, and the corollary identifies the value group with the integers with a zero adjoined.

### Reference

<?reference?>
