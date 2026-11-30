---
title: Inclusion and exclusion with weights
kind: theory
modules:
  - Mathlib.Combinatorics.Enumerative.InclusionExclusion
  - Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
  - Mathlib.Combinatorics.Derangements.Finite
explains:
  E3: [Finset.inclusion_exclusion_sum_biUnion, Finset.inclusion_exclusion_sum_inf_compl, IncidenceAlgebra.mu]
  E2: [IncidenceAlgebra.zeta, card_derangements_invariant]
  E1: auto
lower:
  IncidenceAlgebra.zeta: "the constant function 1 of the incidence algebra; the facts about it are IncidenceAlgebra.zeta_mul_zeta and the inverse law IncidenceAlgebra.mu_mul_zeta of the main definition IncidenceAlgebra.mu"
  card_derangements_invariant: "a step of the proof of card_derangements_eq_numDerangements: the number of derangements of a finite type depends only on its size"
families: []
requires: [V03.C03, V03.C06, V04.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Inclusion and exclusion with weights

### Overview

Section 3 of this chapter proves the principle of inclusion and exclusion for the number of elements of a union of finite sets. The same argument gives more. Give each element $a$ a weight $f(a)$ in an abelian group $G$. Then the sum of the weights over a union is an alternating sum of the sums of the weights over the intersections. The count is the case $f = 1$ and $G = \mathbb{Z}$.

The weighted form is useful when the quantity of interest is not a number of elements. Examples are the sum of the integers in an interval that are prime to a given number, the generating polynomial $\sum_a X^a$ of such a set, and a probability, where the weight is the probability of a point. In each case the intersections are easier to sum over than the union or the complement.

This section states the two weighted forms of Mathlib, the form for a union and the form for the complement of a union, and proves both from one identity of indicator functions. It ends with the formula of Euler for his totient function as an application of the count form. The last definition is the Möbius function of a locally finite partial order. It turns inclusion and exclusion into a principle for every such order, and the lattice of subsets gives back the forms of this section.

Throughout, $\alpha$ is a type with decidable equality, $G$ is an additive abelian group, $f : \alpha \to G$ is a function, $s$ is a finite index set and $S_i \subseteq \alpha$ is a finite set for each $i \in s$. For an integer $k$ and $g \in G$, $k \cdot g$ is the integer multiple, the action of $\mathbb{Z}$ on $G$.

### Definitions

**Definition (Indicator function).** Let $A \subseteq \alpha$. The *indicator function* of $A$ is the function $\mathbf{1}_A : \alpha \to \mathbb{Z}$ with $\mathbf{1}_A(a) = 1$ for $a \in A$ and $\mathbf{1}_A(a) = 0$ for $a \notin A$. More generally, for $f : \alpha \to G$, the function $\mathbf{1}_A f$ is equal to $f$ on $A$ and to $0$ outside $A$.

Mathlib writes `Set.indicator A f` for $\mathbf{1}_A f$. The rules $\mathbf{1}_{A \cap B} = \mathbf{1}_A \mathbf{1}_B$ and $\mathbf{1}_{\alpha \setminus A} = 1 - \mathbf{1}_A$ follow from the definition, because both sides take the same value at each point.

**Definition (Weighted sum over an intersection).** For a non-empty set $T \subseteq s$, the *intersection* of the family over $T$ is $S_T = \bigcap_{i \in T} S_i$, and the *weighted sum* over it is $\sum_{a \in S_T} f(a)$. When $\alpha$ is finite, the intersection over the empty set is defined to be all of $\alpha$.

In Mathlib, the intersection over a non-empty finset $t$ is `t.inf' h S`, where `h` is a proof that `t` is non-empty. The form `t.inf S` needs a top element of the lattice of finsets of $\alpha$. That top element is `Finset.univ`, which exists when $\alpha$ is a `Fintype`.

**Definition (Zeta function).** Let $\alpha$ be a partial order and $𝕜$ a ring. The *zeta function* of $\alpha$ is the element $\zeta$ of the incidence algebra of Section 4 of this chapter with $\zeta(a, b) = 1$ for $a \le b$ and $\zeta(a, b) = 0$ otherwise.

Convolution with $\zeta$ sums over intervals: $(f * \zeta)(a, b) = \sum_{a \le x \le b} f(a, x)$. This is why $\zeta$ is the object that inclusion and exclusion inverts.

**Definition (Möbius function of a poset).** Let $\alpha$ be a locally finite partial order, so that each interval $[a, b]$ is finite, and let $𝕜$ be a ring. The *Möbius function* of $\alpha$ is the function $\mu$ on pairs with $\mu(a, b) = 0$ unless $a \le b$, with $\mu(a, a) = 1$, and for $a < b$
$$\mu(a, b) = -\sum_{a \le x < b} \mu(a, x).$$

::: mathlib
`IncidenceAlgebra.mu` · `Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`

`IncidenceAlgebra.mu 𝕜` is an element of `IncidenceAlgebra 𝕜 α` for a preorder `α` with `[LocallyFiniteOrder α]` and decidable equality. The recursion is `IncidenceAlgebra.mu_apply`, and the case $a = b$ is `IncidenceAlgebra.mu_self`. The inverse laws `IncidenceAlgebra.mu_mul_zeta` and `IncidenceAlgebra.zeta_mul_mu` need a partial order.

<?decl IncidenceAlgebra.mu?>
:::

The recursion is a definition by induction on the size of the interval $[a, b]$: the right side uses only values $\mu(a, x)$ on smaller intervals. The motivation is the first property. For $a \le b$ the recursion says exactly
$$\sum_{a \le x \le b} \mu(a, x) = \begin{cases} 1 & a = b, \\ 0 & a < b, \end{cases}$$
that is $\mu * \zeta = 1$ in the incidence algebra. Section 4 of this chapter proves this and also $\zeta * \mu = 1$, so $\mu$ is the inverse of $\zeta$. The second property is Möbius inversion, also in Section 4: if $g(x) = \sum_{y \le x} f(y)$ for all $x$ in an order with a bottom element, then $f(x) = \sum_{y \le x} \mu(y, x)\, g(y)$. The third property is that $\mu(a, b)$ depends only on the interval $[a, b]$ as an ordered set, since the recursion uses no other points. So two isomorphic intervals have the same value of $\mu$.

### Theorems and proofs

**Lemma (Indicator of a union).** For each $a \in \alpha$,
$$\mathbf{1}_{\bigcup_{i \in s} S_i}(a) = \sum_{\emptyset \ne T \subseteq s} (-1)^{|T| + 1}\, \mathbf{1}_{S_T}(a), \qquad 1 - \mathbf{1}_{\bigcup_{i \in s} S_i}(a) = \sum_{T \subseteq s} (-1)^{|T|}\, \mathbf{1}_{S_T}(a),$$
where in the second formula $\mathbf{1}_{S_\emptyset} = 1$.

*Proof.* Fix $a$ and let $I = \{i \in s : a \in S_i\}$. Then $a \in S_T$ exactly when $T \subseteq I$. So the right side of the second formula is
$$\sum_{T \subseteq I} (-1)^{|T|} = \sum_{j = 0}^{|I|} \binom{|I|}{j} (-1)^j = (1 - 1)^{|I|},$$
by the binomial theorem of Volume 3, Chapter 6. This is $1$ if $I = \emptyset$ and $0$ if $I \ne \emptyset$. The left side is $1 - 1 = 0$ if $a$ is in some $S_i$, that is if $I \ne \emptyset$, and $1 - 0 = 1$ if $I = \emptyset$. So the two sides agree. The first formula follows from the second, when the term $T = \emptyset$, which is $1$, is moved to the left side and both sides are multiplied by $-1$. $\square$

The second formula is also the expansion of a product. Since $1 - \mathbf{1}_{\bigcup S_i} = \mathbf{1}_{\bigcap (\alpha \setminus S_i)} = \prod_{i \in s} (1 - \mathbf{1}_{S_i})$, the distributive law gives $\sum_{T \subseteq s} (-1)^{|T|} \prod_{i \in T} \mathbf{1}_{S_i}$, and $\prod_{i \in T} \mathbf{1}_{S_i} = \mathbf{1}_{S_T}$.

**Theorem (Inclusion and exclusion for a weighted union).** Let $G$ be an additive abelian group and $f : \alpha \to G$. Then
$$\sum_{a \in \bigcup_{i \in s} S_i} f(a) = \sum_{\emptyset \ne T \subseteq s} (-1)^{|T| + 1} \cdot \sum_{a \in S_T} f(a).$$

::: mathlib
`Finset.inclusion_exclusion_sum_biUnion` · `Mathlib.Combinatorics.Enumerative.InclusionExclusion`

`∑ a ∈ s.biUnion S, f a = ∑ t : s.powerset.filter (·.Nonempty), (-1) ^ (#t.1 + 1) • ∑ a ∈ t.1.inf' _ S, f a`. The outer sum runs over the subtype of non-empty subsets, because `Finset.inf'` needs the proof of non-emptiness. The pointwise identity of the lemma, for indicators of sets, is `Finset.indicator_biUnion_eq_sum_powerset`.

<?decl Finset.inclusion_exclusion_sum_biUnion?>
:::

*Proof.* Let $U = \bigcup_{i \in s} S_i$, a finite set. For each $a \in U$, the indicator $\mathbf{1}_U(a)$ is $1$, so the first formula of the lemma gives
$$f(a) = \mathbf{1}_U(a) \cdot f(a) = \sum_{\emptyset \ne T \subseteq s} (-1)^{|T| + 1}\, \mathbf{1}_{S_T}(a) \cdot f(a).$$
Sum this over $a \in U$, and exchange the two finite sums:
$$\sum_{a \in U} f(a) = \sum_{\emptyset \ne T \subseteq s} (-1)^{|T| + 1} \cdot \sum_{a \in U} \mathbf{1}_{S_T}(a)\, f(a).$$
For a non-empty $T \subseteq s$, pick $i \in T$. Then $S_T \subseteq S_i \subseteq U$, so $\sum_{a \in U} \mathbf{1}_{S_T}(a) f(a) = \sum_{a \in S_T} f(a)$. This gives the theorem. The exchange of the sums and the rule $(k \cdot \mathbf{1}) \cdot g = k \cdot g$ hold in each abelian group, so no other property of $G$ is used. $\square$

The condition $T \ne \emptyset$ is where the proof uses $S_T \subseteq U$. For $T = \emptyset$ the intersection would be all of $\alpha$, which is not a subset of $U$ and need not be finite. This is why the union form sums only over non-empty $T$.

**Theorem (Inclusion and exclusion for a weighted complement).** Let $\alpha$ be finite, $G$ an additive abelian group and $f : \alpha \to G$. Then
$$\sum_{a \in \bigcap_{i \in s} (\alpha \setminus S_i)} f(a) = \sum_{T \subseteq s} (-1)^{|T|} \cdot \sum_{a \in S_T} f(a),$$
where $S_\emptyset = \alpha$.

::: mathlib
`Finset.inclusion_exclusion_sum_inf_compl` · `Mathlib.Combinatorics.Enumerative.InclusionExclusion`

`∑ a ∈ s.inf fun i ↦ (S i)ᶜ, f a = ∑ t ∈ s.powerset, (-1) ^ #t • ∑ a ∈ t.inf S, f a`, for `[Fintype α]`. Here `Finset.inf` over the empty finset is `Finset.univ`, so the sum runs over all subsets and needs no subtype.

<?decl Finset.inclusion_exclusion_sum_inf_compl?>
:::

*Proof.* Let $U = \bigcup_{i \in s} S_i$. The set on the left is $\alpha \setminus U$, so its indicator at $a$ is $1 - \mathbf{1}_U(a)$. Multiply the second formula of the lemma by $f(a)$ and sum over all $a \in \alpha$, which is possible since $\alpha$ is finite:
$$\sum_{a \in \alpha \setminus U} f(a) = \sum_{a \in \alpha} (1 - \mathbf{1}_U(a))\, f(a) = \sum_{T \subseteq s} (-1)^{|T|} \cdot \sum_{a \in \alpha} \mathbf{1}_{S_T}(a)\, f(a).$$
The inner sum on the right is $\sum_{a \in S_T} f(a)$, for each $T$, including $T = \emptyset$ with $S_\emptyset = \alpha$. $\square$

The two theorems are equivalent when $\alpha$ is finite. The sum over $\alpha \setminus U$ is the sum over $\alpha$ minus the sum over $U$, and the term $T = \emptyset$ of the complement form is the sum over $\alpha$.

**Corollary (The count forms).** With $f = 1$ and $G = \mathbb{Z}$, the two theorems are the two formulas of the theorem of inclusion and exclusion in Section 3 of this chapter.

*Proof.* For $f = 1$, the sum $\sum_{a \in A} 1$ is $|A|$, for each finite set $A$. $\square$

**Lemma (Derangements depend only on the size).** Let $\alpha$ and $\beta$ be finite sets with $|\alpha| = |\beta|$. Then $\alpha$ and $\beta$ have the same number of derangements, the permutations without a fixed point.

*Proof.* Choose a bijection $e : \alpha \to \beta$. For a permutation $\sigma$ of $\alpha$, the permutation $e \sigma e^{-1}$ of $\beta$ fixes $y$ exactly when $\sigma$ fixes $e^{-1}(y)$. So conjugation by $e$ sends derangements to derangements, and conjugation by $e^{-1}$ is its inverse. A bijection between the two finite sets of derangements gives equal sizes. $\square$

Section 3 of this chapter uses the lemma to reduce the count of derangements of any finite set to the count for $\{0, \ldots, n - 1\}$. The complement form also shows the lemma: with $S_i$ the permutations that fix $i$, the number of derangements of a set with $n$ elements is $\sum_{k = 0}^{n} (-1)^k \binom{n}{k} (n - k)!$, a number that depends only on $n$.

**Corollary (The totient formula of Euler).** Let $n \ge 1$ and let $p_1, \ldots, p_r$ be the distinct primes that divide $n$. The number $\phi(n)$ of $a \in \{1, \ldots, n\}$ with $\operatorname{gcd}(a, n) = 1$ is
$$\phi(n) = n \prod_{i = 1}^{r} \Bigl(1 - \frac{1}{p_i}\Bigr).$$

In Mathlib, `Nat.totient n` counts the `a < n` with `n.Coprime a` (`Nat.totient_eq_card_coprime`), and the formula of the corollary, without division, is `Nat.totient_mul_prod_primeFactors`.

*Proof.* Let $\alpha = \{1, \ldots, n\}$ and $S_i = \{a \in \alpha : p_i \text{ divides } a\}$. An integer $a$ is prime to $n$ exactly when no $p_i$ divides $a$, so $\phi(n)$ is the number of elements of $\bigcap_i (\alpha \setminus S_i)$. For $T \subseteq \{1, \ldots, r\}$, distinct primes divide $a$ exactly when their product $d_T = \prod_{i \in T} p_i$ divides $a$. This is a well-known result of elementary number theory, a consequence of unique factorization. Since $d_T \text{ divides } n$, the set $S_T$ has $n / d_T$ elements. The complement form with $f = 1$ gives
$$\phi(n) = \sum_{T} (-1)^{|T|} \frac{n}{d_T} = n \sum_{T} \prod_{i \in T} \Bigl(-\frac{1}{p_i}\Bigr) = n \prod_{i = 1}^{r} \Bigl(1 - \frac{1}{p_i}\Bigr),$$
where the last step is the distributive law. $\square$

### Examples

**Example (A sum over a union).** In $\alpha = \mathbb{N}$, let $S_1 = \{1, 2, 3\}$, $S_2 = \{2, 3, 4\}$, $S_3 = \{3, 5\}$ and $f(a) = a$, with $G = \mathbb{Z}$. The union is $\{1, 2, 3, 4, 5\}$ with sum $15$. The single sums are $6$, $9$ and $8$, with total $23$. The pairwise intersections are $\{2, 3\}$, $\{3\}$ and $\{3\}$, with sums $5$, $3$ and $3$ and total $11$. The triple intersection is $\{3\}$, with sum $3$. The theorem gives $23 - 11 + 3 = 15$. The plain count gives $3 + 3 + 2 - (2 + 1 + 1) + 1 = 5$, the number of elements of the union.

**Example (The sum of the integers prime to $30$).** Let $\alpha = \{1, \ldots, 30\}$, $f(a) = a$, and let $S_2$, $S_3$, $S_5$ be the multiples of $2$, $3$ and $5$ in $\alpha$. For a divisor $d$ of $30$, the multiples of $d$ in $\alpha$ are $d, 2d, \ldots, (30/d) d$, with sum $d \cdot m(m + 1)/2$ for $m = 30/d$. These sums are $465$ for $d = 1$, $240$, $165$, $105$ for $d = 2, 3, 5$, $90$, $60$, $45$ for $d = 6, 10, 15$, and $30$ for $d = 30$. The complement form gives
$$465 - (240 + 165 + 105) + (90 + 60 + 45) - 30 = 120.$$
The integers prime to $30$ in $\alpha$ are $1, 7, 11, 13, 17, 19, 23, 29$, with sum $120$. There are $\phi(30) = 30 \cdot \frac{1}{2} \cdot \frac{2}{3} \cdot \frac{4}{5} = 8$ of them, as the totient formula says.

**Example (A weight in a polynomial ring).** Take $G = \mathbb{Z}[X]$, $\alpha = \{1, \ldots, 6\}$, $f(a) = X^a$, and $S_2$, $S_3$ the multiples of $2$ and $3$. The complement form gives the generating polynomial of the integers in $\alpha$ prime to $6$:
$$(X + X^2 + \cdots + X^6) - (X^2 + X^4 + X^6) - (X^3 + X^6) + X^6 = X + X^5.$$
One weight function records the whole set, not only its size. With $X = 1$ the polynomial gives the count $\phi(6) = 2$.

**Example (A probability).** Let $\alpha$ be the set of the $36$ outcomes of two fair dice, with $f(a) = 1/36$ in $G = \mathbb{Q}$. Let $S_1$ be the outcomes where the first die shows $6$, and $S_2$ the outcomes where the second die shows $6$. The probability of at least one six is
$$\frac{6}{36} + \frac{6}{36} - \frac{1}{36} = \frac{11}{36}.$$
For a weight that is not uniform the same computation holds, with the sums of the weights in place of the counts.

**Counterexample (The empty intersection in an infinite type).** Let $\alpha = \mathbb{N}$, $s = \{1\}$ and $S_1 = \{0\}$. The complement $\mathbb{N} \setminus \{0\}$ is infinite, so its weighted sum is not a finite sum, and the intersection over $T = \emptyset$ would be all of $\mathbb{N}$. So the complement form needs a finite $\alpha$, and the union form excludes $T = \emptyset$. This is the hypothesis `[Fintype α]` of `Finset.inclusion_exclusion_sum_inf_compl`, which the union form does not have.

**Example (The Möbius function of the divisors of $12$).** Order the divisors $1, 2, 3, 4, 6, 12$ of $12$ by divisibility. The recursion gives $\mu(1, 1) = 1$, then $\mu(1, 2) = \mu(1, 3) = -1$. Next $\mu(1, 4) = -(\mu(1, 1) + \mu(1, 2)) = 0$ and $\mu(1, 6) = -(1 - 1 - 1) = 1$. Last, $\mu(1, 12) = -(1 - 1 - 1 + 0 + 1) = 0$. These are the values of the Möbius function of number theory at $1, 2, 3, 4, 6, 12$, which is `ArithmeticFunction.moebius`. The interval $[d, n]$ of the divisor order is isomorphic to $[1, n/d]$, so $\mu(d, n)$ is the classical value at $n / d$.

**Example (The Möbius function of the subsets of a set).** Order the subsets of $\{1, 2, 3\}$ by inclusion. Then $\mu(\emptyset, \{1\}) = -1$, $\mu(\emptyset, \{1, 2\}) = -(1 - 1 - 1) = 1$ and $\mu(\emptyset, \{1, 2, 3\}) = -(1 - 3 + 3) = -1$. So $\mu(\emptyset, t) = (-1)^{|t|}$ in these cases, and Section 4 derives $\mu(s, t) = (-1)^{|t \setminus s|}$ for all $s \subseteq t$ from `IncidenceAlgebra.mu_prod_mu`. With this value, Möbius inversion on the subsets of $s$ is the complement form of inclusion and exclusion with $f = 1$: put $g(T) = |S_T|$, the number of points that lie in all $S_i$ for $i \in T$.

### The library around it

The module `Mathlib.Combinatorics.Enumerative.InclusionExclusion` has the weighted forms `Finset.inclusion_exclusion_sum_biUnion` and `Finset.inclusion_exclusion_sum_inf_compl`, the count forms `Finset.inclusion_exclusion_card_biUnion` and `Finset.inclusion_exclusion_card_inf_compl` of Section 3, and the pointwise identity `Finset.indicator_biUnion_eq_sum_powerset`. The library proves the weighted forms from the pointwise identity, as above, and the count forms from the weighted forms with $f = 1$.

The expansion of a product over a finset is `Finset.prod_add`, which writes $\prod_{i \in s} (f(i) + g(i))$ as a sum over the subsets of $s$. It is the general form of the remark after the lemma. Inclusion and exclusion also has forms for measures and integrals, in the measure theory part of the library, with the same alternating sum over non-empty subsets.

- `IncidenceAlgebra.zeta`: the element of `IncidenceAlgebra 𝕜 α` with the value `if a ≤ b then 1 else 0`, by `IncidenceAlgebra.zeta_apply`.
- `card_derangements_invariant`: if `Fintype.card α = Fintype.card β`, then `Fintype.card (derangements α) = Fintype.card (derangements β)`. The proof uses `Fintype.equivOfCardEq` and `Equiv.derangementsCongr`.

### Exercises

1. (A) Use `Finset.inclusion_exclusion_sum_biUnion` with $f(a) = a$ to compute the sum of the integers in $\{1, \ldots, 100\}$ that are divisible by $3$ or $7$.
2. (A) Use the complement form to show that the sum of the integers $a \in \{1, \ldots, n\}$ with $\operatorname{gcd}(a, n) = 1$ is $n \phi(n) / 2$ for $n = 12$, and check the answer by a list.
3. (B) Show that for $n \ge 2$ the sum of the integers $a \in \{1, \ldots, n\}$ prime to $n$ is $n \phi(n)/2$. Hint: the map $a \mapsto n - a$ preserves this set when $n \ge 2$.
4. (B) Let $\alpha$ be finite and $G$ an abelian group. Derive the complement form from the union form, with the sum over $\alpha$ split into the sums over $U$ and over $\alpha \setminus U$.
5. (B) Prove the Bonferroni inequality $\sum_{a \in \bigcup_i S_i} f(a) \le \sum_{i \in s} \sum_{a \in S_i} f(a)$ for $f : \alpha \to \mathbb{N}$, and show by an example that the truncation of the alternating sum after the pairs gives a lower bound.
6. (C) Let $\alpha$ be finite and $k \ge 0$. Show that the number of $a \in \alpha$ that lie in exactly $k$ of the sets $S_i$ is $\sum_{T \subseteq s,\ |T| \ge k} (-1)^{|T| - k} \binom{|T|}{k} |S_T|$. Hint: for a point in exactly $m$ of the sets, compute $\sum_{j = k}^{m} (-1)^{j - k} \binom{m}{j} \binom{j}{k}$.
7. (B) Compute the Möbius function $\mu(0, n)$ of the chain $0 < 1 < 2 < \cdots$ from the recursion of `IncidenceAlgebra.mu`. Then compute $\mu(1, 30)$ in the divisors of $30$, ordered by divisibility, and compare it with the value of the classical Möbius function at $30$.

### Notes and history

The principle of inclusion and exclusion is classical, and the forms with weights appear in the treatment of sieves in number theory, where the weight is a density or a probability. Stanley, *Enumerative Combinatorics*, Volume 1, states it for functions on a Boolean algebra and then for a general finite poset, where it becomes Möbius inversion. Section 4 of this chapter defines the incidence algebra in which that general form lives.

### Reference

<?reference?>
