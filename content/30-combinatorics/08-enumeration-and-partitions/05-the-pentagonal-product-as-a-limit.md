---
title: The pentagonal product as a limit
kind: theory
modules:
  - Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
  - Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
explains:
  E3: [PowerSeries.WithPiTopology.hasProd_one_sub_X_pow, hasProd_eulerFunction]
  E2: [eulerFunction, eulerFunction_def, eulerFunction_eq_tprod, eulerFunction_eq_tsum_pentagonal, hasSum_eulerFunction_pentagonal, eulerFunction_eq_tsum_pentagonal_pair, PowerSeries.WithPiTopology.hasSum_pentagonalSeries, PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq]
  E1: auto
lower:
  eulerFunction: "the definition of the value of the pentagonal series at a point, the subject of hasProd_eulerFunction"
  eulerFunction_eq_tprod: "the form of hasProd_eulerFunction with tprod, from the uniqueness of limits in a normed ring"
  eulerFunction_eq_tsum_pentagonal: "the form of the definition with a sum over the integers, a change of index by the injective map pentagonal"
  PowerSeries.WithPiTopology.hasSum_pentagonalSeries: "the pentagonal series as the sum of its terms, a short consequence of the injectivity of pentagonal"
  PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq: "the step of the proof of hasProd_one_sub_X_pow in the language of filters, the lemma on the coefficients of the finite products"
families: []
requires: [V03.C03, V03.C06, V09.C07, V14.C05, V14.C07, V15.C05, V16.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The pentagonal product as a limit

### Overview

Section 2 of this chapter proves the pentagonal number theorem of Euler,
$$\prod_{n \ge 1} (1 - X^n) = \sum_{k \in \mathbb{Z}} (-1)^k X^{\omega(k)}, \qquad \omega(k) = \frac{k(3k - 1)}{2},$$
by the involution of Franklin on the partitions into distinct parts. That proof computes the coefficient of $X^n$ in a finite product. This section says in what sense the infinite product is a limit of the finite products, in the two settings of Mathlib.

The first setting is formal. The ring of power series $R[[X]]$ carries the topology of coefficientwise convergence, and the infinite product is the limit of the finite products $\prod_{i \in s} (1 - X^{i+1})$ over the finite sets $s \subseteq \mathbb{N}$. The theorem here is that these products converge to the pentagonal series, for each commutative ring $R$ with any topology. The reason is that each coefficient of the finite products is eventually constant.

The second setting is analytic. For $x$ in a complete normed commutative ring with $\|x\| < 1$, for example $x \in \mathbb{C}$ with $|x| < 1$, the numbers $\prod_{i \in s} (1 - x^{i+1})$ converge to the value of the pentagonal series at $x$. The coefficients no longer settle down, and the proof needs a bound on the tails by the number of partitions into distinct parts.

Throughout, write $c_n$ for the coefficient of $X^n$ in the pentagonal series: $c_n = (-1)^k$ when $n = \omega(k)$ for some $k \in \mathbb{Z}$, and $c_n = 0$ otherwise. By Section 2, $\omega$ is injective, so $c_n$ is well defined, and $c_n \in \{-1, 0, 1\}$. Write $q(n)$ for the number of partitions of $n$ into distinct parts, and for a finite set $s \subseteq \mathbb{N}$ let
$$P_s = \prod_{i \in s} (1 - X^{i+1}) \in \mathbb{Z}[X].$$

### Definitions

**Definition (Unconditional product).** Let $M$ be a commutative topological monoid and $g : \mathbb{N} \to M$. The product of $g$ is $a$, written $\prod_n g(n) = a$ in the sense of unconditional convergence, when for each neighbourhood $U$ of $a$ there is a finite set $s_0 \subseteq \mathbb{N}$ such that $\prod_{i \in s} g(i) \in U$ for each finite $s \supseteq s_0$.

This is the notion of Volume 14, Chapter 7, and Mathlib writes it `HasProd g a`. The finite sets $s$ are not intervals: the condition is about all finite sets that contain $s_0$. In a Hausdorff space the limit is unique, and `∏'` picks it. The definition does not need the Hausdorff property, and the first theorem below holds without it.

### Theorems and proofs

**Lemma (Coefficients of the finite products).** Let $s \subseteq \mathbb{N}$ be finite and $m \ge 0$. The coefficient $a_m(s)$ of $X^m$ in $P_s$ is
$$a_m(s) = \sum_{D} (-1)^{|D|},$$
where $D$ runs over the subsets of $\{i + 1 : i \in s\}$ with sum $m$. In particular $|a_m(s)| \le q(m)$. If $s \supseteq \{0, 1, \dots, n - 1\}$ and $m \le n$, then $a_m(s) = c_m$.

*Proof.* Expand the product by the distributive law. Each choice of the term $-X^{i+1}$ from the factors with $i$ in a subset $s' \subseteq s$, and of the term $1$ from the other factors, gives the monomial $(-1)^{|s'|} X^{\sum_{i \in s'} (i + 1)}$. The sets $D = \{i + 1 : i \in s'\}$ are the sets of distinct positive integers, so the coefficient of $X^m$ is the sum of $(-1)^{|D|}$ over the $D$ with sum $m$. Each such $D$ is a partition of $m$ into distinct parts, and distinct sets $D$ give distinct partitions, so $|a_m(s)| \le q(m)$.

Let $s \supseteq \{0, \dots, n - 1\}$ and $m \le n$. A set $D$ of positive integers with sum $m$ has its elements in $\{1, \dots, m\} \subseteq \{1, \dots, n\}$, and each of these numbers is $i + 1$ for some $i \in s$. So the sets $D$ of the sum are exactly all the partitions of $m$ into distinct parts. Thus $a_m(s) = e(m) - o(m)$, where $e(m)$ and $o(m)$ count the distinct partitions of $m$ with an even and an odd number of parts. The proof of the theorem of Euler in Section 2 of this chapter shows, by the involution of Franklin, that $e(m) - o(m) = c_m$. $\square$

**Theorem (The pentagonal product in $R[[X]]$).** Let $R$ be a commutative ring with any topology, and give $R[[X]]$ the topology of coefficientwise convergence. Then
$$\prod_{n \ge 0} (1 - X^{n+1}) = \sum_{n \ge 0} c_n X^n$$
as an unconditional product: the finite products $P_s$ converge to the pentagonal series.

::: mathlib
`PowerSeries.WithPiTopology.hasProd_one_sub_X_pow` · `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`

`hasProd_one_sub_X_pow (R) [CommRing R] [TopologicalSpace R] : HasProd (fun n ↦ 1 - X ^ (n + 1)) (pentagonalSeries R)`, in the scoped topology `PowerSeries.WithPiTopology`. It has no Hausdorff hypothesis. The form with `∏'`, `PowerSeries.WithPiTopology.tprod_one_sub_X_pow` of Section 2, adds `[T2Space R]`, which makes the limit unique.

<?decl PowerSeries.WithPiTopology.hasProd_one_sub_X_pow?>
:::

*Proof.* In the topology of coefficientwise convergence, a family of power series converges to $F$ exactly when, for each $n$, the coefficients of $X^n$ converge to the coefficient of $X^n$ in $F$. This is the definition of the product topology on $R^{\mathbb{N}}$, and Mathlib states it as `PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto`.

Fix $n$, and let $s_0 = \{0, 1, \dots, n - 1\}$. For each finite $s \supseteq s_0$, the lemma gives that the coefficient of $X^n$ in $P_s$ is $c_n$, read in $R$ by the map $\mathbb{Z} \to R$. So the coefficients of $X^n$ are equal to $c_n$ for all $s \supseteq s_0$. A family that is eventually equal to a point converges to that point in each topology, because each neighbourhood of the point contains the point. Thus the coefficients of $X^n$ converge to $c_n$, for each $n$, and the finite products converge to $\sum_n c_n X^n$. $\square$

**Theorem (The pentagonal product at a point).** Let $R$ be a complete normed commutative ring with $\|1\| = 1$, and let $x \in R$ with $\|x\| < 1$. The series $E(x) = \sum_{n \ge 0} c_n x^n$ converges, and
$$\prod_{n \ge 0} (1 - x^{n+1}) = E(x)$$
as an unconditional product.

::: mathlib
`hasProd_eulerFunction` · `Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction`

`hasProd_eulerFunction (hx : ‖x‖ < 1) : HasProd (fun n ↦ 1 - x ^ (n + 1)) (eulerFunction x)`, for `[NormedCommRing R] [NormOneClass R] [CompleteSpace R]`. The value `eulerFunction x` is defined as `∑' n, coeff n (pentagonalSeries R) * x ^ n` (`eulerFunction_def`). The form with `∏'` is `eulerFunction_eq_tprod`.

<?decl hasProd_eulerFunction?>
:::

*Proof.* Let $r = \|x\| < 1$. The norm is submultiplicative and $\|1\| = 1$, so $\|x^m\| \le r^m$ for all $m \ge 0$. For an integer $a$, $\|a\, y\| \le |a|\,\|y\|$ by the triangle inequality.

Step 1: the series converges. Since $|c_n| \le 1$, $\|c_n x^n\| \le r^n$, and $\sum r^n$ converges. In a complete normed group an absolutely convergent series converges, by Volume 14, Chapter 5. So $E(x)$ is defined.

Step 2: the series $\sum_m q(m) r^m$ converges. Its terms are non-negative. For each $M$, expand $\prod_{j = 1}^{M} (1 + r^j)$ by the distributive law: it is the sum of $r^{\sum D}$ over all sets $D \subseteq \{1, \dots, M\}$. Each partition of an $m \le M$ into distinct parts is such a set $D$. So
$$\sum_{m = 0}^{M} q(m) r^m \le \prod_{j = 1}^{M} (1 + r^j) \le \prod_{j = 1}^{M} e^{r^j} = e^{\sum_{j = 1}^{M} r^j} \le e^{r/(1 - r)},$$
with the inequality $1 + t \le e^t$ of Volume 15, Chapter 5. The partial sums are bounded, so the series converges. Let $T_N = \sum_{m > N} q(m) r^m$. Then $T_N \to 0$ as $N \to \infty$.

Step 3: the comparison. Let $N \ge 0$, and let $s \supseteq \{0, \dots, N - 1\}$ be finite. Evaluate the polynomial $P_s$ at $x$. By the lemma, $P_s(x) = \sum_m a_m(s) x^m$ with $a_m(s) = c_m$ for $m \le N$. So
$$P_s(x) - E(x) = \sum_{m > N} a_m(s)\, x^m - \sum_{m > N} c_m x^m,$$
and, with $|a_m(s)| \le q(m)$, $|c_m| \le 1 \le q(m)$,
$$\|P_s(x) - E(x)\| \le \sum_{m > N} q(m) r^m + \sum_{m > N} q(m) r^m = 2T_N.$$
Let $\varepsilon > 0$. Choose $N$ with $2T_N < \varepsilon$, and let $s_0 = \{0, \dots, N - 1\}$. Then $\|P_s(x) - E(x)\| < \varepsilon$ for each finite $s \supseteq s_0$. This is the unconditional convergence of the product to $E(x)$. $\square$

The proof shows the difference between the two settings. In $R[[X]]$ the coefficient of $X^m$ is exactly $c_m$ as soon as the first $m$ factors are present. At a point, the high coefficients of $P_s$ are not $c_m$, and the proof bounds their contribution by the convergent series $\sum q(m) r^m$.

#### The supporting results

The two theorems above need some smaller results. Mathlib states each of them, and the next statements give them with short proofs. The first one is the step of the formal proof in the language of filters. The others give the pentagonal series and its value at a point in the other forms that a user meets.

**Lemma (Eventual equality of coefficients).** Let $R$ be a commutative ring and $n \ge 0$. For all finite sets $s \subseteq \mathbb{N}$ that are large enough, the coefficient of $X^n$ in $\prod_{i \in s} (1 - X^{i+1}) \in R[[X]]$ is $c_n$.

*Proof.* "Large enough" means: for all $s$ in a set of the filter `Filter.atTop` on the finite sets, ordered by inclusion. The sets $s \supseteq \{0, \dots, n - 1\}$ form such a set, by `Filter.eventually_atTop`. For each of them the lemma on the coefficients of the finite products gives the coefficient $c_n$ in $\mathbb{Z}$, and the ring map $\mathbb{Z} \to R$ sends it to $c_n$ in $R$. $\square$

**Proposition (The pentagonal series as a sum).** Let $R$ be a commutative ring with any topology, and give $R[[X]]$ the topology of coefficientwise convergence. Then $\sum_{k \in \mathbb{Z}} (-1)^k X^{\omega(k)}$ converges unconditionally to the pentagonal series.

*Proof.* Fix $n$. Since $\omega$ is injective, at most one $k$ has $\omega(k) = n$. Let $t_0 = \{k\}$ if this $k$ exists, and $t_0 = \emptyset$ if not. For each finite $t \supseteq t_0$, the coefficient of $X^n$ in $\sum_{k \in t} (-1)^k X^{\omega(k)}$ is $c_n$. So each coefficient is eventually constant, and the argument of the formal theorem gives the convergence. $\square$

**Definition (Euler function).** Let $R$ be a normed commutative ring. The *Euler function* is the map $E : R \to R$ with $E(x) = \sum_{n \ge 0} c_n x^n$, the value of the pentagonal series at $x$. Here the sum is the `∑'` of Mathlib: it is $0$ when the series does not converge.

So $E$ is defined at each point, but it is the value of the series only where the series converges, for example for $\|x\| < 1$ in a complete ring.

**Corollary (The product form).** Let $R$ be a complete normed commutative ring with $\|1\| = 1$, and let $\|x\| < 1$. Then $E(x) = \prod'_{n \ge 0} (1 - x^{n+1})$, where $\prod'$ is the product of Mathlib.

*Proof.* A normed ring is a metric space, so it is Hausdorff, and an unconditional product has at most one limit. The theorem at a point gives the limit $E(x)$, so `HasProd.tprod_eq` gives $\prod' = E(x)$. $\square$

**Proposition (The sum over the integers).** Let $R$ be a normed commutative ring and $x \in R$. Then $E(x) = \sum'_{k \in \mathbb{Z}} (-1)^k x^{\omega(k)}$.

*Proof.* The map $\omega : \mathbb{Z} \to \mathbb{N}$ is injective, and $c_n x^n = 0$ when $n$ is not in the image of $\omega$. So `Function.Injective.tsum_eq` changes the sum over $n \in \mathbb{N}$ into the sum over $k \in \mathbb{Z}$ of $c_{\omega(k)} x^{\omega(k)} = (-1)^k x^{\omega(k)}$. The change of index keeps the summability in the two directions, so the equality also holds when the two sums are $0$. $\square$

The equality has no hypothesis on $x$. For $\|x\| \ge 1$ both sides can be $0$ by the convention of `∑'`, and then the statement gives no information.

### Examples

**Example (The first finite products).** For $s = \{0, 1, 2\}$,
$$P_s = (1 - X)(1 - X^2)(1 - X^3) = 1 - X - X^2 + X^4 + X^5 - X^6.$$
The pentagonal series starts $1 - X - X^2 + X^5 + X^7 - \cdots$. The coefficients of $X^0$ to $X^3$ agree, as the lemma says for $n = 3$. The coefficient of $X^4$ does not agree yet. With the next factor,
$$P_{\{0, 1, 2, 3\}} = 1 - X - X^2 + 2X^5 - X^8 - X^9 + X^{10},$$
where the coefficient of $X^4$ is now $1 - 1 = 0 = c_4$, and the coefficient of $X^5$ is $2$. It becomes $c_5 = 1$ when the factor $1 - X^5$ is added. This is the eventual constancy of the proof in $R[[X]]$: the coefficient of $X^n$ is fixed once the factors up to $1 - X^n$ are present.

**Example (The value at $x = 1/2$).** In $\mathbb{R}$, $x = 1/2$ has $|x| < 1$. The series gives
$$E(1/2) = 1 - \frac{1}{2} - \frac{1}{4} + \frac{1}{2^5} + \frac{1}{2^7} - \frac{1}{2^{12}} - \frac{1}{2^{15}} + \cdots.$$
The partial sums are $0.25$, $0.28125$, $0.2890625$, $0.28881836$, $0.28878784$, and the next terms change the sixth decimal only. So $\prod_{n \ge 1} (1 - 2^{-n}) = 0.288788\ldots$. The series converges much faster than the product: the term $-2^{-15}$ comes from $k = -3$, while the product needs about $20$ factors for the same accuracy.

**Counterexample (A point outside the disc).** Let $x = 2$ in $\mathbb{R}$. For $s \supseteq \{0, \dots, N - 1\}$, every factor $1 - 2^{i+1}$ has absolute value at least $1$, so $|P_s(2)| \ge \prod_{j = 1}^{N} (2^j - 1) \ge 2^{N - 1}$. So the finite products are not bounded on any set of the form $\{s : s \supseteq s_0\}$, and they have no limit. The series $\sum c_n 2^n$ has terms of absolute value $2^{\omega(k)}$ infinitely often, so it diverges too. The hypothesis $\|x\| < 1$ is needed.

### The library around it

The module `Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries` defines `PowerSeries.pentagonalSeries R` and proves `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow` and `PowerSeries.WithPiTopology.tprod_one_sub_X_pow`. The topology of coefficientwise convergence is a scoped instance in the namespace `PowerSeries.WithPiTopology`, and `PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto` describes its convergent families.

The module `Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction` defines `eulerFunction` on a normed commutative ring. It proves `hasProd_eulerFunction` and `eulerFunction_eq_tprod` for the product, and `eulerFunction_eq_tsum_pentagonal` and `hasSum_eulerFunction_pentagonal` for the sum over $k \in \mathbb{Z}$ of $(-1)^k x^{\omega(k)}$. The form `eulerFunction_eq_tsum_pentagonal_pair` groups the terms of $-k$ and $k + 1$ in a sum over $\mathbb{N}$.

- `eulerFunction`: the Euler function $E$ on a normed commutative ring, defined with `∑'`.
- `eulerFunction_eq_tprod`: the corollary on the product form, for `‖x‖ < 1` in a complete ring.
- `eulerFunction_eq_tsum_pentagonal`: the proposition on the sum over the integers, with no hypothesis on `x`.
- `PowerSeries.WithPiTopology.hasSum_pentagonalSeries`: the pentagonal series as the sum of the terms $(-1)^k X^{\omega(k)}$ over $k \in \mathbb{Z}$.
- `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq`: the lemma on the eventual equality of coefficients, with `Filter.atTop`.

### Exercises

1. (A) Compute $P_{\{0, 1, 2, 3, 4\}} = \prod_{j = 1}^{5} (1 - X^j)$ up to the term $X^7$, and check that its coefficients of $X^0$ to $X^5$ are $c_0, \dots, c_5$.
2. (A) Show that $\sum_{m \ge 0} q(m) r^m = \prod_{j \ge 1} (1 + r^j)$ for $0 \le r < 1$, where both sides are limits of their partial sums and products.
3. (B) Let $R = \mathbb{Z}$ with the indiscrete topology, where the only open sets are $\emptyset$ and $\mathbb{Z}$. Show that the finite products $P_s$ converge to every power series, and explain why the theorem with `∏'` needs the Hausdorff property.
4. (B) Let $x \in \mathbb{C}$ with $|x| < 1$. Show that $\prod_{n \ge 1} (1 - x^n) \ne 0$. Hint: use $|\log(1 - t)| \le 2|t|$ for $|t| \le 1/2$ and the convergence of $\sum |x|^n$.
5. (B) Give an explicit $N$ such that $|P_{\{0, \dots, N - 1\}}(x) - E(x)| < 10^{-6}$ for all real $x$ with $|x| \le 1/4$. Hint: bound $q(m)$ by $2^{m}$, the number of subsets of $\{1, \dots, m\}$, and sum a geometric series.
6. (C) Use the theorem at a point and the product formula for $\sum_n p(n) x^n$ to show that $\sum_n p(n) x^n \cdot E(x) = 1$ for real $0 \le x < 1$, where $p(n)$ is the number of partitions of $n$.

### Notes and history

The pentagonal number theorem carries the name of Euler, and the textbook of Andrews, *The Theory of Partitions*, proves it with the involution of Franklin and with the triple product identity of Jacobi. The function $\prod_{n \ge 1} (1 - x^n)$ is often called the Euler function. With $x = e^{2\pi i \tau}$ and a factor $x^{1/24}$, it becomes the Dedekind eta function of the theory of modular forms.

### Reference

<?reference?>
