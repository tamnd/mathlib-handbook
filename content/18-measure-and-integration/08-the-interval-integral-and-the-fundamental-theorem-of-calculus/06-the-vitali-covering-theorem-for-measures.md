---
title: The Vitali covering theorem for measures
kind: theory
modules:
  - Mathlib.MeasureTheory.Covering.Vitali
  - Mathlib.MeasureTheory.Covering.Differentiation
  - Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
explains:
  E3: [Vitali.exists_disjoint_covering_ae, VitaliFamily.ae_tendsto_lintegral_div, IntervalIntegrable.ae_hasDerivAt_integral]
  E2: []
  E1: auto
families: []
requires: [V13, V18.C02, V18.C03, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Vitali covering theorem for measures

### Overview

Section 2 of this chapter proves the finite covering lemma of Vitali for balls in $\mathbb{R}^n$ and uses it for the maximal inequality. Mathlib uses a stronger statement: from a fine cover of a set by closed sets of controlled shape, a countable disjoint subfamily covers almost all of the set. This section proves that theorem for a locally finite measure on a separable metric space. The sets of such a cover form a Vitali family, and the differentiation theorem along a Vitali family then gives the convergence of the averages of a nonnegative function and the derivative almost everywhere of an integral over an interval.

Throughout, $X$ is a metric space with a countable base of its topology, and $\mu$ is a Borel measure on $X$ that is locally finite: each point has a neighbourhood of finite measure. The closed ball is $B(x, r)$.

### Definitions

**Definition (Fine cover with a doubling bound).** Let $s \subseteq X$ and let $(B_a)_{a \in t}$ be closed sets with nonempty interior, each with a center $c_a$ and a radius $r_a$ such that $B_a \subseteq B(c_a, r_a)$. The family is a *fine cover* of $s$ if for each $x \in s$ and $\varepsilon > 0$ there is $a$ with $c_a = x$ and $r_a \le \varepsilon$. It has the *doubling bound* $C$ if $\mu(B(c_a, 3 r_a)) \le C \mu(B_a)$ for every $a$.

**Definition (Vitali family).** A *Vitali family* for $\mu$ gives to each $x \in X$ a set $\mathcal{V}(x)$ of measurable sets with nonempty interior, such that $\mathcal{V}(x)$ contains subsets of $B(x, \varepsilon)$ for every $\varepsilon > 0$, and such that the covering property holds: for each $s \subseteq X$ and each choice of $\mathcal{F}(x) \subseteq \mathcal{V}(x)$ with subsets of every $B(x, \varepsilon)$ for $x \in s$, a disjoint family of pairs $(x, a)$ with $x \in s$ and $a \in \mathcal{F}(x)$ covers almost all of $s$. A function $\Phi$ on sets *tends to $L$ along $\mathcal{V}$ at $x$* if for each neighbourhood $W$ of $L$ there is $\varepsilon > 0$ with $\Phi(a) \in W$ for all $a \in \mathcal{V}(x)$ with $a \subseteq B(x, \varepsilon)$.

A fine cover has sets of every small size at each point of $s$, so it describes the limit $r \to 0$. The doubling bound prevents the sets from being too thin, compared with their enlarged balls. Without it, the theorem fails, as the counterexample below shows. A Vitali family is the abstract form of the conclusion. The closed balls in $\mathbb{R}^n$ form one for Lebesgue measure, by the theorem below, and the limit along the family is then the limit $r \to 0$ of Section 2.

First properties.

- A subfamily of a fine cover that still has sets of every small size at each point is a fine cover. For example, the sets with $r_a \le \rho(c_a)$, for a positive function $\rho$, form one.
- Disjoint sets with nonempty interior in $X$ form a countable family. Each contains a set of a countable base, and these sets are distinct.

### Theorems and proofs

**Lemma 1 (Selection).** Let $(B_a)_{a \in t}$ be nonempty sets with numbers $0 \le r_a \le 1$. There is a disjoint subfamily $u \subseteq t$ such that each $B_a$ meets some $B_b$ with $b \in u$ and $r_a \le 2 r_b$.

*Proof.* A disjoint subfamily of a given family is *maximal* if no other set of the family is disjoint from all of its sets. Maximal disjoint subfamilies exist by the lemma of Zorn, since the union of a chain of disjoint subfamilies is disjoint. For $k \ge 0$, let $t_k$ be the set of $a$ with $2^{-k-1} < r_a \le 2^{-k}$. Choose $u_0$ maximal disjoint in $t_0$. When $u_0, \dots, u_{k-1}$ are chosen, choose $u_k$ maximal disjoint among the $a \in t_k$ whose set misses all sets of $u_0, \dots, u_{k-1}$. Last, choose $u_\infty$ maximal disjoint among the $a$ with $r_a = 0$ whose set misses all sets of all $u_k$. Let $u$ be the union of all these families. It is disjoint.

Let $a \in t_k$. If $B_a$ meets a set $B_b$ with $b \in u_j$ and $j < k$, then $r_b > 2^{-j-1} \ge 2^{-k} \ge r_a$. Otherwise $a$ is a candidate at step $k$, and by maximality $B_a$ meets some $B_b$ with $b \in u_k$, so $r_b > 2^{-k-1} \ge r_a / 2$. If $r_a = 0$, then $B_a$ meets a chosen set by maximality, and $r_a \le 2 r_b$ holds for all $b$. $\square$

**Theorem 2 (Vitali covering theorem for measures).** Let $(B_a)_{a \in t}$ be a fine cover of $s \subseteq X$ with a doubling bound $C$. There is a countable disjoint subfamily $u \subseteq t$ with
$$\mu\Big(s \setminus \bigcup_{b \in u} B_b\Big) = 0.$$

*Proof.* Step 1: the subfamily. Since $\mu$ is locally finite, each $x$ has a radius $\rho(x) \in (0, 1]$ with $\mu(B(x, 20 \rho(x))) < \infty$. Let $t'$ be the set of $a \in t$ with $r_a \le \rho(c_a)$. It is still a fine cover of $s$. Lemma 1 for $t'$ gives a disjoint $u \subseteq t'$ such that each $B_a$ with $a \in t'$ meets some $B_b$ with $b \in u$ and $r_a \le 2 r_b$. The family $u$ is countable by the first properties. Let $N = s \setminus \bigcup_{b \in u} B_b$.

Step 2: localization. The open balls $U_x$ with center $x$ and radius $\rho(x)$ cover $X$, and $X$ has a countable base, so countably many of them cover $X$. It is enough to prove $\mu(N \cap U_x) = 0$ for each $x$. Fix $x$, and let $v$ be the set of $b \in u$ with $B_b \cap U_x \neq \emptyset$. For $b \in v$, the distance from $c_b$ to $x$ is at most $r_b + \rho(x)$.

Step 3: the sets of $v$ lie in a set of finite measure. Let $R_0$ be the supremum of the $r_b$ with $b \in v$; it is at most $1$. If $R_0 \le \rho(x)$, then each $B_b$ with $b \in v$ lies in $B(x, 3\rho(x))$, which has finite measure. Otherwise choose $a \in v$ with $r_a > R_0 / 2$. For $b \in v$, the distance from $c_b$ to $c_a$ is at most $(r_b + \rho(x)) + (r_a + \rho(x)) \le 4 R_0$, so $B_b \subseteq B(c_a, 5 R_0) \subseteq B(c_a, 10 r_a) \subseteq B(c_a, 20 \rho(c_a))$, a set of finite measure. In both cases the disjoint closed sets $B_b$ with $b \in v$ lie in a set of finite measure, so $\sum_{b \in v} \mu(B_b) < \infty$.

Step 4: the estimate. Let $\varepsilon > 0$. Choose a finite $w \subseteq v$ with $\sum_{b \in v \setminus w} \mu(B_b) < \varepsilon$. Let $z \in N \cap U_x$. The set $K = \bigcup_{b \in w} B_b$ is closed and does not contain $z$, so there is $d > 0$ with $B(z, d) \subseteq U_x \setminus K$. The cover is fine, so there is $a \in t$ with $c_a = z$ and $r_a \le \min(d, \rho(z))$. Then $a \in t'$ and $B_a \subseteq B(z, d)$. Step 1 gives $b \in u$ with $B_a \cap B_b \neq \emptyset$ and $r_a \le 2 r_b$. Since $B_a \subseteq U_x \setminus K$, $b \in v \setminus w$. The distance from $z = c_a$ to $c_b$ is at most $r_a + r_b \le 3 r_b$. Thus
$$N \cap U_x \subseteq \bigcup_{b \in v \setminus w} B(c_b, 3 r_b), \qquad \mu(N \cap U_x) \le \sum_{b \in v \setminus w} C \mu(B_b) < C \varepsilon.$$
This holds for each $\varepsilon > 0$. $\square$

::: mathlib
`Vitali.exists_disjoint_covering_ae` · `Mathlib.MeasureTheory.Covering.Vitali`

The hypotheses are `B a ⊆ closedBall (c a) (r a)`, `μ (closedBall (c a) (3 * r a)) ≤ C * μ (B a)`, nonempty interior and closedness of each `B a`, and the fine cover condition `∀ x ∈ s, ∀ ε > 0, ∃ a ∈ t, r a ≤ ε ∧ c a = x`. The conclusion gives `u ⊆ t`, countable and pairwise disjoint, with `μ (s \ ⋃ a ∈ u, B a) = 0`. Lemma 1 is `Vitali.exists_disjoint_subfamily_covering_enlargement`, with any factor $\tau > 1$ in place of $2$.

<?decl Vitali.exists_disjoint_covering_ae?>
:::

Let each $x$ have arbitrarily small $r > 0$ with $\mu(B(x, 3r)) \le C \mu(B(x, r))$. Then Theorem 2 applies to these closed balls, so they form a Vitali family, `Vitali.vitaliFamily`. For Lebesgue measure on $\mathbb{R}^n$, the scaling law of Chapter 3 gives $C = 3^n$ for all $r$.

**Theorem 3 (Averages of a nonnegative function).** Let $\mathcal{V}$ be a Vitali family for $\mu$, and let $f : X \to [0, \infty]$ agree almost everywhere with a measurable function, with $\int f \, d\mu < \infty$. Then for almost every $x$,
$$\frac{1}{\mu(a)} \int_a f \, d\mu \to f(x) \quad \text{along } \mathcal{V} \text{ at } x,$$
with the convention $0 / 0 = 0$.

*Proof.* Change $f$ on a null set so that it is measurable; this changes no integral and the conclusion only almost everywhere. By the inequality of Markov (Chapter 4, Section 2), $f < \infty$ almost everywhere, so $f$ agrees almost everywhere with a measurable real function $g \ge 0$, and $\int g \, d\mu = \int f \, d\mu < \infty$. So $g$ is integrable. The differentiation theorem of Section 2 along a Vitali family, `VitaliFamily.ae_tendsto_average`, gives a null set off which the averages of $g$ on the sets $a$ tend to $g(x)$. Let $x$ be outside this set and outside the null set where $f \ne g$. Since $\mu$ is locally finite, $\mu(a) < \infty$ for the sets $a \in \mathcal{V}(x)$ inside a small ball around $x$. For such $a$, $\int_a f \, d\mu$ is the number $\int_a g \, d\mu$, and the quotient is the average of $g$ on $a$, or $0$ when $\mu(a) = 0$, as in the convention of the average. The map from $[0, \infty)$ to $[0, \infty]$ is continuous, so the quotients tend to $g(x) = f(x)$. $\square$

::: mathlib
`VitaliFamily.ae_tendsto_lintegral_div` · `Mathlib.MeasureTheory.Covering.Differentiation`

For `v : VitaliFamily μ`, `AEMeasurable f μ` and `∫⁻ y, f y ∂μ ≠ ⊤`: almost everywhere, `(∫⁻ y in a, f y ∂μ) / μ a` tends to `f x` along `v.filterAt x`. In `ENNReal` the quotient `0 / 0` is `0`. Mathlib derives it from the derivative of Radon and Nikodym along the family, `VitaliFamily.ae_tendsto_rnDeriv`, with the measure of density $f$.

<?decl VitaliFamily.ae_tendsto_lintegral_div?>
:::

**Theorem 4 (Derivative of an integral almost everywhere).** Let $f : \mathbb{R} \to E$ be interval integrable between $a$ and $b$, with $E$ a complete normed space. For almost every $x$ in the closed interval $I$ between $a$ and $b$, and for every $c \in I$, the function $u \mapsto \int_c^u f$ has the derivative $f(x)$ at $x$.

*Proof.* Let $g = f$ on $(\min(a, b), \max(a, b)]$ and $g = 0$ elsewhere. Then $g$ is integrable on $\mathbb{R}$, so locally integrable. Corollary 6 of Section 2 gives a null set $Z$ such that for $x \notin Z$ and every $c$, $u \mapsto \int_c^u g$ has the derivative $g(x)$ at $x$. Let $x$ be in the open interval between $a$ and $b$, with $x \notin Z$, and let $c \in I$. For $u$ in the open interval, the interval between $c$ and $u$ lies in $I$, where $g = f$ up to the endpoint $\min(a, b)$, a null set. So $\int_c^u g = \int_c^u f$ for $u$ near $x$. A derivative depends only on the values near $x$, so $u \mapsto \int_c^u f$ has the derivative $g(x) = f(x)$ at $x$. The exceptional set is $Z \cup \{a, b\}$, a null set. $\square$

::: mathlib
`IntervalIntegrable.ae_hasDerivAt_integral` · `Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm`

The statement is `∀ᵐ x, x ∈ uIcc a b → ∀ c ∈ uIcc a b, HasDerivAt (fun x ↦ ∫ t in c..x, f t) (f x) x`. The form for a locally integrable function on the whole line is `LocallyIntegrable.ae_hasDerivAt_integral`.

<?decl IntervalIntegrable.ae_hasDerivAt_integral?>
:::

### Examples

**Example (Balls and cubes in $\mathbb{R}^n$).** For Lebesgue measure, the closed ball $B(x, r)$ with $c = x$ satisfies the doubling bound with $C = 3^n$, by the scaling law. The closed cube $Q$ with center $x$ and side $2r$ lies in the Euclidean ball $B(x, r\sqrt{n})$. With this radius, $\lambda(B(x, 3r\sqrt{n})) = (3\sqrt{n})^n \lambda(B(x, r)) \le (3\sqrt{n})^n \lambda(Q)$, since $B(x, r) \subseteq Q$. So the small cubes centered at the points of a set $s$ also cover almost all of $s$ by a disjoint countable subfamily.

**Example (Density of a half line).** Let $f = \mathbf{1}_{[0, \infty)}$ on $\mathbb{R}$ with the Vitali family of closed intervals $[x - r, x + r]$. The quotient $\lambda([0, \infty) \cap [x - r, x + r]) / (2r)$ is $1$ for $x > 0$ and $0$ for $x < 0$ when $r < |x|$, as Theorem 3 says. At $x = 0$ it is $\frac12$ for all $r$, which differs from $f(0) = 1$. The point $0$ is in the null set of the theorem.

**Counterexample (No doubling bound).** Let $s = [0, 1]$ and let the family consist of the closed sets $B_x = \{x\}$ with radii $r > 0$, for $x \in s$, in $X = \mathbb{R}$. It is a fine cover, but the sets have empty interior and $\lambda(B_x) = 0$, so no bound $C$ exists. A countable subfamily covers a countable set, a null set, so no subfamily covers almost all of $s$.

**Example (A derivative almost everywhere).** Let $f = \mathbf{1}_{[0, 1]}$, interval integrable between $-1$ and $2$. Then $F(u) = \int_{-1}^u f$ is $0$ for $u \le 0$, $u$ for $0 \le u \le 1$ and $1$ for $u \ge 1$. It has the derivative $f(x)$ at every $x \ne 0, 1$, and no derivative at $0$ and $1$, which form a null set, as Theorem 4 allows.

### The library around it

The file `Mathlib.MeasureTheory.Covering.VitaliFamily` defines `VitaliFamily μ`, with the fields `setsAt`, `measurableSet`, `nonempty_interior`, `nontrivial` and `covering`, and the filter `VitaliFamily.filterAt` on sets. The file `Mathlib.MeasureTheory.Covering.Differentiation` proves the differentiation theorems along a Vitali family: `VitaliFamily.ae_tendsto_rnDeriv`, `VitaliFamily.ae_tendsto_average` and the form with an exponent `VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div_of_integrable`. Section 2 gives the overview of these files.

Common errors of a learner:

- Forgetting that the doubling bound uses the radius $3 r_a$ around the center $c_a$, not an enlargement of $B_a$.
- Reading `v.filterAt x` as the filter of small balls. It is a filter on sets of the family `v.setsAt x`, which need not be balls.

### Exercises

1. (A) Show that the closed intervals $[x, x + r]$, with center $c = x$ and radius $r$, satisfy the doubling bound for Lebesgue measure on $\mathbb{R}$, and find $C$.
2. (A) Let $u$ be a family of disjoint closed intervals of positive length in $\mathbb{R}$. Show that $u$ is countable.
3. (B) Let $A \subseteq \mathbb{R}$ be measurable with $\lambda(A) < \infty$. Show with Theorem 3 that $\lambda(A \cap [x - r, x + r]) / (2r) \to 1$ for almost every $x \in A$.
4. (B) Let $f$ be interval integrable between $0$ and $1$ and $\int_0^u f = 0$ for all $u \in [0, 1]$. Show that $f = 0$ almost everywhere on $[0, 1]$ with Theorem 4.
5. (B) Let $\mu = \delta_0 + \lambda$ on $\mathbb{R}$. Show that no constant $C$ gives the doubling bound for all closed balls of radius at most $1$. Show that the balls $B(x, r)$ with $r < |x| / 3$ for $x \ne 0$, together with all balls $B(0, r)$, form a fine cover of $\mathbb{R}$ with a doubling bound.
6. (C) Let $A \subseteq [0, 1]$ be measurable with $\lambda(A \cap I) \le \frac12 \lambda(I)$ for every interval $I$. Show that $\lambda(A) = 0$. *Hint:* use Exercise 3.

### Notes and history

The covering theorem carries the name of Giuseppe Vitali. The notion of a Vitali family separates the covering property from the differentiation theorems, so that one proof of differentiation serves both the doubling measures and the theorem of Besicovitch for all locally finite measures on $\mathbb{R}^n$.

### Reference

<?reference?>
