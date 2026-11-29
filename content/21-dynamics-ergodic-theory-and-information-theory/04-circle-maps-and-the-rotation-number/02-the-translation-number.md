---
title: The translation number
kind: theory
modules:
  - Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
explains:
  E3: [CircleDeg1Lift.translationNumber, CircleDeg1Lift.tendsto_translationNumber, CircleDeg1Lift.dist_pow_map_zero_mul_translationNumber_le, CircleDeg1Lift.translationNumber_eq_of_semiconj, CircleDeg1Lift.exists_eq_add_translationNumber, CircleDeg1Lift.translationNumber_eq_rat_iff, CircleDeg1Lift.semiconj_of_group_action_of_forall_translationNumber_eq, CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq]
  E2: [CircleDeg1Lift.transnumAuxSeq, CircleDeg1Lift.transnumAuxSeq_dist_lt, CircleDeg1Lift.translationNumber_eq_of_tendsto₀, CircleDeg1Lift.translationNumber_pow, CircleDeg1Lift.translationNumber_zpow, CircleDeg1Lift.translationNumber_mul_of_commute, CircleDeg1Lift.translationNumber_units_inv, CircleDeg1Lift.translationNumber_translate, CircleDeg1Lift.translationNumber_one, CircleDeg1Lift.dist_map_zero_lt_of_semiconj, CircleDeg1Lift.translationNumber_conj_eq, CircleDeg1Lift.translationNumber_mono, CircleDeg1Lift.translationNumber_eq_of_dist_bounded, CircleDeg1Lift.translationNumber_le_of_le_add, CircleDeg1Lift.le_translationNumber_of_add_le, CircleDeg1Lift.floor_sub_le_translationNumber, CircleDeg1Lift.map_lt_add_translationNumber_add_one, CircleDeg1Lift.translationNumber_of_map_pow_eq_add_int, CircleDeg1Lift.translationNumber_eq_int_iff, CircleDeg1Lift.units_semiconj_of_translationNumber_eq, CircleDeg1Lift.translationNumber_eq_of_semiconjBy]
  E1: []
lower:
  CircleDeg1Lift.translationNumber_eq_of_dist_bounded: "a variant of CircleDeg1Lift.translationNumber_eq_of_semiconj with a bounded distance of the orbits of 0 as the hypothesis"
  CircleDeg1Lift.translationNumber_eq_of_semiconjBy: "the form of CircleDeg1Lift.translationNumber_eq_of_semiconj with SemiconjBy in the monoid of lifts in place of Function.Semiconj"
  CircleDeg1Lift.translationNumber_mul_of_commute: "an algebraic rule for CircleDeg1Lift.translationNumber, a step towards the inverse rule and the integer powers"
  CircleDeg1Lift.translationNumber_units_inv: "an algebraic rule for CircleDeg1Lift.translationNumber, the case of CircleDeg1Lift.translationNumber_mul_of_commute for a unit and its inverse"
families: []
requires: [V13, V15, V21.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The translation number

### Overview

A lift $F$ of degree one moves each point by $F(x) - x$, a periodic function. The translation number is the average of this displacement along an orbit: $\tau(F) = \lim F^n(x)/n$. For the lift of a circle homeomorphism, $\tau(F)$ modulo $1$ is the rotation number of Poincaré. This section proves that the limit exists, that it is a conjugacy invariant, and that for a continuous lift it is rational exactly when there is a periodic orbit. It uses the bounds of Section 1 throughout.

### Definitions

**Definition (Translation number).** The *translation number* of a lift $F$ of degree one is
$$\tau(F) = \lim_{n \to \infty} \frac{F^n(0)}{n}.$$

Mathlib defines $\tau(F)$ as the limit of the subsequence $F^{2^n}(0)/2^n$.

::: mathlib
`CircleDeg1Lift.translationNumber` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

`translationNumber : CircleDeg1Lift → ℝ`. The auxiliary sequence is `transnumAuxSeq f n = (f ^ 2 ^ n) 0 / 2 ^ n`, and `transnumAuxSeq_dist_lt` gives `dist (f.transnumAuxSeq n) (f.transnumAuxSeq (n + 1)) < 1 / 2 / 2 ^ n`. The definition is its limit. The lemma `translationNumber_eq_of_tendsto₀` identifies the limit of `(⇑f)^[n] 0 / ↑n` with it.

<?decl CircleDeg1Lift.translationNumber?>
:::

### Theorems and proofs

Write $a_n = F^n(0)$.

**Theorem (Existence of the translation number).** The sequence $a_n/n$ converges to a real number $\tau(F)$, and $|F^n(0) - n\tau(F)| \le 1$ for all $n$.

*Proof.* Apply the composition bound of Section 1 to the lifts $F^m$ and $F^n$: $|F^m(F^n(0)) - F^m(0) - F^n(0)| < 1$, that is $|a_{m+n} - a_m - a_n| < 1$. By induction on $k$, $|a_{kn} - k a_n| < k$ for $k \ge 1$. Divide by $kn$: $|a_{kn}/(kn) - a_n/n| < 1/n$. With the roles of $m$ and $n$ exchanged, $|a_{mn}/(mn) - a_m/m| < 1/m$. So
$$\left|\frac{a_m}{m} - \frac{a_n}{n}\right| < \frac1m + \frac1n,$$
and $(a_n/n)$ is a Cauchy sequence. Let $\tau$ be its limit. Let $k \to \infty$ in $|a_{kn}/(kn) - a_n/n| < 1/n$: then $|\tau - a_n/n| \le 1/n$, so $|a_n - n\tau| \le 1$. $\square$ The argument is that of Fekete's lemma (Volume 15, Chapter 1, Exercise 6).

**Proposition (Any starting point).** For each $x \in \mathbb{R}$, $(F^n(x) - x)/n \to \tau(F)$.

*Proof.* For any lift $G$ and any $x$, $|G(x) - x - G(0)| < 1$. By periodicity take $x \in [0, 1)$; then $G(0) \le G(x) \le G(0) + 1$ and $0 \le x < 1$ give the bound. Apply it to $G = F^n$ and divide by $n$. $\square$

**Proposition (Powers, products, translations).** For lifts $F$ and $G$ and $k \ge 0$:

1. $\tau(F^k) = k\,\tau(F)$.
2. If $F \circ G = G \circ F$, then $\tau(F \circ G) = \tau(F) + \tau(G)$.
3. $\tau(T_a) = a$ and $\tau(\mathrm{id}) = 0$. If $F$ is a unit, then $\tau(F^{-1}) = -\tau(F)$.

*Proof.* (1) $a_{kn}/n = k \cdot a_{kn}/(kn) \to k\tau(F)$. (2) Since $F$ and $G$ commute, $(F \circ G)^n = F^n \circ G^n$, and the composition bound gives $|(F\circ G)^n(0) - F^n(0) - G^n(0)| < 1$. Divide by $n$. (3) $T_a^n(0) = na$. The lifts $F$ and $F^{-1}$ commute, so (2) gives $\tau(F) + \tau(F^{-1}) = \tau(\mathrm{id}) = 0$. $\square$

**Theorem (Semiconjugacy invariance).** Let $H$, $G_1$, $G_2$ be lifts with $H \circ G_1 = G_2 \circ H$. Then $\tau(G_1) = \tau(G_2)$. In particular $\tau(H G H^{-1}) = \tau(G)$ for a unit $H$.

*Proof.* First $|G_1(0) - G_2(0)| < 2$: the composition bound gives $|H(G_1(0)) - H(0) - G_1(0)| < 1$ and $|G_2(H(0)) - G_2(0) - H(0)| < 1$, and $H(G_1(0)) = G_2(H(0))$. The relation $H \circ G_1^n = G_2^n \circ H$ holds for all $n$ by induction, so $|G_1^n(0) - G_2^n(0)| < 2$. Divide by $n$. $\square$

**Corollary.** If $H G_1 = G_2 H$ in the monoid of lifts, then $\tau(G_1) = \tau(G_2)$.

*Proof.* The product of the monoid of lifts is composition (Section 1), so the relation says $H \circ G_1 = G_2 \circ H$. Apply the theorem. $\square$

**Corollary (Bounded distance).** If $|F^n(0) - G^n(0)| \le C$ for all $n$, then $\tau(F) = \tau(G)$.

*Proof.* Divide by $n$: $|F^n(0)/n - G^n(0)/n| \le C/n \to 0$, and the two sequences converge to $\tau(F)$ and $\tau(G)$. $\square$ The proof of the theorem is this corollary with $C = 2$.

**Proposition (Bounds from one inequality).** Let $F$ be a lift and $z \in \mathbb{R}$.

1. If $F \le G$ pointwise, then $\tau(F) \le \tau(G)$.
2. If $F(x) \le x + z$ for all $x$, then $\tau(F) \le z$. If $x + z \le F(x)$ for all $x$, then $z \le \tau(F)$.
3. For each $x$, $\lfloor F(x) - x \rfloor \le \tau(F)$ and $F(x) < x + \tau(F) + 1$.

*Proof.* (1) By induction $F^n(0) \le G^n(0)$: $F^{n+1}(0) = F(F^n(0)) \le F(G^n(0)) \le G(G^n(0))$. (2) By induction $F^n(0) \le nz$, since $F^{n+1}(0) \le F^n(0) + z$. (3) Put $m = \lfloor F(x) - x \rfloor \in \mathbb{Z}$, so $x + m \le F(x)$. The iterate bound of Section 1 gives $x + nm \le F^n(x)$, so $m \le \tau(F)$ by the proposition on starting points. Then $F(x) - x < m + 1 \le \tau(F) + 1$. $\square$

**Theorem (Continuous lifts realise the translation number).** If $F$ is continuous, then there is $x$ with $F(x) = x + \tau(F)$.

*Proof.* The function $g(x) = F(x) - x$ is continuous with period $1$, so it attains a minimum $a$ and a maximum $b$ on $[0, 1]$, and these are its minimum and maximum on $\mathbb{R}$. Then $x + a \le F(x) \le x + b$ for all $x$, and part (2) above gives $a \le \tau(F) \le b$. By the intermediate value theorem, $g$ takes the value $\tau(F)$. $\square$

**Theorem (Rational translation number).** Let $n > 0$ and $m \in \mathbb{Z}$.

1. If $F^n(x) = x + m$ for some $x$, then $\tau(F) = m/n$. No continuity is needed.
2. If $F$ is continuous and $\tau(F) = m/n$, then $F^n(x) = x + m$ for some $x$.

*Proof.* (1) $F^n$ commutes with $T_m$, so $F^{kn}(x) = x + km$ by induction. Then $(F^{kn}(x) - x)/(kn) = m/n$ for all $k$, and this subsequence converges to $\tau(F)$. (2) The lift $F^n$ is continuous and $\tau(F^n) = n\tau(F) = m$. The previous theorem gives $x$ with $F^n(x) = x + m$. $\square$

On the circle, $F^n(x) = x + m$ says that $\pi(x)$ has period dividing $n$. So a circle homeomorphism has a periodic orbit if and only if its rotation number is rational.

**Theorem (Poincaré, Ghys).** Let $\Gamma$ be a group and $\rho_1, \rho_2 : \Gamma \to$ (lifts) be monoid homomorphisms with $\tau(\rho_1(g)) = \tau(\rho_2(g))$ for all $g \in \Gamma$. Then there is a lift $H$ with $H \circ \rho_1(g) = \rho_2(g) \circ H$ for all $g$.

*Proof.* Each $\rho_i(g)$ is a unit, with inverse $\rho_i(g^{-1})$, so it is an order isomorphism of $\mathbb{R}$. Put
$$H(x) = \sup_{g \in \Gamma} \rho_2(g^{-1})\big(\rho_1(g)(x)\big).$$
The supremum is finite. By part (3) of the proposition on bounds, applied twice, and by $\tau(\rho_2(g^{-1})) = -\tau(\rho_2(g)) = -\tau(\rho_1(g))$,
$$\rho_2(g^{-1})(\rho_1(g)(x)) < \rho_1(g)(x) - \tau(\rho_1(g)) + 1 < x + 2.$$
So $x \le H(x) \le x + 2$, where the lower bound is the term $g = 1$. Each term is a lift, so $H$ is monotone and $H(x + 1) = H(x) + 1$. For $h \in \Gamma$, put $g' = gh$:
$$H(\rho_1(h)(x)) = \sup_{g'} \rho_2(h)\,\rho_2(g'^{-1})\,\rho_1(g')(x) = \rho_2(h)(H(x)),$$
because the order isomorphism $\rho_2(h)$ preserves suprema. $\square$

For one map the group is $\mathbb{Z}$, and the theorem gives the classical form for circle homeomorphisms.

**Theorem (Semiconjugacy of two homeomorphisms).** Let $F_1$ and $F_2$ be bijective lifts of degree one with $\tau(F_1) = \tau(F_2)$. Then there is a lift $H$ of degree one with $H \circ F_1 = F_2 \circ H$.

::: mathlib
`CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

The hypotheses are `Function.Bijective ⇑f₁`, `Function.Bijective ⇑f₂` and `f₁.translationNumber = f₂.translationNumber`, and the conclusion is `∃ F, Function.Semiconj ⇑F ⇑f₁ ⇑f₂`, that is $F(f_1(x)) = f_2(F(x))$ for all $x$. The proof turns the bijections into units by `isUnit_iff_bijective` and applies `units_semiconj_of_translationNumber_eq`, the same statement for units. The lift `F` is only monotone: Mathlib gives no continuity and no injectivity.

<?decl CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq?>
:::

*Proof.* By the proposition on units of Section 1, a bijective lift is a unit of the monoid of lifts. So $F_1$ and $F_2$ have inverses $F_1^{-1}$ and $F_2^{-1}$, and the integer powers $F_i^k$ for $k \in \mathbb{Z}$ are defined in the group of units. For $i = 1, 2$ the map $\rho_i : \mathbb{Z} \to$ (lifts), $\rho_i(k) = F_i^k$, is a homomorphism from the additive group $\mathbb{Z}$ to the monoid of lifts, because $F_i^{j+k} = F_i^j \circ F_i^k$ and $F_i^0 = \mathrm{id}$.

Next, $\tau(\rho_1(k)) = \tau(\rho_2(k))$ for all $k \in \mathbb{Z}$. For $k \ge 0$, part (1) of the proposition on powers gives $\tau(F_i^k) = k\,\tau(F_i)$. For $k < 0$, $F_i^k = (F_i^{-1})^{-k}$, so parts (1) and (3) give $\tau(F_i^k) = -k\,\tau(F_i^{-1}) = k\,\tau(F_i)$. Since $\tau(F_1) = \tau(F_2)$, the two values are equal for each $k$.

The theorem of Poincaré and Ghys, applied to $\Gamma = \mathbb{Z}$, gives a lift $H$ with $H \circ \rho_1(k) = \rho_2(k) \circ H$ for all $k$. Take $k = 1$: $H \circ F_1 = F_2 \circ H$. $\square$

The converse is the theorem on semiconjugacy invariance: if a lift $H$ satisfies $H \circ F_1 = F_2 \circ H$, then $\tau(F_1) = \tau(F_2)$. So two bijective lifts have the same translation number if and only if a lift semiconjugates one to the other. The hypothesis of bijectivity is used to form $F_i^{-1}$: the construction of $H$ takes a supremum over negative powers as well as positive ones. The theorem does not give a conjugacy. The example below shows that $H$ can be constant on intervals, and then it is not injective.

### Examples

**Example (A rational number by computation).** Let $F(x) = x + \tfrac12 + \tfrac{b}{2\pi}\sin(4\pi x)$ with $|b| \le \tfrac12$. Then $F'(x) = 1 + 2b\cos(4\pi x) \ge 0$, so $F$ is a continuous lift. Now $F(0) = \tfrac12$ and $F(\tfrac12) = 1 + \tfrac{b}{2\pi}\sin(2\pi) = 1$. So $F^2(0) = 0 + 1$, and $\tau(F) = \tfrac12$ by part (1) of the theorem on rational numbers.

**Example (Rotations).** $\tau(H \circ T_a \circ H^{-1}) = a$ for a unit $H$. So for $a \notin \mathbb{Q}$ no conjugate of $T_a$ has a periodic orbit.

**Counterexample (Continuity is needed).** Let $F(x) = \lfloor x \rfloor + \tfrac12(\operatorname{fract}(x) + 1)$. It is a strictly increasing lift, not continuous. On $[0, 1)$, $F(x) = (x+1)/2$, so $F(x) - x = (1 - x)/2 \in (0, \tfrac12]$. The orbit of $0$ is $\tfrac12, \tfrac34, \tfrac78, \dots$, always in $[0, 1)$, so $\tau(F) = 0$. But $F^n(x) - x \in (0, 1)$ for all $x$ and $n \ge 1$, so $F^n(x) = x + m$ has no solution. Part (2) of the theorem fails without continuity.

**Example (A semiconjugacy that is not a conjugacy).** Let $F_1 = \mathrm{id}$ and $F_2(x) = x + \tfrac{1}{4\pi}\sin(2\pi x)$. Then $F_2'(x) = 1 + \tfrac12\cos(2\pi x) \ge \tfrac12$, so $F_2$ is a continuous strictly increasing lift, and it is bijective by the theorem on continuity and surjectivity of Section 1. The fixed points of $F_2$ are the points with $\sin(2\pi x) = 0$, that is the set $\tfrac12\mathbb{Z}$. So $\tau(F_2) = 0 = \tau(F_1)$ by part (1) of the theorem on rational numbers. The construction of the theorem of Poincaré and Ghys gives
$$H(x) = \sup_{k \in \mathbb{Z}} F_2^{-k}(F_1^k(x)) = \sup_{k \in \mathbb{Z}} F_2^{k}(x).$$
Take $x \in (0, \tfrac12)$. There $\sin(2\pi x) > 0$, so $F_2(x) > x$, and $F_2(x) < F_2(\tfrac12) = \tfrac12$. So the forward orbit $F_2^k(x)$, $k \ge 0$, increases and stays below $\tfrac12$. Its limit is a fixed point in $(x, \tfrac12]$ by continuity, so it is $\tfrac12$. The backward orbit decreases. Hence $H(x) = \tfrac12$. For $x \in (\tfrac12, 1)$ the same argument shows that the backward orbit increases to $1$, so $H(x) = 1$. At the fixed points, $H(0) = 0$ and $H(\tfrac12) = \tfrac12$. With $H(x + 1) = H(x) + 1$ this gives
$$H(x) = \tfrac12 \lceil 2x \rceil \quad \text{for all } x \in \mathbb{R}.$$
Check the relation directly: $H$ takes values in $\tfrac12\mathbb{Z}$, the fixed points of $F_2$, so $F_2(H(x)) = H(x) = H(F_1(x))$. The lift $H$ is constant on each interval $(\tfrac{j}{2}, \tfrac{j+1}{2}]$. No conjugacy is possible: if $H'$ were a bijection with $H' \circ F_1 = F_2 \circ H'$, then each point $H'(x)$ would be fixed by $F_2$, and $F_2$ would fix every point. But $F_2(\tfrac14) = \tfrac14 + \tfrac{1}{4\pi} \ne \tfrac14$.

### The library around it

::: mathlib
`CircleDeg1Lift.tendsto_translationNumber` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

`Tendsto (fun n ↦ ((f ^ n) x - x) / ↑n) atTop (𝓝 f.translationNumber)`. The quantitative form at $0$ is `dist_pow_map_zero_mul_translationNumber_le : dist ((f ^ n) 0) (↑n * f.translationNumber) ≤ 1`. The algebraic rules are `translationNumber_pow`, `translationNumber_zpow`, `translationNumber_mul_of_commute` and `translationNumber_units_inv`.

<?decl CircleDeg1Lift.tendsto_translationNumber?>
:::

::: mathlib
`CircleDeg1Lift.translationNumber_eq_of_semiconj` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

`Function.Semiconj ⇑f ⇑g₁ ⇑g₂ → g₁.translationNumber = g₂.translationNumber`. The key step is `dist_map_zero_lt_of_semiconj`, with bound `2`. The form `translationNumber_eq_of_semiconjBy` takes `SemiconjBy f g₁ g₂`, that is `f * g₁ = g₂ * f`, and `semiconjBy_iff_semiconj` translates between the two hypotheses. The conjugation form is `translationNumber_conj_eq`, and `translationNumber_eq_of_dist_bounded` is the bounded distance criterion. Order bounds are `translationNumber_mono`, `translationNumber_le_of_le_add`, `le_translationNumber_of_add_le`, `floor_sub_le_translationNumber` and `map_lt_add_translationNumber_add_one`.

<?decl CircleDeg1Lift.translationNumber_eq_of_semiconj?>
:::

::: mathlib
`CircleDeg1Lift.translationNumber_eq_rat_iff` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

`Continuous ⇑f → 0 < n → (f.translationNumber = ↑m / ↑n ↔ ∃ x, (f ^ n) x = x + ↑m)`. The direction without continuity is `translationNumber_of_map_pow_eq_add_int`. The case $n = 1$ is `translationNumber_eq_int_iff`, and the realisation theorem is `exists_eq_add_translationNumber`.

<?decl CircleDeg1Lift.translationNumber_eq_rat_iff?>
:::

::: mathlib
`CircleDeg1Lift.semiconj_of_group_action_of_forall_translationNumber_eq` · `Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`

For `f₁ f₂ : G →* CircleDeg1Lift` on a group `G` with equal translation numbers, `∃ F, ∀ g, Function.Semiconj ⇑F ⇑(f₁ g) ⇑(f₂ g)`. The docstring cites Ghys. The corollaries for one map are `units_semiconj_of_translationNumber_eq` and `semiconj_of_bijective_of_translationNumber_eq`.

<?decl CircleDeg1Lift.semiconj_of_group_action_of_forall_translationNumber_eq?>
:::

The index of this edition has no declaration for Denjoy's theorem, which says that a $C^2$ diffeomorphism of the circle with irrational rotation number $a$ is conjugate to the rotation by $a$ by a homeomorphism.

Common errors of a learner:

- The rotation number of the circle map is the class of $\tau(F)$ modulo $1$. Two lifts of one circle map differ by an integer translation.
- `translationNumber_eq_rat_iff` needs `Continuous ⇑f`, as the counterexample shows.
- `translationNumber_mul_of_commute` needs `Commute f g`. In general $\tau(F \circ G) \ne \tau(F) + \tau(G)$.

### Exercises

1. (A) Compute $\tau(F)$ for $F(x) = x + \tfrac13 + \tfrac{b}{2\pi}\sin(6\pi x)$ with $|b| \le \tfrac13$. Hint: compute $F(0)$, $F(\tfrac13)$ and $F(\tfrac23)$.
2. (B) Show that $F \mapsto \tau(F)$ is continuous for the uniform distance $\sup_x |F(x) - G(x)|$. Hint: if $F \le G \le T_\varepsilon \circ F$, then $\tau(F) \le \tau(G) \le \tau(F) + \varepsilon$.
3. (B) Let $F$ be continuous with $\tau(F) \notin \mathbb{Q}$. Show that $F^n(x) - x \notin \mathbb{Z}$ for all $x$ and $n \ge 1$, and that for each $n$ some $x$ has $F^n(x) = x + n\tau(F)$.
4. (B) Let $F_a(x) = x + a + \tfrac{1}{4\pi}\sin(2\pi x)$. Show that $a \mapsto \tau(F_a)$ is continuous, monotone, and takes every real value.
5. (C) For $F_a$ as in Exercise 4, show that $\{a : \tau(F_a) = 0\}$ is an interval of positive length. Hint: $F_a$ has a fixed point if and only if $|a| \le \tfrac{1}{4\pi}$.
6. (B) Let $a \in \mathbb{R} \setminus \mathbb{Q}$ and let $H$ be a lift with $H \circ T_a = T_a \circ H$. Show that $H = T_c$ with $c = H(0)$. So every semiconjugacy from the rotation $T_a$ to itself is a translation. Hint: $H(x) - x$ is constant on the dense set $\{m + na : m, n \in \mathbb{Z}\}$, and $H$ is monotone.
7. (B) In the example of a semiconjugacy that is not a conjugacy, find a lift $H'$ with $H' \circ F_2 = F_1 \circ H'$, that is $H' \circ F_2 = H'$. Hint: $F_2$ maps $[0, 1)$ onto $[0, 1)$, so try $H'(x) = \lfloor x \rfloor$.

### Notes and history

Poincaré introduced the rotation number in the 1880s, in his memoirs on curves defined by differential equations, and proved that it is rational exactly when there is a periodic orbit. Denjoy proved his theorem in 1932. The semiconjugacy theorem for group actions is in the work of Ghys, which the Mathlib docstring cites.

### Reference

<?reference?>
