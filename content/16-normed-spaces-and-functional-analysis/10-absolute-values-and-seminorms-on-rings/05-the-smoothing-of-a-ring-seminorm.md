---
title: The smoothing of a ring seminorm
kind: theory
modules:
  - Mathlib.Analysis.Normed.Unbundled.RingSeminorm
  - Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
  - Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
  - Mathlib.Analysis.Normed.Unbundled.SeminormFromConst
explains:
  E3: [smoothingSeminorm]
  E2: [MulRingSeminorm, smoothingSeminormSeq, smoothingFun, tendsto_smoothingFun_of_map_one_le_one, isPowMul_smoothingFun, isNonarchimedean_smoothingFun, seminormFromBounded', normFromBounded, seminormFromBounded_isNonarchimedean, seminormFromBounded_of_mul_is_mul, seminormFromConst_const_mul, seminormFromConst_isPowMul, seminormFromConst_isNonarchimedean]
  E1: auto
lower:
  MulRingSeminorm: "the structure of multiplicative ring seminorms, a variant of RingSeminorm with the product rule as an equality"
  smoothingSeminormSeq: "the auxiliary sequence of the roots of the values at the powers, used to define smoothingFun"
  smoothingFun: "the function under smoothingSeminorm, before the proof that it is a seminorm"
  tendsto_smoothingFun_of_map_one_le_one: "the first step of the theorem on smoothingSeminorm: the sequence converges to its infimum"
  isPowMul_smoothingFun: "a part of the theorem on smoothingSeminorm: the smoothing is power multiplicative"
  isNonarchimedean_smoothingFun: "a part of the theorem on smoothingSeminorm: the smoothing keeps the ultrametric property"
  seminormFromBounded': "the function under seminormFromBounded, a supremum of quotients, before the proof that it is a seminorm"
  normFromBounded: "the form of seminormFromBounded for a function with trivial kernel, by seminormFromBounded_ker"
  seminormFromBounded_isNonarchimedean: "a property of the construction seminormFromBounded: it keeps the ultrametric property"
  seminormFromBounded_of_mul_is_mul: "a property of the construction seminormFromBounded: it keeps each multiplicative element"
  seminormFromConst_const_mul: "the main property of the construction seminormFromConst: the chosen element becomes multiplicative"
  seminormFromConst_isPowMul: "a property of the construction seminormFromConst: it keeps power multiplicativity"
  seminormFromConst_isNonarchimedean: "a property of the construction seminormFromConst: it keeps the ultrametric property"
families: []
requires: [V06, V11, V13, V16.C01, V16.C08, V16.C09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The smoothing of a ring seminorm

### Overview

An absolute value on a field is multiplicative: $|x y| = |x|\,|y|$. A norm that comes from a basis of a vector space, or from a supremum, is in general only submultiplicative, or even only bounded for products. The extension of an absolute value from a field $K$ to an algebraic extension $L$ in Section 4 needs a way to improve such a function step by step, until it is power multiplicative and multiplicative at given elements. Section 3 lists the library on these steps. This section proves them.

There are three steps. The first step turns a function with $f(x y) \le c f(x) f(y)$ into a ring seminorm, by a supremum of quotients. The second step, the smoothing, turns a ring seminorm $\mu$ into the limit of $\mu(x^n)^{1/n}$. The result is power multiplicative, and it keeps the ultrametric property. This is the main theorem of the section. It is the same limit as the Gelfand radius of Chapter 9, applied to each element of a ring. The third step takes a power multiplicative seminorm and an element $c$, and makes $c$ multiplicative.

### Definitions

In this section $R$ is a commutative ring. A *ring seminorm* on $R$ is a function $\mu : R \to \mathbb{R}$ with $\mu(0) = 0$, $\mu(-x) = \mu(x)$, $\mu(x + y) \le \mu(x) + \mu(y)$ and $\mu(x y) \le \mu(x) \mu(y)$. It is *ultrametric*, or nonarchimedean, when $\mu(x + y) \le \max(\mu(x), \mu(y))$. It is *power multiplicative* when $\mu(x^n) = \mu(x)^n$ for all $x$ and all $n \ge 1$. An element $x$ is *multiplicative* for $\mu$ when $\mu(x y) = \mu(x) \mu(y)$ for all $y$. In Lean the predicates are `IsNonarchimedean` and `IsPowMul`.

**Definition (multiplicative ring seminorm).** A *multiplicative ring seminorm* on $R$ is a function $\mu$ with $\mu(0) = 0$, $\mu(1) = 1$, $\mu(-x) = \mu(x)$, $\mu(x + y) \le \mu(x) + \mu(y)$ and $\mu(x y) = \mu(x) \mu(y)$.

Each element is multiplicative for such a seminorm, and it is power multiplicative. The structure is `MulRingSeminorm R`. With the condition that $\mu(x) = 0$ only for $x = 0$, it is `MulRingNorm R`, and `MulRingNorm.toMulRingSeminorm` forgets this condition.

**Definition (smoothing).** For a ring seminorm $\mu$ and $x \in R$, the *smoothing sequence* is $n \mapsto \mu(x^n)^{1/n}$, and the *smoothing* of $\mu$ is
$$\tilde\mu(x) = \inf_{n \ge 1} \mu(x^n)^{1/n}.$$

The sequence is `smoothingSeminormSeq μ x`, with the value $\mu(1)^{1/0}$ at $n = 0$, which plays no role. The function $\tilde\mu$ is `smoothingFun μ`, an infimum over the positive integers. The bundled seminorm is `smoothingSeminorm μ hμ1 hna`, with the two hypotheses of the theorem below.

**Definition (seminorm from a bound).** Let $f : R \to \mathbb{R}$ with $f \ge 0$ and $f(x y) \le c f(x) f(y)$ for a constant $c$. Put
$$\hat f(x) = \sup_{y \in R} \frac{f(x y)}{f(y)},$$
with the quotient $0$ when $f(y) = 0$.

The function $\hat f$ is `seminormFromBounded' f`. When $f$ is also a seminorm on the additive group, `seminormFromBounded` bundles $\hat f$ as a ring seminorm, and `normFromBounded` bundles it as a ring norm when $f$ has a trivial kernel.

**Definition (seminorm from a constant).** Let $f$ be a power multiplicative ring seminorm and $c \in R$ with $f(c) \ne 0$. Put
$$f_c(x) = \lim_{n \to \infty} \frac{f(x c^n)}{f(c)^n}.$$

The sequence is antitone, since $f(x c^{n+1}) \le f(x c^n) f(c)$, so the limit exists and equals the infimum. The seminorm is `seminormFromConst c f`, and `tendsto_seminormFromConst` states the limit.

### Theorems and proofs

**Theorem (the smoothing seminorm).** Let $\mu$ be an ultrametric ring seminorm on a commutative ring $R$ with $\mu(1) \le 1$. Then:

1. for each $x \in R$, the sequence $\mu(x^n)^{1/n}$ converges to $\tilde\mu(x)$;
2. $\tilde\mu$ is power multiplicative;
3. $\tilde\mu$ is an ultrametric ring seminorm, with $\tilde\mu \le \mu$.

*Proof.* Fix $x$ and put $a_n = \mu(x^n)$. Then $a_{m+n} \le a_m a_n$ for $m, n \ge 1$, since $x^{m+n} = x^m x^n$.

Step 1, the limit. Let $L = \tilde\mu(x) = \inf_{n \ge 1} a_n^{1/n}$. Each term is at least $L$, so it is enough to show $\limsup_n a_n^{1/n} \le a_m^{1/m}$ for each fixed $m \ge 1$. Let $B = \max(1, a_1, \dots, a_{m-1})$. Write $n = q m + r$ with $q \ge 0$ and $0 \le r < m$. By the bound for sums of exponents, $a_n \le a_m^q B$, where the factor $B$ bounds $a_r$ for $r \ge 1$ and is at least $1$ for $r = 0$. If $a_m = 0$, then $a_n = 0$ for $n \ge m$, and the claim holds. Otherwise
$$a_n^{1/n} \le a_m^{q/n} B^{1/n}.$$
When $n \to \infty$, $q/n \to 1/m$ and $B^{1/n} \to 1$, so the right side tends to $a_m^{1/m}$. This proves part 1.

Step 2, power multiplicativity. Let $k \ge 1$. The sequence $\mu(x^{kn})^{1/(kn)}$ is a subsequence of the sequence of step 1, so it converges to $\tilde\mu(x)$. Then
$$\tilde\mu(x^k) = \lim_n \mu(x^{kn})^{1/n} = \lim_n \big(\mu(x^{kn})^{1/(kn)}\big)^k = \tilde\mu(x)^k.$$

Step 3, the seminorm. The term $n = 1$ of the infimum gives $\tilde\mu(x) \le \mu(x)$, so $\tilde\mu(0) = 0$. Since $(-x)^n = \pm x^n$ and $\mu(-z) = \mu(z)$, $\tilde\mu(-x) = \tilde\mu(x)$. The ring is commutative, so $(x y)^n = x^n y^n$ and $\mu((x y)^n)^{1/n} \le \mu(x^n)^{1/n} \mu(y^n)^{1/n}$. In the limit, $\tilde\mu(x y) \le \tilde\mu(x) \tilde\mu(y)$.

Step 4, the ultrametric inequality. For an ultrametric $\mu$, $\mu(m z) \le \mu(z)$ for each integer $m$, since $m z$ is a sum of copies of $\pm z$. By the binomial formula, $(x + y)^n$ is a sum of the terms $\binom{n}{k} x^k y^{n-k}$, so there is an index $k_n$ with
$$\mu((x + y)^n) \le \mu(x^{k_n})\, \mu(y^{n - k_n}),$$
where $\mu(x^0)$ is read as $1$. Take a subsequence along which $\mu((x + y)^n)^{1/n}$ still tends to $\tilde\mu(x + y)$ and $k_n / n$ tends to some $t \in [0, 1]$. If $k_n$ tends to infinity, then $\mu(x^{k_n})^{1/n} = \big(\mu(x^{k_n})^{1/k_n}\big)^{k_n / n}$ tends to $\tilde\mu(x)^t$. If $k_n$ stays bounded, then $\mu(x^{k_n})^{1/n} \le C^{1/n}$ for a constant $C$, and the limit is at most $1$, while $t = 0$. The factor of $y$ behaves in the same way. So $\tilde\mu(x + y) \le \tilde\mu(x)^t\, \tilde\mu(y)^{1-t}$, with a factor read as $1$ when its exponent is $0$. The right side is at most $\max(\tilde\mu(x), \tilde\mu(y))$. Subadditivity follows from the ultrametric inequality. $\square$

::: mathlib
`smoothingSeminorm` · `Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm`

`smoothingSeminorm μ hμ1 hna : RingSeminorm R` for `μ : RingSeminorm R`, `hμ1 : μ 1 ≤ 1` and `hna : IsNonarchimedean μ`. Its value at `x` is `smoothingFun μ x`. Part 1 is `tendsto_smoothingFun_of_map_one_le_one`, part 2 is `isPowMul_smoothingFun`, and part 3 is `isNonarchimedean_smoothingFun` with `smoothingFun_le_self`. Step 4 uses `RingSeminorm.exists_index_pow_le` for the index $k_n$.

<?decl smoothingSeminorm?>
:::

The lemma `tendsto_smoothingFun_of_map_one_le_one` and `isPowMul_smoothingFun` need only $\mu(1) \le 1$, not the ultrametric property. Only the inequality of step 4 needs it.

**Proposition (seminorm from a bound).** Let $f \ge 0$ with $f(x y) \le c f(x) f(y)$, and let $\hat f$ be as in the definition.

1. $\hat f(x) \le c f(x)$, and $\hat f(x y) \le \hat f(x) \hat f(y)$.
2. If $f$ is ultrametric, then so is $\hat f$.
3. If $x$ is multiplicative for $f$, then $\hat f(x y) = \hat f(x) \hat f(y)$ for all $y$.

*Proof.* (1) The first bound is the hypothesis divided by $f(y)$. For the product, $f(x y z) / f(z)$ is the product of $f(x (y z)) / f(y z)$ and $f(y z) / f(z)$ when $f(y z) \ne 0$, and each factor is at most the matching supremum. When $f(y z) = 0$, the bound gives $f(x y z) = 0$. (2) $f(x z + y z) / f(z) \le \max(f(x z), f(y z)) / f(z)$, and the supremum of a maximum is the maximum of the suprema. (3) If $f(x z) = f(x) f(z)$ for all $z$, then $\hat f(x) = f(x)$ and $f(x y z) / f(z) = f(x)\, f(y z) / f(z)$, so the supremum over $z$ is $f(x) \hat f(y)$. $\square$

With subadditivity and $f(-x) = f(x)$, $\hat f$ is a ring seminorm. The kernel does not change, by `seminormFromBounded_ker`, so $\hat f$ is a ring norm when $f$ has a trivial kernel. This is `normFromBounded`.

**Proposition (seminorm from a constant).** Let $f$ be a power multiplicative ring seminorm and $f(c) \ne 0$. Then:

1. $f_c(c x) = f_c(c)\, f_c(x)$ for all $x$, and $f_c(c) = f(c)$;
2. $f_c$ is power multiplicative;
3. if $f$ is ultrametric, then so is $f_c$.

*Proof.* (1) By power multiplicativity, $f(c \cdot c^n) / f(c)^n = f(c)$, so $f_c(c) = f(c)$. For $c x$, the term $f(c x c^n) / f(c)^n$ is $f(c)$ times the term of index $n + 1$ of the sequence of $x$, so $f_c(c x) = f(c) f_c(x)$. (2) For $k \ge 1$, take the subsequence of the indices $k n$:
$$\frac{f(x^k c^{k n})}{f(c)^{k n}} = \left(\frac{f(x c^n)}{f(c)^n}\right)^k,$$
by power multiplicativity of $f$ at $x c^n$. The left side tends to $f_c(x^k)$ and the right side to $f_c(x)^k$. (3) $f((x + y) c^n) \le \max(f(x c^n), f(y c^n))$. Divide by $f(c)^n$ and pass to the limit. $\square$

The proposition is the key step in the proof that the spectral norm of Section 4 is multiplicative. There the element $c$ runs over the elements of a field extension, and the result is used one element at a time.

### Examples

**Example (a multiplicative seminorm).** If $\mu$ is multiplicative, then $\mu(x^n)^{1/n} = \mu(x)$ for each $n \ge 1$, so $\tilde\mu = \mu$. The smoothing changes nothing for an absolute value. This is `smoothingFun_apply_of_map_mul_eq_mul`, which only asks that $x$ is multiplicative.

**Example (dual numbers over the $p$-adic numbers).** Let $R = \mathbb{Q}_p[\varepsilon]$ with $\varepsilon^2 = 0$, and $\mu(a + b \varepsilon) = \max(|a|_p, |b|_p)$. This is an ultrametric ring seminorm with $\mu(1) = 1$: the product is $a a' + (a b' + a' b) \varepsilon$, and each part is bounded by $\mu(a + b \varepsilon)\, \mu(a' + b' \varepsilon)$. By the binomial formula, $(a + b \varepsilon)^n = a^n + n a^{n-1} b\, \varepsilon$. If $a \ne 0$, then
$$|a|_p^n \le \mu\big((a + b \varepsilon)^n\big) \le \max(|a|_p, |b|_p)\, |a|_p^{n-1},$$
and the $n$-th roots tend to $|a|_p$. If $a = 0$, then $(b \varepsilon)^n = 0$ for $n \ge 2$. So $\tilde\mu(a + b \varepsilon) = |a|_p$. The smoothing is a seminorm and not a norm: it vanishes on the nilpotent elements $b \varepsilon$. The power multiplicative seminorms on a ring always vanish on nilpotent elements, since $\mu(z)^n = \mu(z^n) = 0$.

### The library around it

- `smoothingSeminorm`: the theorem of this section, as a bundled seminorm.
- `smoothingSeminormSeq`: the sequence $n \mapsto \mu(x^n)^{1/n}$ of the definition.
- `smoothingFun`: the infimum $\tilde\mu(x)$ of the definition, as a function.
- `tendsto_smoothingFun_of_map_one_le_one`: part 1, the limit, for $\mu(1) \le 1$.
- `isPowMul_smoothingFun`: part 2, $\tilde\mu(x^n) = \tilde\mu(x)^n$.
- `isNonarchimedean_smoothingFun`: part 3, the ultrametric inequality.
- `MulRingSeminorm`: the structure of multiplicative ring seminorms, which extends `AddGroupSeminorm` and `MonoidWithZeroHom`.
- `seminormFromBounded'`: the supremum $\hat f$ of the definition.
- `normFromBounded`: $\hat f$ as a ring norm, for $f$ with a trivial kernel.
- `seminormFromBounded_isNonarchimedean`: part 2 of the proposition on a bound.
- `seminormFromBounded_of_mul_is_mul`: part 3 of the proposition on a bound.
- `seminormFromConst_const_mul`: part 1 of the proposition on a constant.
- `seminormFromConst_isPowMul`: part 2 of the proposition on a constant.
- `seminormFromConst_isNonarchimedean`: part 3 of the proposition on a constant.

The bounds in the other direction are `seminormFromBounded_le`, for $\hat f \le c f$, `smoothingFun_le_self`, for $\tilde\mu \le \mu$, and `seminormFromConst_le_seminorm`, for $f_c \le f$.

### Exercises

1. (A) Show that $\tilde\mu(1) = 1$ when $\mu(1) = 1$, and $\tilde\mu(1) = 0$ when $\mu(1) < 1$.
2. (A) Show that each element of $R$ is multiplicative for a multiplicative ring seminorm, and deduce that such a seminorm is power multiplicative.
3. (A) Show that $\tilde{\tilde\mu} = \tilde\mu$: the smoothing of a power multiplicative seminorm is itself.
4. (B) Show that a power multiplicative seminorm vanishes on the nilradical of $R$, and that $\tilde\mu$ is a seminorm on the quotient by the nilradical.
5. (B) Let $\mu$ be the ultrametric seminorm on $\mathbb{Q}_p^2$ given by $\mu(a, b) = \max(|a|_p, p\, |b|_p)$, with the product of coordinates. Check that $\mu$ is a ring seminorm with $\mu(1) = p$, and compute the limit of $\mu(x^n)^{1/n}$. Why does the theorem not apply directly?
6. (B) In the proof of the proposition on a constant, show that the sequence $f(x c^n) / f(c)^n$ is antitone.
7. (C) Let $\mu$ be an ultrametric ring seminorm with $\mu(1) \le 1$ and $x$ multiplicative for $\mu$. Show that $\tilde\mu(x y) = \tilde\mu(x) \tilde\mu(y)$ for all $y$.
8. (C) Combine the smoothing and the seminorm from a constant to show: for an ultrametric ring seminorm $\mu$ with $\mu(1) \le 1$ and $c \in R$ with $\tilde\mu(c) \ne 0$, there is a power multiplicative ultrametric seminorm $g \le \mu$ for which $c$ is multiplicative.

### Notes and history

The three constructions of this section are Propositions 1.2.1/2, 1.3.2/1 and 1.3.2/2 of the book of Bosch, Güntzer and Remmert on nonarchimedean analysis, which Mathlib follows. The smoothing is the same construction as the spectral radius of a Banach algebra.

### Reference

<?reference?>
