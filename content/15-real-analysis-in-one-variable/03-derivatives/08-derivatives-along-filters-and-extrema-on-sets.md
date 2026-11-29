---
title: Derivatives along filters, extrema on sets and the mean value theorem on a convex set
kind: theory
modules:
  - Mathlib.Analysis.Calculus.Deriv.Basic
  - Mathlib.Analysis.Calculus.LocalExtr.Basic
  - Mathlib.Analysis.Calculus.Deriv.MeanValue
explains:
  E2: [HasDerivAtFilter, IsLocalMax.hasFDerivAt_eq_zero, IsLocalMaxOn.hasFDerivWithinAt_nonpos, IsLocalMaxOn.hasFDerivWithinAt_eq_zero, domain_mvt]
  E1: auto
lower:
  HasDerivAtFilter: "the common form behind HasDerivAt, HasDerivWithinAt and HasStrictDerivAt, which Section 1 treats; a student uses those special cases"
  IsLocalMax.hasFDerivAt_eq_zero: "the case of a maximum of Theorem (Fermat in a normed space) of Section 2"
  IsLocalMaxOn.hasFDerivWithinAt_nonpos: "the one-sided form of Fermat's theorem for an extremum on a set, a step toward IsLocalMaxOn.hasFDerivWithinAt_eq_zero"
  IsLocalMaxOn.hasFDerivWithinAt_eq_zero: "the form of Fermat's theorem for an extremum on a set, in the directions of the tangent cone"
  domain_mvt: "the mean value theorem of Lagrange of Section 2 applied on a segment in a convex set"
families: []
requires: [V02, V13, V15.C01, V15.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Derivatives along filters, extrema on sets and the mean value theorem on a convex set

### Overview

Sections 1 and 2 of this chapter define the derivative at a point and prove the theorems of Fermat and Lagrange for a function on an interval. This section treats three forms of these ideas that Mathlib uses for functions on sets and on normed spaces.

The first form is the derivative along a filter. Mathlib has several derivatives of a function of one variable: at a point, within a set, and the strict derivative. Each one compares $f(x) - f(y)$ with $(x - y) f'$ as the pair $(x, y)$ tends to a limit, and only the kind of limit differs. The definition `HasDerivAtFilter` takes the limit as a filter on pairs, so one definition and one set of rules serve all the cases.

The second form is Fermat's theorem for an extremum on a set. At an interior extremum the derivative is $0$. At an extremum on a set $s$, for example at an end point of an interval, only an inequality holds, and only in the directions that point into $s$. The positive tangent cone of $s$ at $a$ collects these directions. The proof is a limit argument along a sequence of points of $s$, in the same way as the proof of Fermat's theorem in Section 2.

The third form is the mean value theorem for a real function on a convex set of a normed space. Its proof restricts the function to a segment and applies the theorem of Lagrange. The values must be real numbers: for vector values only the mean value inequality of Section 2 holds.

### Definitions

**Definition (Derivative along a filter).** Let $\mathbb{K}$ be a nontrivially normed field, $F$ a normed space over $\mathbb{K}$, $f : \mathbb{K} \to F$, $f' \in F$, and $L$ a filter on $\mathbb{K} \times \mathbb{K}$. The function $f$ has the derivative $f'$ along $L$ if
$$f(x) - f(y) - (x - y) f' = o(x - y) \quad \text{as } (x, y) \to L.$$

This definition puts the usual derivatives into one form. The derivative at a point $a$ is the case $L = \mathcal{N}(a) \times \{a\}$: the second point is fixed at $a$ and the first point tends to $a$. The derivative within a set $s$ uses the neighbourhoods of $a$ in $s$ in place of $\mathcal{N}(a)$. The strict derivative at $a$ is the case where both points tend to $a$ together. So a lemma for the general form, such as the rule for sums, gives the rule for all the special cases at once.

::: mathlib
`HasDerivAtFilter` · `Mathlib.Analysis.Calculus.Deriv.Basic`

`HasDerivAtFilter f f' L` with `L : Filter (𝕜 × 𝕜)`. It is defined as `HasFDerivAtFilter` for the linear map $t \mapsto t f'$. Then `HasDerivAt f f' x` is the case `L = 𝓝 x ×ˢ pure x`, `HasDerivWithinAt f f' s x` the case `L = 𝓝[s] x ×ˢ pure x`, and `HasStrictDerivAt f f' x` the case `L = 𝓝 (x, x)`. The lemma `hasDerivAtFilter_iff_isLittleO` gives the little o form of the definition.

<?decl HasDerivAtFilter?>
:::

Two filters $L_1 \le L_2$ give a weaker statement for the smaller filter: a derivative along $L_2$ is a derivative along $L_1$. This is `HasDerivAtFilter.mono`. Since $\mathcal{N}(a) \times \{a\}$ is smaller than the filter of the neighbourhoods of $(a, a)$, a strict derivative at $a$ is a derivative at $a$. A derivative along $L \times \{a\}$ with $L$ smaller than $\mathcal{N}(a)$ also gives the continuity of $f$ along $L$ (`HasDerivAtFilter.tendsto_nhds`).

**Definition (Positive tangent cone).** Let $E$ be a real normed space, $s \subseteq E$ and $a \in E$. A vector $y \in E$ is in the positive tangent cone of $s$ at $a$ if there are numbers $c_n \ge 0$ and vectors $d_n \to 0$ with $a + d_n \in s$ for each $n$ and $c_n d_n \to y$.

A vector in the cone is a direction in which a point can move from $a$ and stay in $s$, at least in the limit. If the segment from $a$ to $a + y$ lies in $s$, then $y$ is in the cone: take $d_n = y/n$ and $c_n = n$. In Mathlib this is `mem_posTangentConeAt_of_segment_subset`. For $s = E$ the cone is all of $E$ (`posTangentConeAt_univ`). For $s = [0, 1] \subseteq \mathbb{R}$ and $a = 0$ the cone is $[0, \infty)$: each $d_n \ge 0$, so each $c_n d_n \ge 0$, and conversely each $y \ge 0$ is in the cone by the segment criterion.

The Mathlib definition `posTangentConeAt s a` is `tangentConeAt NNReal s a`. It says that $y$ is a cluster point of the vectors $c\,d$ with $c \ge 0$ and $a + d \in s$, as $d \to 0$. In a normed space this is the form with sequences above.

### Theorems and proofs

#### Extrema on a set

In this part $E$ is a real normed space, $s \subseteq E$, $a \in s$, and $f : E \to \mathbb{R}$. The point $a$ is a local maximum of $f$ on $s$ if $f(x) \le f(a)$ for all $x \in s$ near $a$.

**Proposition (Fermat's theorem for a maximum in a normed space).** If $f$ has a local maximum at $a$ and a Fréchet derivative $f'$ at $a$, then $f' = 0$.

*Proof.* This is the case of a maximum of Theorem (Fermat in a normed space) of Section 2. In short: for each $y \in E$, the function $t \mapsto f(a + ty)$ has a local maximum at $t = 0$ and the derivative $f'(y)$ there, so $f'(y) = 0$ by Fermat's theorem in one variable. $\square$

::: mathlib
`IsLocalMax.hasFDerivAt_eq_zero` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

`IsLocalMax f a → HasFDerivAt f f' a → f' = 0` with `f' : StrongDual ℝ E`. Mathlib proves the form for a minimum from the form on a set below with `s = univ`, since `posTangentConeAt_univ` says that the cone is all of `E`, and then applies it to `-f`.

<?decl IsLocalMax.hasFDerivAt_eq_zero?>
:::

**Proposition (Necessary condition for a maximum on a set).** Let $f$ have a local maximum on $s$ at $a$ and a Fréchet derivative $f'$ within $s$ at $a$. Let $y$ be in the positive tangent cone of $s$ at $a$.

1. Then $f'(y) \le 0$.
2. If $-y$ is also in the cone, then $f'(y) = 0$.

*Proof.* Take $c_n \ge 0$ and $d_n \to 0$ with $a + d_n \in s$ and $c_n d_n \to y$. Put $r_n = f(a + d_n) - f(a) - f'(d_n)$. The derivative within $s$ gives $|r_n| \le \varepsilon_n \|d_n\|$ with $\varepsilon_n \to 0$. For large $n$ the point $a + d_n$ is near $a$, so $f(a + d_n) \le f(a)$. Multiply by $c_n \ge 0$ and use the linearity of $f'$:
$$f'(c_n d_n) + c_n r_n = c_n\bigl(f(a + d_n) - f(a)\bigr) \le 0.$$
Here $|c_n r_n| \le \varepsilon_n \|c_n d_n\| \to 0 \cdot \|y\| = 0$, and $f'(c_n d_n) \to f'(y)$ because $f'$ is continuous. So $f'(y) \le 0$. For part 2, part 1 for $-y$ gives $-f'(y) = f'(-y) \le 0$. $\square$

::: mathlib
`IsLocalMaxOn.hasFDerivWithinAt_nonpos` · `Mathlib.Analysis.Calculus.LocalExtr.Basic`

Part 1, as `IsLocalMaxOn f s a → HasFDerivWithinAt f f' s a → y ∈ posTangentConeAt s a → f' y ≤ 0`. Part 2 is `IsLocalMaxOn.hasFDerivWithinAt_eq_zero`. For a minimum the inequality turns: `IsLocalMinOn.hasFDerivWithinAt_nonneg` and `IsLocalMinOn.hasFDerivWithinAt_eq_zero`.

<?decl IsLocalMaxOn.hasFDerivWithinAt_nonpos?>
:::

For $E = \mathbb{R}$, $s = [p, q]$ and a maximum at $a = p$, the cone is $[0, \infty)$, so part 1 says that $f'(p) \le 0$: a function that has a maximum at the left end point cannot increase at that point. At an interior point both $y = 1$ and $y = -1$ are in the cone, and part 2 gives $f'(a) = 0$, which is Fermat's theorem.

#### The mean value theorem on a convex set

**Theorem (Mean value theorem on a convex set).** Let $E$ be a real normed space, $s \subseteq E$ convex, and $f : E \to \mathbb{R}$ with a Fréchet derivative $f'(z)$ within $s$ at each $z \in s$. For $x, y \in s$ there is a point $z$ on the segment from $x$ to $y$ with
$$f(y) - f(x) = f'(z)(y - x).$$

*Proof idea.* For $x = y$ take $z = x$. Otherwise put $g(t) = f(x + t(y - x))$ for $t \in [0, 1]$. The segment lies in $s$ because $s$ is convex. By the chain rule, $g$ has the derivative $g'(t) = f'(x + t(y - x))(y - x)$ within $[0, 1]$, so $g$ is continuous on $[0, 1]$ and differentiable on $(0, 1)$. The mean value theorem of Lagrange gives $t \in (0, 1)$ with $g(1) - g(0) = g'(t)$. Take $z = x + t(y - x)$. $\square$

::: mathlib
`domain_mvt` · `Mathlib.Analysis.Calculus.Deriv.MeanValue`

The derivative is a map `f' : E → StrongDual ℝ E` with `HasFDerivWithinAt f (f' x) s x` for `x ∈ s`, and the conclusion is `∃ z ∈ segment ℝ x y, f y - f x = (f' z) (y - x)`. The values must be real: for vector values only the inequality of Section 2 holds.

<?decl domain_mvt?>
:::

### Examples

**Example (A maximum at an end point).** Let $f(x) = -x$ on $s = [0, 1]$. The maximum of $f$ on $s$ is at $a = 0$, and $f'(0) = -1 \ne 0$. The cone of $s$ at $0$ is $[0, \infty)$. Part 1 of Proposition (Necessary condition for a maximum on a set) asks $f'(0)\,y = -y \le 0$ for $y \ge 0$, which is true. Part 2 does not apply, because for $y \ne 0$ the vectors $y$ and $-y$ are not both in the cone. This shows why Fermat's theorem needs an interior point.

**Example (The tangent cone of a disk).** Let $s$ be the closed unit disk in $\mathbb{R}^2$ and $a = (1, 0)$. If $y_1 < 0$, then the segment from $a$ to $a + ty$ lies in $s$ for small $t > 0$, so $y$ is in the cone. Conversely, if $a + d_n \in s$, then $(1 + d_{n,1})^2 \le 1 - d_{n,2}^2 \le 1$, so $d_{n,1} \le 0$, and each $c_n d_n$ has a first coordinate $\le 0$. The cone is closed, so it is the half plane $\{y : y_1 \le 0\}$. The function $f(p) = p_1$ has its maximum on $s$ at $a$, with $f'(a)(y) = y_1$. Part 1 of Proposition (Necessary condition for a maximum on a set) gives $y_1 \le 0$ on the cone, which is true, and part 2 gives $f'(a)(y) = 0$ for the vectors $y = (0, y_2)$ of the tangent line.

**Example (The mean value theorem in the plane).** Let $f(p) = p_1^2 + p_2^2$ on $\mathbb{R}^2$, $x = (0, 0)$ and $y = (1, 1)$. The Fréchet derivative at $z$ is $f'(z)(v) = 2 z_1 v_1 + 2 z_2 v_2$. For $z = t(1, 1)$ on the segment, $f'(z)(y - x) = 4t$, and $f(y) - f(x) = 2$. So the point of the theorem is $z = (\tfrac12, \tfrac12)$.

**Example (A strict derivative along a filter).** Let $f(x) = x^2$ on $\mathbb{R}$ and $a \in \mathbb{R}$. Then
$$f(x) - f(y) - (x - y)\,2a = (x - y)(x + y - 2a),$$
and $x + y - 2a \to 0$ as $(x, y) \to (a, a)$. So $f$ has the derivative $2a$ along the filter of the neighbourhoods of $(a, a)$: this is the strict derivative of $f$ at $a$.

### The library around it

The derivative along a filter is in `Mathlib.Analysis.Calculus.Deriv.Basic`, with the Fréchet form `HasFDerivAtFilter` in `Mathlib.Analysis.Calculus.FDeriv.Defs`. The lemmas `hasDerivAtFilter_iff_isLittleO` and `hasDerivAtFilter_iff_tendsto` give the little o form and the form with a limit of quotients. The extrema on sets are in `Mathlib.Analysis.Calculus.LocalExtr.Basic`, with the positive tangent cone of `Mathlib.Analysis.Calculus.TangentCone.Defs`. The mean value theorem on a convex set is in `Mathlib.Analysis.Calculus.Deriv.MeanValue`, next to the theorems of Section 2.

- `IsLocalMaxOn.hasFDerivWithinAt_eq_zero`: part 2 of Proposition (Necessary condition for a maximum on a set).

The lemma `sub_mem_posTangentConeAt_of_segment_subset` gives `y - x` in the cone at `x` when the segment from `x` to `y` lies in `s`, which is the common way to produce a direction. The lemma `mem_posTangentConeAt_of_segment_subset` is the same statement for the segment from `x` to `x + y`.

Common errors of a learner:

- Expecting `f' = 0` at a maximum on a closed interval, when the maximum is at an end point.
- Applying `domain_mvt` to a function with values in $\mathbb{R}^2$: the equality fails there, as the curve $t \mapsto (\cos t, \sin t)$ on $[0, 2\pi]$ shows.

### Exercises

1. (A) Show that $f(x) = x^3$ has the strict derivative $3a^2$ at each $a \in \mathbb{R}$, by the factorization $x^3 - y^3 - 3a^2(x - y) = (x - y)(x^2 + xy + y^2 - 3a^2)$.
2. (B) Let $f(x) = x^2 \sin(1/x)$ for $x \ne 0$ and $f(0) = 0$. Show that $f$ has the derivative $0$ at $0$, but not the strict derivative $0$ at $0$. Hint: for $x \ne 0$ the derivative is $2x \sin(1/x) - \cos(1/x)$, which does not tend to $0$ as $x \to 0$. A strict derivative $0$ at $0$ makes the quotients $\frac{f(x) - f(y)}{x - y}$ small for all $x \ne y$ near $0$, and then $f'(x)$ is small for $x$ near $0$.
3. (B) Let $s = [0, 1]^2 \subseteq \mathbb{R}^2$ and $f(p) = p_1 + p_2$. Find the maximum of $f$ on $s$, compute the positive tangent cone of $s$ at that point, and check part 1 of Proposition (Necessary condition for a maximum on a set).
4. (B) Prove that the positive tangent cone of a set $s$ at $a$ is closed under multiplication by numbers $c \ge 0$.
5. (B) State and prove the form of Proposition (Necessary condition for a maximum on a set) for a minimum.
6. (B) Let $s \subseteq E$ be convex and open, and let $f : E \to \mathbb{R}$ have the Fréchet derivative $0$ at each point of $s$. Use Theorem (Mean value theorem on a convex set) to prove that $f$ is constant on $s$.
7. (C) Let $s$ be the closed unit ball of a real inner product space $E$, let $v \ne 0$, and let $f(p) = \langle v, p \rangle$. The maximum of $f$ on $s$ is at $a = v / \|v\|$. Show that the positive tangent cone of $s$ at $a$ is the half space $\{y : \langle a, y \rangle \le 0\}$, and that $y$ and $-y$ are both in the cone exactly when $y$ is orthogonal to $a$. Check both parts of Proposition (Necessary condition for a maximum on a set), and compare with the method of Lagrange multipliers.

### Notes and history

The positive tangent cone is also called the contingent cone or the Bouligand cone. The necessary condition for an extremum on a set is the first step of the theory of optimization with constraints, which continues with the conditions of Karush, Kuhn and Tucker. The strict derivative appears in the inverse function theorem of Volume 17: a function with a strict derivative $f'(a) \ne 0$ is invertible near $a$. The mean value theorem on a convex set is the form of the theorem of Lagrange that most books on calculus in several variables state.

### Reference

<?reference?>
