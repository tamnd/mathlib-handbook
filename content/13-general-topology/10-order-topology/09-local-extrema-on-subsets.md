---
title: Local extrema on subsets
kind: theory
modules:
  - Mathlib.Topology.Order.LocalExtr
  - Mathlib.Topology.Order.OrderClosedExtr
explains:
  E2: [IsExtrOn.isLocalExtrOn, IsExtrOn.isLocalExtr, IsLocalExtr.isLocalExtrOn, IsLocalExtrOn.mono, IsLocalExtrOn.inter, IsLocalExtrOn.isLocalExtr, isLocalMin_of_anti_mono]
  E1: auto
lower:
  IsExtrOn.isLocalExtrOn: "a direct consequence of the definitions: the filter of a point within a set is finer than the principal filter of the set"
  IsExtrOn.isLocalExtr: "the composition of IsExtrOn.isLocalExtrOn and IsLocalExtrOn.isLocalExtr, a step toward the Fermat theorem for an extremum on a neighbourhood"
  IsLocalExtr.isLocalExtrOn: "the restriction of a local extremum to a set, the form of IsLocalExtrOn.mono for the whole space"
  IsLocalExtrOn.mono: "the monotony of IsLocalExtrOn in the set, from the monotony of the filter nhdsWithin"
  IsLocalExtrOn.inter: "the special case of IsLocalExtrOn.mono for the subset s ∩ t"
  IsLocalExtrOn.isLocalExtr: "the extremum form of IsLocalMinOn.isLocalMin of Section 4: a set that is a neighbourhood gives a local extremum"
  isLocalMin_of_anti_mono: "the dual of isLocalMax_of_mono_anti of Section 4, by the order dual of the target"
families: []
requires: [V04, V13.C01, V13.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Local extrema on subsets

### Overview

The Fermat theorem of calculus says that the derivative vanishes at a local extremum in the interior of an interval. A student applies it in two steps. First, the student finds an extremum of $f$ on a set $s$, often a compact interval. Second, the student checks that the point is interior, so that the extremum on $s$ is a local extremum of $f$ on the whole space. Only the second kind of extremum gives a vanishing derivative. This section proves the small results that connect the two kinds of extrema.

The results form a chain. A global extremum on $s$ is a local extremum on $s$. A local extremum on $s$ stays a local extremum on each smaller set. A local extremum on $s$ is a local extremum on the whole space when $s$ is a neighbourhood of the point. The last result of the section gives a test for a local minimum from monotony on the two sides of a point, with no derivative.

Section 4 of this chapter describes the definitions and the algebra of local extrema. This section gives the proofs. It uses the neighbourhood filters of Chapter 2 and the order-closed topologies of Section 1.

### Definitions

Let $X$ be a topological space, let $\beta$ be a preorder, let $f : X \to \beta$, let $s \subseteq X$ and let $a \in X$. The filter of $a$ within $s$ is $\mathcal{N}_s(a) = \{ V : V \supseteq U \cap s \text{ for some neighbourhood } U \text{ of } a \}$. A set is in this filter if it contains all points of $s$ near $a$.

**Definition (Extrema on a set).** The function $f$ has a minimum on $s$ at $a$ if $f(a) \le f(x)$ for all $x \in s$. It has a local minimum on $s$ at $a$ if there is a neighbourhood $U$ of $a$ with $f(a) \le f(x)$ for all $x \in U \cap s$. It has a local minimum at $a$ if it has a local minimum on $X$ at $a$. The maxima are the same with $f(x) \le f(a)$. An extremum is a minimum or a maximum.

In the library these are `IsMinOn f s a`, `IsLocalMinOn f s a` and `IsLocalMin f a`, and the extremum forms are `IsExtrOn`, `IsLocalExtrOn` and `IsLocalExtr`. Each of them says that $f(a) \le f(x)$ eventually along a filter: the principal filter of $s$, the filter $\mathcal{N}_s(a)$ and the neighbourhood filter $\mathcal{N}(a)$. So each result of this section is a comparison of two filters.

Note that $a$ need not be in $s$. If $a \notin \overline{s}$, then some neighbourhood of $a$ does not meet $s$, and each function has a local minimum and a local maximum on $s$ at $a$.

### Theorems and proofs

The first two results go from a global statement to a local one.

**Lemma.** If $f$ has an extremum on $s$ at $a$, then $f$ has a local extremum on $s$ at $a$.

*Proof.* Take a minimum. The inequality $f(a) \le f(x)$ holds for all $x \in s$, so it holds for all $x \in U \cap s$ with $U = X$. The case of a maximum is the same. $\square$

::: mathlib
`IsExtrOn.isLocalExtrOn` · `Mathlib.Topology.Order.LocalExtr`

The lemma for `IsExtrOn f s a`, with no hypothesis on `a`. The forms for minima and maxima are `IsMinOn.isLocalMinOn` and `IsMaxOn.isLocalMaxOn`.

<?decl IsExtrOn.isLocalExtrOn?>
:::

**Lemma.** If $f$ has a local extremum at $a$, then $f$ has a local extremum on $s$ at $a$, for each set $s$.

*Proof.* Take a local minimum, with a neighbourhood $U$ of $a$ on which $f \ge f(a)$. Then $f \ge f(a)$ on $U \cap s \subseteq U$. $\square$

::: mathlib
`IsLocalExtr.isLocalExtrOn` · `Mathlib.Topology.Order.LocalExtr`

The lemma with the set `s` as an explicit argument. The proof in the library is one line: the filter $\mathcal{N}_s(a)$ is $\mathcal{N}(a) \sqcap \mathcal{P}(s)$, so it is finer than $\mathcal{N}(a)$.

<?decl IsLocalExtr.isLocalExtrOn?>
:::

The next two results make the set smaller.

**Lemma.** Let $s \subseteq t$. If $f$ has a local extremum on $t$ at $a$, then $f$ has a local extremum on $s$ at $a$.

*Proof.* Take a local minimum, with a neighbourhood $U$ of $a$ on which $f \ge f(a)$ on $U \cap t$. Since $U \cap s \subseteq U \cap t$, the same inequality holds on $U \cap s$. $\square$

::: mathlib
`IsLocalExtrOn.mono` · `Mathlib.Topology.Order.LocalExtr`

The lemma with the hypothesis `s ⊆ t`. The forms for minima and maxima are `IsLocalMinOn.mono` and `IsLocalMaxOn.mono`.

<?decl IsLocalExtrOn.mono?>
:::

**Corollary.** If $f$ has a local extremum on $s$ at $a$, then $f$ has a local extremum on $s \cap t$ at $a$, for each set $t$.

*Proof.* Apply the last lemma to $s \cap t \subseteq s$. $\square$

::: mathlib
`IsLocalExtrOn.inter` · `Mathlib.Topology.Order.LocalExtr`

The corollary with `t` as an explicit argument. It is useful when a second condition, such as positivity, cuts the domain.

<?decl IsLocalExtrOn.inter?>
:::

The next result is the converse direction. It is the step that the Fermat theorem needs.

**Proposition.** Let $s$ be a neighbourhood of $a$. If $f$ has a local extremum on $s$ at $a$, then $f$ has a local extremum at $a$.

*Proof.* Take a local minimum, with a neighbourhood $U$ of $a$ on which $f \ge f(a)$ on $U \cap s$. The intersection of two neighbourhoods of $a$ is a neighbourhood of $a$. So $U \cap s$ is a neighbourhood of $a$, and $f \ge f(a)$ on it. $\square$

::: mathlib
`IsLocalExtrOn.isLocalExtr` · `Mathlib.Topology.Order.LocalExtr`

The proposition with the hypothesis `s ∈ nhds a`. In the language of filters, $\mathcal{N}_s(a) = \mathcal{N}(a)$ when $s \in \mathcal{N}(a)$. The forms for minima and maxima are `IsLocalMinOn.isLocalMin` and `IsLocalMaxOn.isLocalMax`, and Section 4 describes them.

<?decl IsLocalExtrOn.isLocalExtr?>
:::

**Corollary.** Let $s$ be a neighbourhood of $a$. If $f$ has an extremum on $s$ at $a$, then $f$ has a local extremum at $a$.

*Proof.* The first lemma gives a local extremum on $s$ at $a$, and the proposition gives a local extremum at $a$. $\square$

::: mathlib
`IsExtrOn.isLocalExtr` · `Mathlib.Topology.Order.LocalExtr`

The corollary with the hypothesis `s ∈ nhds a`. With an open interval $s = (b, c)$ that contains $a$, it turns an extremum on $(b, c)$ into a local extremum, as in the proof of the Rolle theorem in Section 4.

<?decl IsExtrOn.isLocalExtr?>
:::

The last result is a test for a local minimum on a linear order. It replaces the sign test of the first derivative by monotony.

**Proposition.** Let $X$ be a linear order with an order-closed topology, let $a < b < c$ in $X$, and let $f : X \to \beta$. If $f$ is antitone on $(a, b]$ and monotone on $[b, c)$, then $f$ has a local minimum at $b$.

*Proof.* The set $(a, c)$ is open, since it is the intersection of the complements of the closed rays $(-\infty, a]$ and $[c, \infty)$ (Section 1). It contains $b$, so it is a neighbourhood of $b$. Let $x \in (a, c)$. If $x \le b$, then $x \in (a, b]$, and antitony gives $f(b) \le f(x)$. If $b \le x$, then $x \in [b, c)$, and monotony gives $f(b) \le f(x)$. The order is linear, so one of the two cases holds. So $f(b) \le f(x)$ on the neighbourhood $(a, c)$. $\square$

::: mathlib
`isLocalMin_of_anti_mono` · `Mathlib.Topology.Order.OrderClosedExtr`

The proposition with `[LinearOrder α] [OrderClosedTopology α]`, the hypotheses `a < b`, `b < c`, `AntitoneOn f (Set.Ioc a b)` and `MonotoneOn f (Set.Ico b c)`. Its dual for maxima is `isLocalMax_of_mono_anti`, which Section 4 describes.

<?decl isLocalMin_of_anti_mono?>
:::

The hypotheses $a < b$ and $b < c$ are needed. If $b$ is the largest element of $X$, there is no $c$, and the test gives nothing on the right side of $b$.

### Examples

**Example (An interior minimum).** Let $f(x) = x^2$ on $s = [-1, 2] \subseteq \mathbb{R}$. Then $f$ has a minimum on $s$ at $0$, since $x^2 \ge 0$. The set $s$ contains $(-1, 2)$, an open set that contains $0$, so $s$ is a neighbourhood of $0$. By the corollary, $f$ has a local minimum at $0$ on all of $\mathbb{R}$. The Fermat theorem of Volume 15 then gives $f'(0) = 0$, and indeed $f'(0) = 0$.

**Example (An extremum at an end point).** Let $f(x) = x$ on $s = [0, 1]$. Then $f$ has a minimum on $s$ at $0$, and so a local minimum on $s$ at $0$ by the first lemma. But $f$ has no local minimum at $0$ on $\mathbb{R}$: each neighbourhood of $0$ contains a point $-\varepsilon < 0$ with $f(-\varepsilon) < f(0)$. The set $s$ is not a neighbourhood of $0$, so the proposition does not apply. The derivative $f'(0) = 1$ is not zero, so the Fermat theorem needs the interior point.

**Example (The monotony test with no derivative).** Let $f(x) = |x|$ on $\mathbb{R}$. It is antitone on $(-1, 0]$ and monotone on $[0, 1)$. By the last proposition, $f$ has a local minimum at $0$. The function has no derivative at $0$, so the sign test of the first derivative does not apply, but the monotony test does. In the same way, $g(x) = -|x|^{1/3}$ is monotone on $(-1, 0]$ and antitone on $[0, 1)$, and `isLocalMax_of_mono_anti` gives a local maximum at $0$.

**Example (Restriction to a smaller set).** Let $f(x, y) = x^2 - y^2$ on $\mathbb{R}^2$. The origin is not a local minimum, since $f(0, y) = -y^2 < 0$ for $y \ne 0$. On the line $t = \{ y = 0 \}$, $f(x, 0) = x^2 \ge 0$, so $f$ has a minimum on $t$ at the origin, and a local minimum on $t$ by the first lemma. By the corollary to the monotony lemma, $f$ has a local minimum on $t \cap s$ at the origin for each set $s$, for example on the segment $t \cap [-1, 1]^2$. The line $t$ is not a neighbourhood of the origin, so the proposition does not give a local minimum on $\mathbb{R}^2$, and none exists.

### The library around it

The module `Mathlib.Topology.Order.LocalExtr` defines the six predicates of local extrema and proves the comparison results of this section. Each result comes in three forms, for minima, maxima and extrema, with the same proof. The names follow one pattern: `IsMinOn.isLocalMinOn`, `IsMaxOn.isLocalMaxOn` and `IsExtrOn.isLocalExtrOn`; `IsLocalMin.isLocalMinOn`, `IsLocalMax.isLocalMaxOn` and `IsLocalExtr.isLocalExtrOn`.

- `IsExtrOn.isLocalExtrOn`: an extremum on a set is a local extremum on the set.
- `IsExtrOn.isLocalExtr`: an extremum on a neighbourhood of the point is a local extremum.
- `IsLocalExtr.isLocalExtrOn`: a local extremum is a local extremum on each set.
- `IsLocalExtrOn.mono`: a local extremum on $t$ is a local extremum on each subset of $t$.
- `IsLocalExtrOn.inter`: a local extremum on $s$ is a local extremum on $s \cap t$.
- `IsLocalExtrOn.isLocalExtr`: a local extremum on a neighbourhood of the point is a local extremum.
- `isLocalMin_of_anti_mono`: antitony on the left and monotony on the right give a local minimum.

The module `Mathlib.Topology.Order.OrderClosedExtr` holds the monotony test, in its two forms. The Fermat theorem itself needs derivatives, and Volume 15 treats it.

### Exercises

1. (A) Prove that a function on $\mathbb{R}$ that is constant near $a$ has both a local minimum and a local maximum at $a$.
2. (A) Let $s \subseteq X$ and $a \notin \overline{s}$. Show that each $f$ has a local extremum on $s$ at $a$.
3. (A) Show that $f(x) = x^3$ has no local extremum at $0$, and that it has a local minimum on $[0, \infty)$ at $0$.
4. (B) Let $f : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, 1]$. Show that if $f$ has its maximum on $[0, 1]$ at a point $c \in (0, 1)$, then $f$ has a local maximum at $c$.
5. (B) Let $f : \mathbb{R} \to \mathbb{R}$ be antitone on $(a, b]$ and monotone on $[b, c)$, with $a < b < c$. Deduce that $f$ has a local minimum at $b$ from `isLocalMax_of_mono_anti` applied to $-f$.
6. (B) Give a function $f : \mathbb{R} \to \mathbb{R}$ with a local minimum at $0$ that is not antitone on any interval $(a, 0]$ with $a < 0$.
7. (C) Let $K \subseteq \mathbb{R}^n$ be compact, and let $f : \mathbb{R}^n \to \mathbb{R}$ be continuous. Suppose that the maximum of $f$ on $K$ is larger than the maximum of $f$ on the boundary of $K$. Show that $f$ has a local maximum at a point of the interior of $K$.

### Notes and history

The extrema on a set and the local extrema are standard in each course of analysis, for example in Rudin, *Principles of Mathematical Analysis*, Chapter 5, where they prepare the mean value theorem. The monotony test is the form of the first derivative test that needs only the order. The library states all these notions through filters, so one proof covers the global, the local and the relative case.

### Reference

<?reference?>
