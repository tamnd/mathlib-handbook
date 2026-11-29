---
title: "Maps on a set: injectivity, inverses and restrictions"
kind: theory
modules:
  - Mathlib.Data.Set.Operations
  - Mathlib.Data.Set.Image
explains:
  E3: [Set.InjOn]
  E2: [Set.LeftInvOn, Set.RightInvOn, Set.InvOn, Set.MapsTo.restrict, Set.restrictPreimage]
  E1: auto
lower:
  Set.LeftInvOn: "a predicate of the API of Set.InjOn: a left inverse on a set makes the map injective there, by Set.LeftInvOn.injOn"
  Set.RightInvOn: "the predicate Set.LeftInvOn with the two maps exchanged; with Set.MapsTo it gives Set.SurjOn, by Set.RightInvOn.surjOn"
  Set.InvOn: "the conjunction of Set.LeftInvOn and Set.RightInvOn; with two Set.MapsTo hypotheses it gives Set.BijOn, by Set.InvOn.bijOn"
  Set.MapsTo.restrict: "the map between subtypes that a proof of Set.MapsTo gives; Set.MapsTo.restrict_inj relates it to Set.InjOn"
  Set.restrictPreimage: "the special case of Set.MapsTo.restrict for a preimage and its target, by Set.mapsTo_preimage"
families: []
requires: [V01.C02, V01.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Maps on a set: injectivity, inverses and restrictions

### Overview

A function is often studied only on a part of its domain. The map $x \mapsto x^2$ on $\mathbb{R}$ is not injective, because $(-1)^2 = 1^2$. On the half line $[0, \infty)$ it is injective, and the square root is its inverse there. A textbook says "$f$ is injective on $s$" and "$g$ is an inverse of $f$ on $s$". This section makes these phrases precise.

Mathlib keeps the function $f : \alpha \to \beta$ on the whole type and adds the set as an argument of a predicate. So `Set.InjOn f s` says that $f$ is injective on $s$, and `Set.LeftInvOn g f s` says that $g$ undoes $f$ on $s$. The other way is to restrict $f$ to a map between the types of two sets. The two ways give the same notion, and the first theorem of the section proves this. The predicates are easier to use in proofs, because they need no subtypes. The restrictions are needed when a result about functions between types must apply, for example a result about bijections between finite types.

The main definition is injectivity on a set. The theorems show how the inverses on sets give injectivity, surjectivity and bijectivity on sets, and how an injective map acts on intersections of images. The section ends with three small facts about the image of a nonempty set, of a set with at most one element and of a set with two distinct elements. Section 5 of this chapter gives the full API of these predicates in the library.

### Definitions

In this section $f : \alpha \to \beta$ and $g : \beta \to \alpha$ are functions, and $s \subseteq \alpha$ and $t \subseteq \beta$ are sets.

**Definition (Injective on a set).** The map $f$ is *injective on* $s$ when for all $x, y \in s$, $f(x) = f(y)$ implies $x = y$.

The definition looks only at the points of $s$. A map can be injective on many sets and not on the whole type. The first properties follow at once from the definition.

1. If $f$ is injective, then $f$ is injective on each set.
2. If $f$ is injective on $t$ and $s \subseteq t$, then $f$ is injective on $s$.
3. Each map is injective on $\emptyset$ and on each singleton $\{a\}$.
4. If $a \notin s$, then $f$ is injective on $s \cup \{a\}$ if and only if $f$ is injective on $s$ and $f(a) \notin f(s)$.

For the last property, a pair of points of $s \cup \{a\}$ with the same value lies in $s$, or contains $a$. The first case is injectivity on $s$. In the second case the pair is $a$ and some $x \in s$ with $f(x) = f(a)$, and this is excluded exactly when $f(a) \notin f(s)$. This rule lets a proof check injectivity on a finite set one point at a time.

::: mathlib
`Set.InjOn` · `Mathlib.Data.Set.Operations`

`Set.InjOn f s` unfolds to `∀ ⦃a₁⦄, a₁ ∈ s → ∀ ⦃a₂⦄, a₂ ∈ s → f a₁ = f a₂ → a₁ = a₂`. The four properties above are `Set.injOn_of_injective`, `Set.InjOn.mono`, `Set.injOn_empty` with `Set.injOn_singleton`, and `Set.injOn_insert`. The map stays a function on the whole type `α`, so no subtype appears in the statement.

<?decl Set.InjOn?>
:::

**Definition (Maps to).** The map $f$ *maps* $s$ *to* $t$ when $f(x) \in t$ for each $x \in s$, that is, $f(s) \subseteq t$. In Mathlib this is `Set.MapsTo f s t`.

**Definition (Inverses on sets).** The map $g$ is a *left inverse of $f$ on $s$* when $g(f(x)) = x$ for each $x \in s$. It is a *right inverse of $f$ on $t$* when $f(g(y)) = y$ for each $y \in t$. It is an *inverse of $f$ on $s$ and $t$* when it is a left inverse on $s$ and a right inverse on $t$.

A right inverse of $f$ on $t$ is a left inverse of $g$ on $t$, with the roles of the two maps exchanged. So the second notion is a special case of the first one. The inverse on two sets does not say that $f$ maps $s$ to $t$. That is a separate hypothesis in the theorems below.

::: mathlib
`Set.LeftInvOn` · `Mathlib.Data.Set.Operations`

`Set.LeftInvOn g f s` is `∀ ⦃x⦄, x ∈ s → g (f x) = x`. The left inverse comes first in the arguments, as in the composition $g \circ f$.

<?decl Set.LeftInvOn?>
:::

::: mathlib
`Set.RightInvOn` · `Mathlib.Data.Set.Operations`

`Set.RightInvOn g f t` is an abbreviation of `Set.LeftInvOn f g t`, as in the remark above. So each lemma about left inverses applies to right inverses.

<?decl Set.RightInvOn?>
:::

::: mathlib
`Set.InvOn` · `Mathlib.Data.Set.Operations`

`Set.InvOn g f s t` is the conjunction `Set.LeftInvOn g f s ∧ Set.RightInvOn g f t`. The lemma `Set.InvOn.symm` exchanges the roles of $f$ and $g$.

<?decl Set.InvOn?>
:::

**Definition (Restriction).** Let $f$ map $s$ to $t$. The *restriction* of $f$ is the map $f_{s,t} : s \to t$ between the types of the two sets, with $f_{s,t}(x) = f(x)$. For each $t$, the map $f$ maps the preimage $f^{-1}(t)$ to $t$, so it has a restriction $f^{-1}(t) \to t$.

The restriction is a map between types. So the usual notions of injective, surjective and bijective maps apply to it, and the next theorem compares them with the predicates on sets.

::: mathlib
`Set.MapsTo.restrict` · `Mathlib.Data.Set.Operations`

`Set.MapsTo.restrict f s t h` takes the proof `h : Set.MapsTo f s t` as an argument and gives a map `↥s → ↥t`. Its value is `Set.MapsTo.val_restrict_apply`: the coercion of the value is `f x`.

<?decl Set.MapsTo.restrict?>
:::

::: mathlib
`Set.restrictPreimage` · `Mathlib.Data.Set.Operations`

`Set.restrictPreimage t f : ↥(f ⁻¹' t) → ↥t` is the restriction for the preimage. It needs no proof argument, because `Set.mapsTo_preimage` gives the proof. The lemmas `Set.restrictPreimage_injective` and `Set.restrictPreimage_surjective` pass injectivity and surjectivity of `f` to it.

<?decl Set.restrictPreimage?>
:::

### Theorems and proofs

**Theorem (Injectivity of the restriction).** Let $f$ map $s$ to $t$. Then the restriction $f_{s,t} : s \to t$ is injective if and only if $f$ is injective on $s$.

*Proof.* An element of the type $s$ is a point $x \in s$, and two elements are equal when their points are equal. The value $f_{s,t}(x)$ is the point $f(x)$ of $t$, so $f_{s,t}(x) = f_{s,t}(y)$ holds if and only if $f(x) = f(y)$. So both conditions say: for $x, y \in s$, $f(x) = f(y)$ implies $x = y$. $\square$

In Mathlib this is `Set.MapsTo.restrict_inj`. The form for surjectivity is `Set.MapsTo.restrict_surjective_iff`: the restriction is surjective if and only if $t \subseteq f(s)$.

**Theorem (Left inverses and injectivity).** If $g$ is a left inverse of $f$ on $s$, then $f$ is injective on $s$. Conversely, if $\alpha$ is not empty and $f$ is injective on $s$, then $f$ has a left inverse on $s$.

*Proof.* Let $g$ be a left inverse on $s$, and let $x, y \in s$ with $f(x) = f(y)$. Then $x = g(f(x)) = g(f(y)) = y$.

For the converse, fix a point $a_0 \in \alpha$. Define $g(y)$ for $y \in \beta$ as follows. If $y = f(x)$ for some $x \in s$, choose such an $x$ and put $g(y) = x$. Otherwise put $g(y) = a_0$. Let $x \in s$. Then $y = f(x)$ is in the first case, so $g(y) = x'$ for some $x' \in s$ with $f(x') = f(x)$. Injectivity on $s$ gives $x' = x$, so $g(f(x)) = x$. $\square$

The point $a_0$ is needed. If $\alpha$ is empty and $\beta$ is not, then no map $\beta \to \alpha$ exists, but each map is injective on the empty set. In Mathlib the two parts are `Set.LeftInvOn.injOn` and `Set.InjOn.leftInvOn_invFunOn`. The map $g$ of the proof is `Function.invFunOn f s`, defined with a choice.

**Theorem (Right inverses and surjectivity).** If $g$ is a right inverse of $f$ on $t$ and $g$ maps $t$ to $s$, then $t \subseteq f(s)$.

*Proof.* Let $y \in t$. Then $g(y) \in s$, and $f(g(y)) = y$. So $y$ is the image of the point $g(y)$ of $s$. $\square$

**Theorem (Inverses and bijections).** Let $g$ be an inverse of $f$ on $s$ and $t$. If $f$ maps $s$ to $t$ and $g$ maps $t$ to $s$, then $f$ is a bijection from $s$ to $t$: it maps $s$ to $t$, it is injective on $s$, and $t \subseteq f(s)$.

*Proof.* The first condition is a hypothesis. The second one follows from the left inverse on $s$, by the theorem on left inverses. The third one follows from the right inverse on $t$ and the hypothesis that $g$ maps $t$ to $s$, by the theorem on right inverses. $\square$

In Mathlib the last two theorems are `Set.RightInvOn.surjOn` and `Set.InvOn.bijOn`. A bijection on sets gives an equivalence of the two types, `Set.BijOn.equiv`.

**Theorem (Images of an intersection).** Let $f$ be injective on $u$, and let $s, t \subseteq u$. Then $f(s \cap t) = f(s) \cap f(t)$.

*Proof.* The inclusion $f(s \cap t) \subseteq f(s) \cap f(t)$ holds for each map, by Section 1. For the other inclusion, let $z \in f(s) \cap f(t)$. Then $z = f(x)$ with $x \in s$, and $z = f(y)$ with $y \in t$. Both $x$ and $y$ lie in $u$, and $f(x) = f(y)$, so $x = y$. Thus $x \in s \cap t$ and $z \in f(s \cap t)$. $\square$

Section 1 shows that the inclusion can be strict for a map that is not injective. The theorem says that injectivity on a set that contains $s$ and $t$ is enough for the equality. In Mathlib this is `Set.InjOn.image_inter`.

**Proposition (Images of small and large sets).** Let $s \subseteq \alpha$.

1. If $s$ is nonempty, then $f(s)$ is nonempty.
2. If $s$ has at most one element, then $f(s)$ has at most one element.
3. If $s$ has two distinct elements and $f$ is injective, then $f(s)$ has two distinct elements.

*Proof.* For 1, a point $x \in s$ gives the point $f(x) \in f(s)$. For 2, let $f(x), f(y) \in f(s)$ with $x, y \in s$. Then $x = y$, so $f(x) = f(y)$. For 3, let $x \ne y$ in $s$. Then $f(x)$ and $f(y)$ lie in $f(s)$, and $f(x) \ne f(y)$ because $f$ is injective. $\square$

In Mathlib the three parts are `Set.Nonempty.image`, `Set.Subsingleton.image` and `Set.Nontrivial.image`, and Section 1 lists them. The form with "if and only if" of the first part is `Set.image_nonempty`. The variant `Set.Nontrivial.image_of_injOn` of the third part asks only that $f$ is injective on $s$, which is all that the proof uses.

### Examples

**Example (Squaring on the half line).** Let $f(x) = x^2$ on $\mathbb{R}$, and let $s = [0, \infty)$. The map is not injective on $\mathbb{R}$, since $f(-1) = f(1)$. It is injective on $s$. Let $x, y \ge 0$ with $x^2 = y^2$. Then $(x - y)(x + y) = 0$. If $x + y = 0$, then $x = y = 0$, since both are at least $0$. Otherwise $x - y = 0$. In both cases $x = y$. The square root $g(y) = \sqrt{y}$ is an inverse of $f$ on $s$ and $s$: $\sqrt{x^2} = x$ for $x \ge 0$, and $(\sqrt{y})^2 = y$ for $y \ge 0$. Both maps send $s$ to $s$. By the theorem on inverses, $f$ is a bijection from $s$ to $s$.

**Example (Remainders).** Let $f : \mathbb{Z} \to \mathbb{Z}$ send $n$ to its remainder on division by $3$, in $\{0, 1, 2\}$. Then $f$ is injective on $\{0, 1, 2\}$, because the three values $0, 1, 2$ are distinct. It is not injective on $\{0, 1, 2, 4\}$. The rule for an insertion shows this at once: $4 \notin \{0, 1, 2\}$, and $f(4) = 1$ lies in $f(\{0, 1, 2\}) = \{0, 1, 2\}$. The set $\{0, 4, 8\}$ is another set on which $f$ is injective, since the values are $0, 1, 2$.

**Example (A restriction to a preimage).** Let $f : \mathbb{Z} \to \mathbb{Z}$ be $f(n) = 2n$, and let $t = \{0, 1, 2, 3, 4\}$. Then $f^{-1}(t) = \{0, 1, 2\}$, because $2n \in t$ exactly for $n = 0, 1, 2$. The restriction $f^{-1}(t) \to t$ sends $0, 1, 2$ to $0, 2, 4$. It is injective, because $f$ is injective. It is not surjective, because $1$ and $3$ are not values of $f$. So the restriction to a preimage keeps injectivity, but its surjectivity needs $t$ to lie in the range of $f$.

**Counterexample (A constant map).** Let $f : \mathbb{N} \to \mathbb{N}$ be the constant map with value $0$, and let $s = \{1, 2\}$. Then $s$ has two distinct elements, but $f(s) = \{0\}$ has one. So the third part of the proposition needs the injectivity of $f$, or at least injectivity on $s$.

### The library around it

- `Set.InjOn`: the predicate "injective on a set". Its API is in `Mathlib.Data.Set.Function`: `Set.InjOn.comp` for a composition, `Set.InjOn.image_eq_image_iff` for the images of two subsets, `Set.InjOn.bijOn_image` for the bijection onto the image, and `Set.InjOn.ncard_image` for the number of elements of the image.
- `Set.LeftInvOn`: the left inverse on a set, with `Set.LeftInvOn.injOn`, `Set.LeftInvOn.mono` and `Set.LeftInvOn.comp`.
- `Set.RightInvOn`: the right inverse on a set, with `Set.RightInvOn.surjOn` and `Set.SurjOn.rightInvOn_invFunOn`, the right inverse that a choice gives for a surjection on sets.
- `Set.InvOn`: the inverse on two sets, with `Set.InvOn.bijOn`, `Set.InvOn.symm` and `Set.InvOn.mono`.
- `Set.MapsTo.restrict`: the restriction between the types of two sets, with `Set.MapsTo.restrict_inj` and `Set.MapsTo.restrict_surjective_iff`.
- `Set.restrictPreimage`: the restriction to a preimage, with `Set.restrictPreimage_injective`, `Set.restrictPreimage_surjective` and `Set.range_restrictPreimage`.

### Exercises

1. (A) Show that $x \mapsto x^2$ on $\mathbb{Z}$ is injective on $\{0, 1, 2, 3\}$ and not on $\{-1, 0, 1\}$.
2. (A) Let $f$ be injective on $s$ and let $g$ be injective on $t$, with $f(s) \subseteq t$. Prove that $g \circ f$ is injective on $s$.
3. (A) Let $g$ be a left inverse of $f$ on $s$. Prove that $g(f(s)) = s$.
4. (B) Give a map $f : \mathbb{N} \to \mathbb{N}$ and a set $t$ such that $f$ is not injective, but the restriction $f^{-1}(t) \to t$ is injective.
5. (B) Let $f$ be injective on $s$ and let $s_1, s_2 \subseteq s$. Prove that $f(s_1) = f(s_2)$ implies $s_1 = s_2$. Give a counterexample when $f$ is not injective on $s$.
6. (C) Let $s$ be a finite set and let $f$ map $s$ to $s$. Prove that $f$ is injective on $s$ if and only if $f(s) = s$. Hint: use the restriction $f_{s,s}$ and the result of Chapter 4, Section 2 on self-maps of a finite type.

### Notes and history

Textbooks of analysis use maps that are injective on a set all the time: the inverse function theorem gives a set on which a map is injective, and the substitution rule for integrals uses a map that is injective on the domain of integration. The predicates of this section let Mathlib state these results with a map on the whole space, which avoids subtypes in the statements.

### Reference

<?reference?>
