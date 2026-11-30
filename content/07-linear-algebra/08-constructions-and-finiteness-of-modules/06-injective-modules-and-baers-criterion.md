---
title: Injective modules and Baer's criterion
kind: theory
modules:
  - Mathlib.Algebra.Module.Injective
explains:
  E3: [Module.Injective, Module.Baer.injective]
  E2: [Module.Baer]
  E1: auto
lower:
  Module.Baer: "the hypothesis of Baer's criterion Module.Baer.injective, an extension property for ideals only; Module.Baer.iff_injective shows that it is equivalent to Module.Injective"
families: []
requires: [V05, V06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Injective modules and Baer's criterion

### Overview

A projective module is a module from which each map lifts along each surjection. An injective module is the dual notion: each map into it extends along each injective map. Injective modules are the targets of the injective resolutions of homological algebra, and they give the right derived functors such as $\operatorname{Ext}$. The definition quantifies over all pairs of modules, so it is hard to check directly. Baer's criterion reduces the test to the ideals of the ring: a module $Q$ is injective if each linear map from an ideal $I$ of $R$ to $Q$ extends to $R$. This section defines injective modules, proves Baer's criterion with Zorn's lemma, and uses it to find the injective modules over $\mathbb{Z}$ and over a field. Section 4 of this chapter treats projective modules and the character module $\operatorname{Hom}(M, \mathbb{Q}/\mathbb{Z})$, which gives enough injective modules.

In this section $R$ is a ring, not necessarily commutative, and an ideal of $R$ is a left ideal, that is, a submodule of $R$ as a module over itself.

### Definitions

**Definition (Injective module).** An $R$-module $Q$ is injective if for each injective linear map $f : X \to Y$ and each linear map $g : X \to Q$ there is a linear map $h : Y \to Q$ with $h \circ f = g$.

::: mathlib
`Module.Injective` · `Mathlib.Algebra.Module.Injective`

The class `Module.Injective R Q` states the extension property for modules $X$ and $Y$ in the universe of $Q$. The form for modules in all universes is `Module.Injective.extension_property`. The class needs a ring, not only a semiring.

<?decl Module.Injective?>
:::

The definition says that $\operatorname{Hom}(-, Q)$ turns injective maps into surjective maps. Since $\operatorname{Hom}(-, Q)$ is always left exact, $Q$ is injective exactly when $\operatorname{Hom}(-, Q)$ is exact. The first properties follow from the definition. A product of injective modules is injective: extend each component separately. A direct summand of an injective module is injective: extend into the large module, then project. If $Q$ is injective and $Q \le M$, then the identity of $Q$ extends to a projection $M \to Q$, so $Q$ is a direct summand of each module that contains it.

**Definition (Baer's condition).** An $R$-module $Q$ satisfies Baer's condition if for each ideal $I$ of $R$ each linear map $I \to Q$ extends to a linear map $R \to Q$.

A linear map $\varphi : R \to Q$ is determined by $q = \varphi(1)$, since $\varphi(r) = r q$. So Baer's condition says: for each ideal $I$ and each linear map $\psi : I \to Q$ there is $q \in Q$ with $\psi(r) = r q$ for all $r \in I$. It is the extension property for the inclusions $I \to R$ only.

- `Module.Baer`: the predicate that each linear map from an ideal of $R$ to $Q$ extends to $R$.

### Theorems and proofs

The proof of Baer's criterion extends a map step by step, one element at a time, and uses Zorn's lemma to reach the whole module. Fix an injective linear map $f : X \to Y$ and a linear map $g : X \to Q$. A partial extension is a pair $(D, h)$ of a submodule $D$ of $Y$ with $f(X) \subseteq D$ and a linear map $h : D \to Q$ with $h(f(x)) = g(x)$ for all $x \in X$. Write $(D, h) \le (D', h')$ if $D \subseteq D'$ and $h'$ restricts to $h$ on $D$. This is a partial order.

**Lemma.** The set of partial extensions is not empty, and each nonempty chain of partial extensions has an upper bound.

*Proof.* Since $f$ is injective, it is a linear equivalence from $X$ onto $f(X)$. So $h_0(f(x)) = g(x)$ defines a linear map $h_0 : f(X) \to Q$, and $(f(X), h_0)$ is a partial extension. Let $(D_j, h_j)_{j \in J}$ be a nonempty chain. The union $D = \bigcup_j D_j$ is a submodule: two elements of $D$ lie in a common $D_j$, since the $D_j$ form a chain, so their sum and their multiples lie in $D$. For $y \in D_j$ put $h(y) = h_j(y)$. This does not depend on $j$: if $y \in D_j \cap D_k$ and $D_j \subseteq D_k$, then $h_k$ restricts to $h_j$. The map $h$ is linear by the same argument, and $(D, h)$ is an upper bound of the chain. $\square$

**Lemma.** Let $Q$ satisfy Baer's condition, let $(D, h)$ be a partial extension, and let $y \in Y$. Then $h$ extends to a partial extension on $D + R y$.

*Proof.* Let $I = \{r \in R : r y \in D\}$. It is an ideal: if $r y \in D$ and $s y \in D$, then $(r + s) y \in D$ and $(t r) y = t (r y) \in D$ for $t \in R$. The map $\psi : I \to Q$, $\psi(r) = h(r y)$, is linear, since $h((t r) y) = t\, h(r y)$. By Baer's condition there is $q \in Q$ with $h(r y) = r q$ for all $r \in I$. Define $h'(d + r y) = h(d) + r q$ for $d \in D$ and $r \in R$. To see that $h'$ is well defined, let $d + r y = d' + r' y$. Then $(r - r') y = d' - d \in D$, so $r - r' \in I$ and $(r - r') q = h((r - r') y) = h(d' - d)$. This gives $h(d) + r q = h(d') + r' q$. The map $h'$ is linear and equals $h$ on $D$, so $(D + R y, h')$ is a partial extension above $(D, h)$. $\square$

**Theorem (Baer's criterion).** If an $R$-module $Q$ satisfies Baer's condition, then $Q$ is injective.

::: mathlib
`Module.Baer.injective` · `Mathlib.Algebra.Module.Injective`

If `Module.Baer R Q` holds, then `Module.Injective R Q` holds. The proof in Mathlib follows the proof below: the partial extensions are the structure `Module.Baer.ExtensionOf`, and the maximal one is `Module.Baer.extensionOfMax`.

<?decl Module.Baer.injective?>
:::

*Proof.* Let $f : X \to Y$ be injective and $g : X \to Q$ linear. By the first lemma, the partial extensions form a nonempty partially ordered set in which each nonempty chain has an upper bound. By Zorn's lemma there is a maximal partial extension $(D, h)$. Suppose that $D \ne Y$, and take $y \in Y$ with $y \notin D$. By the second lemma, $h$ extends to $D + R y$, which is strictly larger than $D$ since it contains $y$. This contradicts the maximality of $(D, h)$. So $D = Y$, and $h : Y \to Q$ satisfies $h(f(x)) = g(x)$ for all $x \in X$. Thus $Q$ is injective. $\square$

The converse holds as well: an injective module satisfies Baer's condition, since the inclusion $I \to R$ is an injective map. With the universe condition of Mathlib, this direction is part of `Module.Baer.iff_injective`. So Baer's criterion is a characterization: a module is injective if and only if it satisfies Baer's condition.

**Corollary.** Over a principal ideal domain $R$, a module $Q$ is injective if and only if it is divisible: for each $q \in Q$ and each $a \ne 0$ in $R$ there is $q' \in Q$ with $a q' = q$.

*Proof.* Let $Q$ be divisible. An ideal of $R$ is $I = R a$. If $a = 0$, then the only map $I \to Q$ is $0$, which extends. If $a \ne 0$, a linear map $\psi : R a \to Q$ is determined by $\psi(a)$. Choose $q'$ with $a q' = \psi(a)$. Then $r \mapsto r q'$ extends $\psi$, since $\psi(r a) = r \psi(a) = r a q'$. So $Q$ satisfies Baer's condition, and it is injective by Baer's criterion. Conversely, let $Q$ be injective, $q \in Q$ and $a \ne 0$. Multiplication by $a$ is an injective map $R \to R$, since $R$ is a domain. The map $g : R \to Q$, $g(r) = r q$, extends along it to $h : R \to Q$ with $h(a r) = r q$. Then $q' = h(1)$ satisfies $a q' = h(a) = q$. $\square$

For $R = \mathbb{Z}$ the first direction is `Module.Baer.of_divisible`, which states Baer's condition for each divisible abelian group.

### Examples

**Example.** The $\mathbb{Z}$-module $\mathbb{Q}$ is injective. Let $\psi : n \mathbb{Z} \to \mathbb{Q}$ be linear with $n > 0$, and let $\psi(n) = a$. Put $q = a / n$. Then $\psi(k n) = k a = (k n) q$ for each $k \in \mathbb{Z}$, so $r \mapsto r q$ extends $\psi$ to $\mathbb{Z}$. The ideal $0$ is trivial. So $\mathbb{Q}$ satisfies Baer's condition, and Baer's criterion shows that it is injective. The same argument works for each divisible group, for example $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{R}$.

**Counterexample.** For $n \ge 2$ the $\mathbb{Z}$-module $\mathbb{Z}/n$ is not injective. Let $f : \mathbb{Z} \to \mathbb{Z}$ be multiplication by $n$, which is injective, and let $g : \mathbb{Z} \to \mathbb{Z}/n$ send $1$ to the class $\bar{1}$. An extension $h$ with $h \circ f = g$ would give $\bar{1} = g(1) = h(n) = n\, h(1) = 0$ in $\mathbb{Z}/n$, which is false. In the same way, a nonzero finitely generated abelian group is never injective, since it is not divisible.

**Example.** Over a field $K$, each vector space $V$ is injective. The ideals of $K$ are $0$ and $K$. A linear map from $0$ extends by $0$, and a linear map from $K$ needs no extension. So $V$ satisfies Baer's condition. A direct argument gives the same result: an injective linear map $f : X \to Y$ has a left inverse, since $f(X)$ has a complement in $Y$, and $g$ composed with this left inverse extends $g$.

**Example.** Let $R = \mathbb{Z}/4$. The $R$-module $R$ is injective. The ideals of $R$ are $0$, $2R$ and $R$, and only $2R = \{0, \bar{2}\}$ needs a check. A linear map $\psi : 2R \to R$ has $2 \psi(\bar{2}) = \psi(\bar{4}) = 0$, so $\psi(\bar{2}) \in \{0, \bar{2}\}$, that is $\psi(\bar{2}) = \bar{2} c$ for some $c \in R$. Then $r \mapsto r c$ extends $\psi$. The ring $\mathbb{Z}/4$ is not a domain, so the corollary above does not apply, and $R$ is not divisible by $\bar{2}$.

### The library around it

The file `Mathlib.Algebra.Module.Injective` holds the class, the criterion and its proof.

- `Module.Injective`: the class of injective modules, with the field `Module.Injective.out` for modules in the universe of $Q$.
- `Module.Injective.extension_property`: the extension property for modules in all universes, under the condition `Small` on $R$.
- `Module.Baer`: Baer's condition, with the extension stated for each ideal of $R$.
- `Module.Baer.injective`: Baer's criterion, the theorem of this section.
- `Module.Baer.iff_injective`: Baer's condition is equivalent to injectivity.
- `Module.Baer.ExtensionOf` and `Module.Baer.extensionOfMax`: the partial extensions and the maximal one from Zorn's lemma.
- `Module.Injective.pi`: a product of injective modules is injective.
- `Module.Baer.of_divisible`: a divisible abelian group satisfies Baer's condition over $\mathbb{Z}$.

The character module of Section 4 links injective and flat modules. A module $M$ over a commutative ring is flat if and only if its character module $\operatorname{Hom}(M, \mathbb{Q}/\mathbb{Z})$ is injective (`Module.Flat.iff_characterModule_injective`), or equivalently satisfies Baer's condition (`Module.Flat.iff_characterModule_baer`). The second form avoids the universe condition. In the language of categories, the category of modules has enough injective objects, and the injective resolutions give the derived functors of Volume 26.

### Exercises

1. (A) Show that a product of injective modules is injective, with the extension in each component.
2. (A) Show that a direct summand of an injective module is injective.
3. (A) Show that an injective submodule $Q$ of a module $M$ is a direct summand of $M$.
4. (B) Show that each quotient of a divisible abelian group is divisible. Deduce that each quotient of an injective $\mathbb{Z}$-module is injective.
5. (B) Let $R = \mathbb{Z}/4$. Show that the $R$-module $\mathbb{Z}/2$, with $R$ acting through $\mathbb{Z}/4 \to \mathbb{Z}/2$, is not injective, with the inclusion $\mathbb{Z}/2 \to \mathbb{Z}/4$ that sends $\bar{1}$ to $\bar{2}$.
6. (B) Let $R$ be a domain that is not a field. Show that the $R$-module $R$ is not injective.
7. (C) Show that each abelian group embeds in a divisible abelian group. Use a surjection $\mathbb{Z}^{(S)} \to A$ and the inclusion $\mathbb{Z}^{(S)} \to \mathbb{Q}^{(S)}$.

### Notes and history

Baer's criterion carries the name of Reinhold Baer. It is the standard first tool for injective modules, since it replaces the test over all pairs of modules by a test over the ideals of one ring. The dual statement for projective modules, a test over the quotients $R / I$ only, fails in general. The proof uses Zorn's lemma, which is a form of the axiom of choice, to pass from one step to the whole module. Over a principal ideal domain the criterion gives the description of injective modules as the divisible modules, and with Exercise 7 it shows that each abelian group embeds in an injective one. For a general ring, the same embedding comes from the character module of Section 4: the character module of a free module is injective.

### Reference

<?reference?>
