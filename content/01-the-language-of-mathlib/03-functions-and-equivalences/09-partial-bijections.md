---
title: Partial bijections
kind: theory
modules:
  - Mathlib.Logic.Equiv.PartialEquiv
  - Mathlib.Basic.PEquiv
explains:
  E3: [PartialEquiv, PEquiv]
  E2: [Equiv.toPartialEquiv, PartialEquiv.refl, PartialEquiv.ofSet, PartialEquiv.symm, PartialEquiv.trans, PartialEquiv.EqOnSource, PEquiv.toFun, PEquiv.ofSet, PEquiv.single, PEquiv.injective_of_forall_ne_isSome, PEquiv.injective_of_forall_isSome]
  E1: auto
lower:
  Equiv.toPartialEquiv: "a construction of PartialEquiv: an equivalence seen as a partial equivalence with the full source and target"
  PartialEquiv.refl: "a construction of PartialEquiv: the identity, the case of Equiv.toPartialEquiv for Equiv.refl"
  PartialEquiv.ofSet: "a construction of PartialEquiv: the identity restricted to a set, the unit of PartialEquiv.trans on that set"
  PartialEquiv.symm: "an operation of the definition PartialEquiv: the inverse, with source and target exchanged"
  PartialEquiv.trans: "an operation of the definition PartialEquiv: the composite on the largest set where it makes sense"
  PartialEquiv.EqOnSource: "the API of the definition PartialEquiv: the equivalence relation under which PartialEquiv.trans and PartialEquiv.symm form a groupoid"
  PEquiv.toFun: "the API of the structure PEquiv: its first field, the function to Option"
  PEquiv.ofSet: "a construction of PEquiv: the identity on a decidable set, the analogue of PartialEquiv.ofSet"
  PEquiv.single: "a construction of PEquiv: the partial bijection of one point, the matrix unit of PEquiv.toMatrix"
  PEquiv.injective_of_forall_ne_isSome: "the API of the structure PEquiv: an injectivity criterion that follows from the field PEquiv.inv"
  PEquiv.injective_of_forall_isSome: "a special case of PEquiv.injective_of_forall_ne_isSome for a PEquiv that is defined everywhere"
families: []
requires: [V01.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Partial bijections

### Overview

A textbook often needs a bijection that is defined only on a part of a set. A chart of a manifold is a bijection from an open subset of the manifold onto an open subset of $\mathbb{R}^n$. A partial permutation matrix matches some rows with some columns and leaves the other rows empty. The common idea is a *partial bijection*: a subset $s \subseteq \alpha$, a subset $t \subseteq \beta$, and a bijection from $s$ onto $t$.

Lean has no partial functions, so Mathlib must encode a partial bijection with total objects. It does this in two ways, and this section defines both. A *partial equivalence* `PartialEquiv α β` keeps two total functions and two sets, and it asks the inverse laws only on these sets. A *partial equivalence with options* `α ≃. β` (the structure `PEquiv`) keeps two functions into `Option`, and the value `none` marks a point outside the domain. The first form suits analysis and geometry, because the maps stay ordinary functions that can be continuous or smooth. The second form suits combinatorics, because it has no junk values and equality is plain equality.

The section then gives the operations on both forms: the identity, the identity on a set, the inverse and the composite. For `PartialEquiv`, the inverse laws of a groupoid hold only up to a weaker equality, the agreement on the source, and the section proves the facts that make this equality work. For `PEquiv`, the section proves an injectivity criterion: a partial equivalence with options that is defined at every point except at most one is injective. Section 7 of this chapter is the reference list for the rest of the library around these two structures.

### Definitions

**Definition (Partial equivalence).** Let $\alpha$ and $\beta$ be types. A *partial equivalence* $e$ from $\alpha$ to $\beta$ consists of two functions $f : \alpha \to \beta$ and $g : \beta \to \alpha$ and two sets, the *source* $s \subseteq \alpha$ and the *target* $t \subseteq \beta$, with four laws:

1. $x \in s \Rightarrow f(x) \in t$;
2. $y \in t \Rightarrow g(y) \in s$;
3. $x \in s \Rightarrow g(f(x)) = x$;
4. $y \in t \Rightarrow f(g(y)) = y$.

The function $f$ is written $e$, and $g$ is written $e^{-1}$. The values of $f$ outside $s$ and of $g$ outside $t$ are junk values: the laws say nothing about them. The motivation is a chart. A chart is a map that is a bijection on an open set, and its formula often makes sense on a larger set. The definition keeps the formula as a total function and records the set where it is a bijection.

The first properties follow from the laws. By laws 1 and 3, $f$ is injective on $s$: if $f(x) = f(x')$ with $x, x' \in s$, then $x = g(f(x)) = g(f(x')) = x'$. By laws 2 and 4, every $y \in t$ is the image $f(g(y))$ of the point $g(y) \in s$. So $f$ is a bijection from $s$ onto $t$, and $g$ is its inverse there. The theorem below states this fact.

::: mathlib
`PartialEquiv` · `Mathlib.Logic.Equiv.PartialEquiv`

The structure `PartialEquiv α β` has the fields `toFun`, `invFun`, `source`, `target` and the four laws `map_source'`, `map_target'`, `left_inv'` and `right_inv'`. A term `e` acts as a function by a coercion, and the simp normal form is `e x` and `e.symm y`. The lemmas `PartialEquiv.map_source`, `PartialEquiv.map_target`, `PartialEquiv.left_inv` and `PartialEquiv.right_inv` state the laws in this form. A partial equivalence between an empty type and a nonempty type does not exist, because the function in one direction has no value; this is the price of total functions.

<?decl PartialEquiv?>
:::

**Definition (Constructions of partial equivalences).** Let $e$ be a partial equivalence from $\alpha$ to $\beta$ with the functions $f, g$, the source $s$ and the target $t$. Let $e'$ be one from $\beta$ to $\gamma$ with the functions $f', g'$, the source $s'$ and the target $t'$.

1. An equivalence $\varphi : \alpha \simeq \beta$ gives the partial equivalence with the functions $\varphi$ and $\varphi^{-1}$, and with source and target equal to all of $\alpha$ and $\beta$.
2. The *identity* $\mathrm{refl}_\alpha$ has both functions equal to $\mathrm{id}$, and source and target equal to $\alpha$.
3. For a set $u \subseteq \alpha$, the *identity on $u$* has both functions equal to $\mathrm{id}$, and source and target equal to $u$.
4. The *inverse* $e^{-1}$ has the functions $g$ and $f$, the source $t$ and the target $s$.
5. The *composite* $e \cdot e'$ has the function $f' \circ f$, the inverse function $g \circ g'$, the source $s \cap f^{-1}(s')$ and the target $t' \cap g'^{-1}(t)$. Here $f^{-1}(s')$ is the preimage of $s'$ under $f$, and $g'^{-1}(t)$ is the preimage of $t$ under $g'$.

The constructions 1 to 3 turn the simple bijections into partial equivalences. The inverse and the composite are the operations of a groupoid, and the theorems below check that they satisfy the four laws.

**Definition (Equality on the source).** Two partial equivalences $e, e'$ from $\alpha$ to $\beta$ *agree on the source*, written $e \approx e'$, when they have the same source $s$ and $e(x) = e'(x)$ for every $x \in s$.

Two partial equivalences that differ only in their junk values are different terms of `PartialEquiv α β`. For a chart, only the values on the source matter. The relation $\approx$ is the right equality for this use, and the groupoid laws hold for it.

**Definition (Partial equivalence with options).** A *partial equivalence with options* from $\alpha$ to $\beta$ is a pair of functions $f : \alpha \to \mathrm{Option}\ \beta$ and $g : \beta \to \mathrm{Option}\ \alpha$ with the law
$$g(b) = \mathrm{some}\ a \iff f(a) = \mathrm{some}\ b \qquad \text{for all } a : \alpha,\ b : \beta.$$
The *domain* of $f$ is the set of $a$ with $f(a) \neq \mathrm{none}$. The type of these pairs is written $\alpha \simeq. \beta$.

The motivation is a partial bijection with no junk values. A point outside the domain has the value `none`, and so the domain is part of the function. The law says that the graphs of $f$ and of $g$ are the same set of pairs, read in the two directions. Two first properties follow. First, $f$ determines $g$: the law gives the value of $g(b)$ from the values of $f$. So two partial equivalences with options are equal when their functions $f$ are equal. Second, $f$ is a bijection from its domain onto the domain of $g$: if $f(a) = \mathrm{some}\ b$, then $g(b) = \mathrm{some}\ a$, and so $b$ determines $a$.

::: mathlib
`PEquiv` · `Mathlib.Basic.PEquiv`

The structure `PEquiv α β`, with the notation `α ≃. β`, has the fields `toFun : α → Option β`, `invFun : β → Option α` and the law `PEquiv.inv`. A term acts as a function `α → Option β` through the field `PEquiv.toFun`. Extensionality is `PEquiv.ext`, with a hypothesis on `f x` only, which is the first property above. The membership form of the law is `PEquiv.mem_iff_mem : a ∈ f.symm b ↔ b ∈ f a`. The constructions are `PEquiv.refl`, `PEquiv.symm`, `PEquiv.trans` and `Equiv.toPEquiv`, with the same meaning as for `PartialEquiv`.

<?decl PEquiv?>
:::

**Definition (Two partial equivalences with options).** Let $\alpha$ and $\beta$ have decidable equality.

1. For a set $u \subseteq \alpha$ with a decidable membership, the *identity on $u$* sends $a$ to $\mathrm{some}\ a$ when $a \in u$ and to $\mathrm{none}$ otherwise. Its inverse is itself.
2. For $a : \alpha$ and $b : \beta$, the *single* partial equivalence sends $a$ to $\mathrm{some}\ b$ and every other point to $\mathrm{none}$. Its inverse sends $b$ to $\mathrm{some}\ a$ and every other point to $\mathrm{none}$.

The identity on $u$ is the unit for the composite on $u$. The single partial equivalences are the building blocks. A partial equivalence with options between finite types is determined by its graph, a finite set of pairs with no repeated first point and no repeated second point. Its matrix is the sum of the matrix units $E_{ab}$ for the pairs $(a, b)$ of the graph.

### Theorems and proofs

**Theorem (Bijection of the source).** Let $e$ be a partial equivalence with source $s$ and target $t$. Then $e$ is a bijection from $s$ onto $t$, and $e(s) = t$.

*Proof.* Law 1 gives $e(s) \subseteq t$. Let $y \in t$. Law 2 gives $e^{-1}(y) \in s$, and law 4 gives $e(e^{-1}(y)) = y$. So $t \subseteq e(s)$, and $e(s) = t$. For injectivity on $s$, let $x, x' \in s$ with $e(x) = e(x')$. Law 3 gives $x = e^{-1}(e(x)) = e^{-1}(e(x')) = x'$. $\square$

**Proposition.** The inverse $e^{-1}$ of a partial equivalence is a partial equivalence, and $(e^{-1})^{-1} = e$.

*Proof.* The four laws of $e^{-1}$ are the laws 2, 1, 4 and 3 of $e$, in this order. The inverse exchanges the two functions and the two sets, so a second inverse gives back the same four fields. $\square$

**Proposition.** The composite $e \cdot e'$ of the definition is a partial equivalence. Its function is $e' \circ e$.

*Proof.* Write $S = s \cap f^{-1}(s')$ and $T = t' \cap g'^{-1}(t)$. Let $x \in S$. Then $f(x) \in t$ by law 1 of $e$, and $f(x) \in s'$ by the choice of $S$. So $f'(f(x)) \in t'$ by law 1 of $e'$, and $g'(f'(f(x))) = f(x) \in t$ by law 3 of $e'$. So $f'(f(x)) \in T$. The same argument with the inverses shows that $g(g'(y)) \in S$ for $y \in T$. For $x \in S$, law 3 of $e'$ and then law 3 of $e$ give $g(g'(f'(f(x)))) = g(f(x)) = x$. The fourth law is the same computation for the inverses. $\square$

The source $S$ is the largest set on which the composite makes sense: a point must lie in the source of $e$, and its image must lie in the source of $e'$. The composite of $\mathrm{refl}_\alpha$ with $e$ is $e$, because the source is $\alpha \cap \mathrm{id}^{-1}(s) = s$ and the functions do not change.

**Proposition.** The relation $\approx$ is an equivalence relation on partial equivalences from $\alpha$ to $\beta$. If $e \approx e'$, then $e$ and $e'$ have the same target.

*Proof.* Reflexivity and symmetry are clear. If $e \approx e'$ and $e' \approx e''$, then the three sources are equal, and $e(x) = e'(x) = e''(x)$ on this common source. For the targets, the theorem on the bijection of the source gives $t = e(s)$ and $t' = e'(s)$. The two images are equal, because $e$ and $e'$ agree on $s$. $\square$

The relation $\approx$ makes the inverse an inverse. The composite $e \cdot e^{-1}$ has the source $s \cap f^{-1}(s) = s$, by law 1, and the function $g \circ f$, which is the identity on $s$ by law 3. So $e \cdot e^{-1}$ agrees on the source with the identity on $s$. This is `PartialEquiv.self_trans_symm`. The equality fails in general, because the junk values of $e^{-1} \circ e$ outside $s$ need not be the identity.

**Theorem (Injectivity off one point).** Let $f : \alpha \simeq. \beta$ and $a_2 : \alpha$. Assume $f(a) \neq \mathrm{none}$ for every $a \neq a_2$. Then $f$ is injective as a function $\alpha \to \mathrm{Option}\ \beta$.

*Proof.* Let $f(a) = f(a')$. If this value is $\mathrm{some}\ b$, then the law gives $g(b) = \mathrm{some}\ a$ and $g(b) = \mathrm{some}\ a'$. So $a = a'$. If this value is $\mathrm{none}$, then $a = a_2$ by the hypothesis, and $a' = a_2$ for the same reason. So $a = a'$ again. $\square$

**Corollary.** A partial equivalence with options that is defined at every point is injective.

*Proof.* The value $\mathrm{none}$ does not occur, so only the first case of the previous proof occurs. In Mathlib, the proof applies the theorem with any point $a_2$ when $\alpha$ is nonempty, and the case of an empty $\alpha$ is trivial. $\square$

The hypothesis "except at most one point" is sharp: two points with the value `none` have the same image, as the counterexample below shows.

### Examples

**Example (The square as a chart).** On $\mathbb{R}$, let $f(x) = x^2$, $g(y) = \sqrt{y}$ and $s = t = [0, \infty)$. The four laws hold: $x \geq 0$ gives $x^2 \geq 0$; $\sqrt{y} \geq 0$ always; $\sqrt{x^2} = x$ for $x \geq 0$; and $(\sqrt{y})^2 = y$ for $y \geq 0$. So this is a partial equivalence from $\mathbb{R}$ to $\mathbb{R}$. Outside the source the laws fail: $g(f(-2)) = \sqrt{4} = 2 \neq -2$. These values are junk values, and the definition does not use them.

**Example (A composite with an identity on a set).** Let $e$ be the previous example and $u = [0, 1]$. The composite of $e$ with the identity on $u$ has the source $[0, \infty) \cap f^{-1}([0, 1]) = [0, 1]$ and the target $[0, 1] \cap \mathrm{id}^{-1}([0, \infty)) = [0, 1]$. So the composite is the restriction of the chart $x \mapsto x^2$ to $[0, 1]$.

**Example (Agreement on the source is not equality).** On $\mathbb{R}$, let $e$ be the identity on $(0, \infty)$, and let $e'$ have the functions $x \mapsto |x|$ in both directions, with source and target $(0, \infty)$. Both satisfy the four laws, and they agree on the source. So $e \approx e'$. But $e(-1) = -1$ and $e'(-1) = 1$, so $e \neq e'$ as terms.

**Example (A partial permutation of three points).** Let $\alpha = \beta = \{0, 1, 2\}$. Let $f(0) = \mathrm{some}\ 2$, $f(1) = \mathrm{none}$ and $f(2) = \mathrm{some}\ 0$, and let $g$ have the same values. The law holds: the pairs of the graph are $(0, 2)$ and $(2, 0)$ in both directions. The only point outside the domain is $1$, so the theorem on injectivity applies with $a_2 = 1$. Its matrix has a $1$ at the positions $(0, 2)$ and $(2, 0)$ and zeros elsewhere.

**Example (Single partial equivalences compose as matrix units).** For points $a, b, c$, the composite of $\mathrm{single}(a, b)$ and $\mathrm{single}(b, c)$ sends $a$ to $\mathrm{some}\ b$ and then to $\mathrm{some}\ c$, and it sends every other point to $\mathrm{none}$. So it is $\mathrm{single}(a, c)$, which is `PEquiv.single_trans_single`. This is the rule $E_{ab} E_{bc} = E_{ac}$ for matrix units.

**Counterexample (Two undefined points).** On $\{0, 1, 2\}$, the identity on the set $\{0\}$ sends $1$ and $2$ to $\mathrm{none}$. So it is not injective as a function to $\mathrm{Option}\ \{0, 1, 2\}$, although it is injective on its domain. The theorem on injectivity needs that at most one point is outside the domain.

### The library around it

The constructions and the relation of the definitions are these declarations.

- `Equiv.toPartialEquiv`: an equivalence `e : α ≃ β` as a partial equivalence, with `Equiv.toPartialEquiv_source` and `Equiv.toPartialEquiv_target` equal to `Set.univ`.
- `PartialEquiv.refl`: the identity partial equivalence of a type, defined as the image of `Equiv.refl` under `Equiv.toPartialEquiv`; `PartialEquiv.refl_trans` and `PartialEquiv.trans_refl` state that it is a unit.
- `PartialEquiv.ofSet`: the identity on a set `s`, with `PartialEquiv.ofSet_source` and `PartialEquiv.ofSet_target` equal to `s` and `PartialEquiv.ofSet_symm` stating that it is its own inverse.
- `PartialEquiv.symm`: the inverse, with `PartialEquiv.symm_source`, `PartialEquiv.symm_target` and `PartialEquiv.symm_symm`.
- `PartialEquiv.trans`: the composite, with the function `PartialEquiv.coe_trans` and the source `PartialEquiv.trans_source : (e.trans e').source = e.source ∩ ↑e ⁻¹' e'.source`.
- `PartialEquiv.EqOnSource`: the relation $\approx$, an instance of `Setoid` under the name `PartialEquiv.eqOnSourceSetoid`, with `PartialEquiv.EqOnSource.target_eq` for the targets and `PartialEquiv.EqOnSource.trans'` for the composite.
- `PEquiv.toFun`: the function `α → Option β` of a partial equivalence with options, which is also its coercion to a function.
- `PEquiv.ofSet`: the identity on a set with decidable membership, with `PEquiv.mem_ofSet_iff` for its values and `PEquiv.ofSet_eq_refl` stating that it is the identity exactly for `Set.univ`.
- `PEquiv.single`: the partial equivalence of one point, with `PEquiv.single_apply`, `PEquiv.single_apply_of_ne` and `PEquiv.symm_single`.
- `PEquiv.injective_of_forall_ne_isSome`: the theorem on injectivity off one point, with the hypothesis `∀ a₁, a₁ ≠ a₂ → (f a₁).isSome = true`.
- `PEquiv.injective_of_forall_isSome`: the corollary for a partial equivalence with options that is defined everywhere.

The function `PEquiv.toMatrix`, in Volume 7, turns a partial equivalence with options into a matrix of zeros and ones. A topological form of `PartialEquiv` is `OpenPartialHomeomorph`, in Volume 13, where the source and the target are open and both functions are continuous on them.

### Exercises

1. (A) Check the four laws for the identity on a set $u$, and compute the composite of the identity on $u$ with the identity on $v$.
2. (A) Let $e$ be a partial equivalence from $\alpha$ to $\beta$ with source $s$. Prove that the composite of $e$ with $\mathrm{refl}_\beta$ has the source $s$ and the target of $e$.
3. (B) Prove that the inverse of a composite is the composite of the inverses in the reverse order. Check first that the two sides have the same source.
4. (B) Let $e$ be the chart $x \mapsto x^2$ of the examples. Compute the source and the target of $e \cdot e$.
5. (B) Prove that $e \cdot e' \approx e_1 \cdot e'_1$ when $e \approx e_1$ and $e' \approx e'_1$.
6. (A) Compute the inverse of the partial permutation of the examples, and check that it is equal to the partial permutation itself.
7. (B) Prove the corollary on injectivity directly, without the theorem on one point.
8. (C) Let $\alpha$ and $\beta$ be finite with $n$ and $m$ elements. Count the partial equivalences with options from $\alpha$ to $\beta$ whose domain has exactly $k$ elements.

### Notes and history

Partial bijections are the elements of the *symmetric inverse semigroup* of a set, the inverse semigroup analogue of the symmetric group. In geometry, the charts of an atlas and their transition maps form a *pseudogroup* of partial homeomorphisms, and the composite and inverse of this section are the operations of the pseudogroup.

### Reference

<?reference?>
