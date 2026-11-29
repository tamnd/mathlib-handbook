---
title: The type of sets
kind: theory
modules:
  - Mathlib.Data.Set.Defs
  - Mathlib.Data.Set.CoeSort
explains:
  E3: [Set]
  E2: [Set.ext, Set.memEquiv, Set.sUnion_subset_iff, Set.Elem]
  E1: auto
lower:
  Set.Elem: "the coercion of a set to a type, the subtype of its members; its API is SetCoe.forall and SetCoe.ext"
families: []
requires: [V01.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The type of sets

### Overview

Each section of this volume uses the type `Set α`. This section looks at the definition itself. A set of $\alpha$ is a property of the elements of $\alpha$: the set holds the elements that have the property. Mathlib makes this precise with a structure that wraps a predicate $\alpha \to \mathrm{Prop}$.

From this definition the section proves three facts. Two sets with the same members are equal. The sets of $\alpha$ correspond exactly to the predicates on $\alpha$. And each collection of sets of $\alpha$, finite or not, has a union and an intersection, so the sets of $\alpha$ form a complete lattice for the inclusion. The finsets of Chapter 3 do not have the third property: an infinite union of finsets need not be a finset.

Chapter 2, Section 1 of Volume 1 gives the operations on sets and the laws of their algebra from the side of logic. Section 3 of this chapter gives the library of lemmas. This section is between the two: it gives the definition with its first properties, as a textbook gives the definition of a set before the operations.

### Definitions

**Definition (Set).** Let $\alpha$ be a type. A *set* of $\alpha$ is given by a predicate $p : \alpha \to \mathrm{Prop}$. The set made from $p$ is written $\{x \mid p(x)\}$, and an element $a$ is a *member* of it, written $a \in \{x \mid p(x)\}$, when $p(a)$ holds. The type of the sets of $\alpha$ is `Set α`.

The motivation is the principle of comprehension of informal mathematics: each property defines the set of the objects that have it. In set theory this principle leads to the paradox of Russell. In Lean it is safe, because a set of $\alpha$ only collects elements of the fixed type $\alpha$, and a set of $\alpha$ is not itself an element of $\alpha$.

The first properties come directly from the definition.

1. Membership unfolds: $a \in \{x \mid p(x)\}$ is the proposition $p(a)$. No proof step is needed to pass between the two.
2. Each set $s$ comes from a predicate, namely the predicate $x \mapsto (x \in s)$. So each set has the form $\{x \mid x \in s\}$.
3. The *universal set* is $\mathrm{univ} = \{x \mid \mathrm{True}\}$, and the *empty set* is $\emptyset = \{x \mid \mathrm{False}\}$. Each element of $\alpha$ is in $\mathrm{univ}$, and no element is in $\emptyset$.
4. The *inclusion* $s \subseteq t$ means that each member of $s$ is a member of $t$. It is reflexive and transitive, by the same properties of the implication.
5. A set of $\alpha$ is a term of the type `Set α`, so sets of sets are also available: the *power set* $\mathcal{P}(s) = \{t \mid t \subseteq s\}$ is a set of the type `Set (Set α)`.

::: mathlib
`Set` · `Mathlib.Data.Set.Defs`

`Set α` is a structure with one field `Set.Mem : α → Prop` and the constructor `Set.ofPred`. The notation `{x | p x}` elaborates to `Set.ofPred fun x ↦ p x`, and `a ∈ s` is the instance `Set.instMembership`. The structure, in place of the plain function type `α → Prop`, stops a user from applying a set to a point: write `a ∈ s`, not `s a`. The membership rule of the set builder is `Set.mem_ofPred`.

<?decl Set?>
:::

**Definition (A set as a type).** Let $s$ be a set of $\alpha$. The *type of* $s$ is the subtype of $\alpha$ of the members of $s$. An element of it is a pair of a point $x \in \alpha$ and a proof of $x \in s$, and two elements are equal when their points are equal.

This type lets a set be the domain of a function, for example in the restrictions of Section 10. A statement for all elements of the type of $s$ is the statement for all $x \in \alpha$ with $x \in s$.

::: mathlib
`Set.Elem` · `Mathlib.Data.Set.CoeSort`

`Set.Elem s` is the subtype `{x // x ∈ s}`, and the coercion writes it `↥s`, by `Set.coe_eq_subtype`. The rule for a statement for all elements is `SetCoe.forall`, and the rule for equality is `SetCoe.ext`. The point of an element `x : ↥s` is `↑x`, and `Subtype.coe_prop` gives `↑x ∈ s`.

<?decl Set.Elem?>
:::

### Theorems and proofs

**Theorem (Extensionality).** Let $s$ and $t$ be sets of $\alpha$. If $x \in s \iff x \in t$ for each $x \in \alpha$, then $s = t$.

*Proof.* Write $s = \{x \mid p(x)\}$ and $t = \{x \mid q(x)\}$. By the first property, the hypothesis says $p(x) \iff q(x)$ for each $x$. Two equivalent propositions are equal, by the axiom of propositional extensionality of Lean. So $p(x) = q(x)$ for each $x$. Two functions with the same values are equal, by function extensionality. So $p = q$, and then $s = t$. $\square$

The two axioms belong to the logic of Lean, and Volume 1 describes them. Without them a set would carry more than its members: two predicates with the same truth values could give two different sets.

::: mathlib
`Set.ext` · `Mathlib.Data.Set.Defs`

The statement is `(∀ x, x ∈ a ↔ x ∈ b) → a = b`. It has the attribute `ext`, so the tactic `ext x` reduces a goal `s = t` to `x ∈ s ↔ x ∈ t`. The form with "if and only if" is `Set.ext_iff`.

<?decl Set.ext?>
:::

**Theorem (Sets are predicates).** The map $\Phi$ that sends a set $s$ to the predicate $x \mapsto (x \in s)$ is a bijection from the sets of $\alpha$ onto the predicates on $\alpha$. Its inverse sends $p$ to $\{x \mid p(x)\}$.

*Proof.* Let $\Psi(p) = \{x \mid p(x)\}$. It is enough to show that $\Phi \circ \Psi$ and $\Psi \circ \Phi$ are the identity maps.

Let $p$ be a predicate. The predicate $\Phi(\Psi(p))$ sends $x$ to $x \in \{y \mid p(y)\}$. By the first property this is $p(x)$. So $\Phi(\Psi(p)) = p$.

Let $s$ be a set. The set $\Psi(\Phi(s))$ is $\{x \mid x \in s\}$. Its members are the $x$ with $x \in s$, that is, the members of $s$. By extensionality, $\Psi(\Phi(s)) = s$. $\square$

So the definition by a structure loses nothing: a set and a predicate carry the same information. The theorem also shows that the constructor $\Psi$ is injective. Two sets $\{x \mid p(x)\}$ and $\{x \mid q(x)\}$ are equal only when $p = q$.

::: mathlib
`Set.memEquiv` · `Mathlib.Data.Set.Basic`

`Set.memEquiv : Set α ≃ (α → Prop)` is the bijection of the theorem, as an equivalence of types. The two equations of the proof are `Set.mem_ofPred` and `Set.ofPred_mem_eq`, and the injectivity is `Set.ofPred_injective`.

<?decl Set.memEquiv?>
:::

**Theorem (Arbitrary unions).** Let $S$ be a set of sets of $\alpha$, finite or infinite. Put $\bigcup S = \{x \mid x \in t \text{ for some } t \in S\}$. Then for each set $u$ of $\alpha$, $$\bigcup S \subseteq u \iff t \subseteq u \text{ for each } t \in S.$$ So $\bigcup S$ is the least upper bound of $S$ for the inclusion.

*Proof.* Assume $\bigcup S \subseteq u$, and let $t \in S$. A member $x$ of $t$ is a member of $\bigcup S$, with the witness $t$. So $x \in u$. Thus $t \subseteq u$.

Conversely, assume $t \subseteq u$ for each $t \in S$. Let $x \in \bigcup S$. Then $x \in t$ for some $t \in S$. Since $t \subseteq u$, $x \in u$. Thus $\bigcup S \subseteq u$.

The case $u = \bigcup S$ of the first direction gives $t \subseteq \bigcup S$ for each $t \in S$, so $\bigcup S$ is an upper bound. The second direction says that it is below each upper bound $u$. $\square$

The same proof with "for each" in place of "for some" gives the intersection $\bigcap S = \{x \mid x \in t \text{ for each } t \in S\}$ as the greatest lower bound. A predicate can quantify over any collection, so these sets always exist. This is the reason why `Set α` is a complete lattice, and the finsets of $\alpha$ are not.

::: mathlib
`Set.sUnion_subset_iff` · `Mathlib.Data.Set.Lattice.Bounded`

The statement is `⋃₀ s ⊆ t ↔ ∀ t' ∈ s, t' ⊆ t`, for `s : Set (Set α)`. The union `Set.sUnion` and the intersection `Set.sInter` are in `Mathlib.Order.SetNotation`, with the membership rules `Set.mem_sUnion` and `Set.mem_sInter`. The full order structure is the instance `Set.instCompleteAtomicBooleanAlgebra`, and Section 2 gives the unions of indexed families.

<?decl Set.sUnion_subset_iff?>
:::

### Examples

**Example (The even numbers).** Let $E = \{n \in \mathbb{N} \mid n \text{ is even}\}$, the set of the predicate $n \mapsto \exists k, n = 2k$. Then $4 \in E$, because the membership unfolds to $\exists k, 4 = 2k$, and $k = 2$ is a witness. And $3 \notin E$: from $3 = 2k$ follow $k \le 1$ and then $2k \le 2 < 3$. In Lean the set is `{n : ℕ | Even n}`, where `Even n` states $n = r + r$ for some $r$, and `Set.mem_ofPred` turns `4 ∈ {n : ℕ | Even n}` into `Even 4`.

**Example (The sets of a type with two elements).** Let $\alpha = \{a, b\}$ with $a \neq b$. A set $s$ of $\alpha$ is fixed by the two propositions $a \in s$ and $b \in s$, by extensionality. With the excluded middle each of them is true or false. So there are four sets: $\emptyset$, $\{a\}$, $\{b\}$ and $\mathrm{univ} = \{a, b\}$. They are different, because each pair of them differs in the membership of $a$ or of $b$. This agrees with the count $|\mathrm{Set}\ \alpha| = 2^{|\alpha|}$ of Chapter 4, Section 1.

**Example (The type matters).** The set $\{x \mid x^2 = 2\}$ of $\mathbb{R}$ has the two members $\sqrt{2}$ and $-\sqrt{2}$. The set with the same formula in `Set ℚ` is empty, because $\sqrt{2}$ is irrational, a fact of elementary number theory. So the formula alone does not fix a set. The type of the variable is part of the set, and Lean reads it from the annotation `{x : ℚ | x ^ 2 = 2}`.

**Example (A union of infinitely many sets).** For $n \in \mathbb{N}$ let $t_n = \{0, 1, \ldots, n\}$, and let $S$ be the set of all $t_n$. Each $m \in \mathbb{N}$ lies in $t_m$, so $\bigcup S = \mathrm{univ}$. Each $t_n$ is finite, but the union is all of $\mathbb{N}$, which is infinite. So the union exists in `Set ℕ`, while no finset of $\mathbb{N}$ is an upper bound of all the $t_n$.

**Counterexample (No set of all sets that do not contain themselves).** In naive set theory, the set $R = \{x \mid x \notin x\}$ gives the paradox of Russell: $R \in R$ holds exactly when $R \notin R$. In Lean the expression $x \notin x$ has no type. For $x$ of type `Set α`, the membership $x \in x$ asks for $x$ of type $\alpha$ on the left, and `Set α` is not $\alpha$. So the definition of $R$ fails at the type check, and the paradox does not arise.

### The library around it

The file `Mathlib.Data.Set.Defs` is short. It defines the structure `Set` with the field `Set.Mem`, the membership instance, the lemma `Set.mem_eq_mem` that removes an exposed `Set.Mem` from a goal, the theorem `Set.ext`, the inclusion `Set.Subset` with the instance `Set.instLE`, the universal set `Set.univ`, the power set `Set.powerset` and the notation for the set builder, with binders such as `{x ∈ s | p x}`. The name `setOf` of the earlier design is now a deprecated alias of `Set.ofPred`.

The membership lemmas of the set builder, `Set.mem_ofPred` and `Set.mem_ofPred_eq`, are in `Mathlib.Data.Set.Operations`, and `Set.memEquiv` and `Set.ofPred_injective` are in `Mathlib.Data.Set.Basic`. Section 3 of this chapter describes these files. The theorem of Cantor that no map $\alpha \to \mathrm{Set}\ \alpha$ is surjective, `Function.cantor_surjective`, is in Volume 1 and in Chapter 8 of this volume.

### Exercises

1. (A) Prove that $s = \mathrm{univ}$ if and only if $x \in s$ for each $x \in \alpha$. Use extensionality.
2. (A) Write the set of the multiples of $3$ in $\mathbb{Z}$ in the notation of the set builder, and say what the membership of $-6$ in it unfolds to.
3. (B) Use the theorem that sets are predicates to show that $\{x \mid p(x)\} = \{x \mid q(x)\}$ implies $p(x) \iff q(x)$ for each $x$.
4. (B) Let $\alpha = \{a, b, c\}$ with three different elements. List the sets of $\alpha$, and match each one with a map $\alpha \to \{0, 1\}$.
5. (B) Prove that the intersection $\bigcap S$ of a set $S$ of sets is the greatest lower bound of $S$ for the inclusion. What is $\bigcap S$ when $S$ is empty?
6. (C) Prove that the map $x \mapsto \{x\}$ from $\alpha$ to `Set α` is injective, but that no map from `Set α` to $\alpha$ is injective. Hint: for the second part, adapt the diagonal set of Cantor.

### Notes and history

The principle of comprehension, "each property defines a set", is the naive form of the notion of a set, and the paradox of Russell shows that it fails without restriction. Two standard repairs are in the textbooks. Axiomatic set theory restricts comprehension to the subsets of a given set, as in the axiom of separation of Zermelo. Type theory, in the line of Russell and of Church, gives each set a type of elements. Mathlib follows the second repair: a set lives inside an ambient type.

### Reference

<?reference?>
