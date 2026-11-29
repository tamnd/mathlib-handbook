---
title: The infinite pigeonhole principle
kind: theory
modules:
  - Mathlib.Data.Fintype.Pigeonhole
explains:
  E3: [Finite.exists_infinite_fiber]
  E2: [Finite.exists_ne_map_eq_of_infinite, not_injective_infinite_finite, Function.Embedding.isEmpty_of_card_lt]
  E1: auto
lower:
  Finite.exists_ne_map_eq_of_infinite: "the weak form of Finite.exists_infinite_fiber, the main theorem of the section"
  Function.Embedding.isEmpty_of_card_lt: "the form for embeddings of the finite pigeonhole principle Fintype.exists_ne_map_eq_of_card_lt of Section 1"
families: []
requires: [V03.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The infinite pigeonhole principle

### Overview

The pigeonhole principle of Section 1 puts $n + 1$ pigeons into $n$ holes and finds a hole with two pigeons. This section puts infinitely many pigeons into finitely many holes. Then some hole holds infinitely many pigeons. This is the infinite pigeonhole principle, and it is the strong form of the principle for infinite types.

The infinite form is a standard tool outside combinatorics. A bounded sequence of integers takes only finitely many values, so it takes one value infinitely often, and it has a constant subsequence. The same idea gives the infinite theorem of Ramsey (Exercise 6) and many compactness arguments of analysis.

The proof is short. If each hole held only finitely many pigeons, the pigeons would be a finite union of finite sets, so there would be only finitely many pigeons. The section makes this argument precise with the finsets of Chapter 3. It also derives the weak form: a map from an infinite type to a finite type is not injective.

### Definitions

A map $f : \alpha \to \beta$ is a placement of pigeons: the elements of $\alpha$ are the pigeons, the elements of $\beta$ are the holes, and $f(x)$ is the hole of $x$.

**Definition (Finite type, infinite type).** A type $\alpha$ is *finite* when some finset $U$ of $\alpha$ contains each element of $\alpha$. The type is *infinite* when it is not finite, that is, when no finset contains all its elements.

A finite type is a type with a finite type structure in the sense of Section 1, but the definition asks only that such a finset exists. It does not choose one. This difference matters in Lean, and not on paper. The first properties follow from the definition.

1. The type $\mathbb{N}$ is infinite. A nonempty finset $U$ of $\mathbb{N}$ has a largest member $m$, and then $m + 1 \notin U$. The empty finset does not contain $0$.
2. An infinite type has two different elements. The empty type is finite, with $U = \emptyset$. A type with exactly one element $a$ is finite, with $U = \{a\}$.
3. A type $\alpha$ with an injective map $g : \alpha \to \beta$ into a finite type $\beta$ is finite. Let the finset $V$ contain each element of $\beta$, and let $W \subseteq V$ be the finset of the $y$ with $y = g(x)$ for some $x$. For $y \in W$ this $x$ is unique, because $g$ is injective. Call it $h(y)$. The image $U = h(W)$ is a finset of $\alpha$. For each $x \in \alpha$, $g(x) \in W$ and $h(g(x)) = x$, so $x \in U$.

Mathlib states finiteness as the class `Finite α`, a proposition, and infiniteness as the class `Infinite α`. Chapter 5 gives the theory of both. The lemma `not_finite_iff_infinite` says that a type is infinite exactly when it is not finite, as in the definition above. The class `Fintype α` of Section 1 is data, and `Fintype.ofFinite` makes it from `Finite α` with a choice.

**Definition (Fiber).** Let $f : \alpha \to \beta$ and $y \in \beta$. The *fiber* of $f$ over $y$ is the set $f^{-1}(\{y\}) = \{x \in \alpha \mid f(x) = y\}$.

The fiber over $y$ holds the pigeons in the hole $y$. Each $x \in \alpha$ lies in exactly one fiber, the fiber over $f(x)$. So the nonempty fibers of $f$ form a partition of $\alpha$, as in Chapter 1, Section 2. In Mathlib the fiber is the preimage `f ⁻¹' {y}`, and a membership in it unfolds to $f(x) = y$ with `Set.mem_preimage` and `Set.mem_singleton_iff`.

### Theorems and proofs

**Theorem (Infinite pigeonhole principle).** Let $\alpha$ be an infinite type, let $\beta$ be a finite type and let $f : \alpha \to \beta$. Then some fiber $f^{-1}(\{y\})$ is infinite.

The idea of the proof: if all the fibers were finite, the union of the fibers would be a finite union of finite sets. This union is all of $\alpha$, so $\alpha$ would be finite.

*Proof.* Assume, for a contradiction, that each fiber of $f$ is finite. Let $B$ be a finset that contains each element of $\beta$. It exists because $\beta$ is finite. For each $y \in B$ the fiber $f^{-1}(\{y\})$ is a finite set, so there is a finset $F_y$ of $\alpha$ with $x \in F_y$ if and only if $f(x) = y$. There are only finitely many $y \in B$, so this choice of one finset for each $y$ needs no axiom of choice beyond a finite number of choices.

Let $U$ be the union of the finsets $F_y$ for $y \in B$. This is the union of a family of finsets over a finset, so $U$ is a finset of $\alpha$ (Chapter 3, Section 3). A member of $U$ is a member of some $F_y$.

Let $x \in \alpha$ and put $y = f(x)$. Then $y \in B$, because $B$ contains each element of $\beta$. And $x \in F_y$, because $f(x) = y$. So $x \in U$. Thus the finset $U$ contains each element of $\alpha$, and $\alpha$ is finite. This contradicts the hypothesis that $\alpha$ is infinite. So some fiber is infinite. $\square$

::: mathlib
`Finite.exists_infinite_fiber` · `Mathlib.Data.Fintype.Pigeonhole`

The statement is `∃ y, Infinite ↑(f ⁻¹' {y})` for `f : α → β`, with `[Infinite α] [Finite β]`. The fiber is a set, and `Infinite` applies to its type. The proof in Mathlib is the proof above: it builds a `Fintype α` instance from the finsets of the fibers and gets a contradiction from `Fintype.false`.

<?decl Finite.exists_infinite_fiber?>
:::

Both hypotheses are needed. If $\beta$ is infinite, the identity map of $\mathbb{N}$ has only fibers with one element. If $\alpha$ is finite, each subset of $\alpha$ is finite, so no fiber is infinite. The counterexamples below give the details.

**Theorem (Weak infinite pigeonhole principle).** Let $\alpha$ be an infinite type, let $\beta$ be a finite type and let $f : \alpha \to \beta$. Then there are $x \neq x'$ in $\alpha$ with $f(x) = f(x')$. So $f$ is not injective.

*Proof.* By the infinite pigeonhole principle, some fiber $f^{-1}(\{y\})$ is infinite. An infinite set has two different elements, by the second property of finite types applied to the fiber as a type. Call them $x \neq x'$. Both lie in the fiber over $y$, so $f(x) = y = f(x')$. $\square$

A second proof uses the third property of finite types: if $f$ were injective, then $\alpha$ would be finite, because $\beta$ is finite.

::: mathlib
`Finite.exists_ne_map_eq_of_infinite` · `Mathlib.Data.Fintype.Pigeonhole`

The statement is `∃ x y, x ≠ y ∧ f x = f y`, with the hypotheses `[Infinite α] [Finite β]`. The form with injectivity is `not_injective_infinite_finite`, in `Mathlib.Data.Fintype.EquivFin`. Mathlib proves the weak form from it, by the second proof above, and not from the strong form.

<?decl Finite.exists_ne_map_eq_of_infinite?>
:::

::: mathlib
`not_injective_infinite_finite` · `Mathlib.Data.Fintype.EquivFin`

The statement is `¬Function.Injective f` for `f : α → β` with `[Infinite α] [Finite β]`. Its contrapositive is `Finite.of_injective`: a type with an injection into a finite type is finite.

<?decl not_injective_infinite_finite?>
:::

**Corollary (No embedding into a smaller type).** Let $\alpha$ and $\beta$ be finite types with $|\beta| < |\alpha|$. Then there is no injective map $\alpha \to \beta$.

*Proof.* By the finite pigeonhole principle of Section 1, each map $f : \alpha \to \beta$ has $x \ne x'$ with $f(x) = f(x')$, so it is not injective. $\square$

::: mathlib
`Function.Embedding.isEmpty_of_card_lt` · `Mathlib.Data.Fintype.Pigeonhole`

The statement is `IsEmpty (α ↪ β)` from `Fintype.card β < Fintype.card α`. An embedding `α ↪ β` is an injective map with its proof of injectivity. The converse direction is `Function.Embedding.nonempty_of_card_le`: if $|\alpha| \le |\beta|$, an embedding exists.

<?decl Function.Embedding.isEmpty_of_card_lt?>
:::

The finite pigeonhole principle of Section 1 compares two numbers, $|\beta| < |\alpha|$. The infinite principles compare two kinds of type, infinite and finite, and they need no number at all. The finite principle does not imply the infinite one: an infinite type has no card in $\mathbb{N}$ to compare.

### Examples

**Example (Parity).** Let $f : \mathbb{N} \to \{0, 1\}$ send $n$ to the remainder of $n$ on division by $2$. The fiber over $0$ is the set of even numbers, and the fiber over $1$ is the set of odd numbers. Both are infinite. So here each fiber is infinite, more than the theorem says.

**Example (Last digits of squares).** Let $f(n)$ be the last decimal digit of $n^2$, for $n \in \mathbb{N}$. The last digit of $n^2$ depends only on the last digit $d$ of $n$, and the squares of $d = 0, 1, \ldots, 9$ end in $0, 1, 4, 9, 6, 5, 6, 9, 4, 1$. So $f$ takes only the six values $0, 1, 4, 5, 6, 9$, and the fiber over each of them is infinite. For example, the fiber over $6$ contains each $n$ that ends in $4$ or in $6$. The fibers over $2, 3, 7, 8$ are empty. The theorem gives one infinite fiber, and the computation finds all six.

**Example (A constant subsequence).** Let $a : \mathbb{N} \to \mathbb{Z}$ be a sequence with $|a_n| \le M$ for each $n$. The values lie in the finite set $\{-M, \ldots, M\}$ of $2M + 1$ integers. By the infinite pigeonhole principle, some value $c$ has an infinite fiber $I = \{n \mid a_n = c\}$. An infinite subset of $\mathbb{N}$ has no largest member, because $\{0, \ldots, m\}$ is finite. So $I$ has members $n_0 < n_1 < n_2 < \cdots$, each chosen above the one before it, and $a_{n_k} = c$ for each $k$. For $a_n = (-1)^n$, the theorem gives the value $1$ on the even indices or the value $-1$ on the odd indices.

**Counterexample (The holes must be finite).** Let $f : \mathbb{N} \to \mathbb{N}$ be the identity. The fiber over $y$ is $\{y\}$, with one element. So no fiber is infinite, and the map is injective. The hypothesis that $\beta$ is finite fails, and both conclusions fail with it.

**Counterexample (One hole, not each hole).** Let $f : \mathbb{N} \to \{0, 1\}$ with $f(0) = 0$ and $f(n) = 1$ for $n \ge 1$. The fiber over $0$ is $\{0\}$, which is finite, and the fiber over $1$ is infinite. So the theorem cannot ask that each fiber is infinite. It gives one infinite fiber, and the other fibers can be finite or empty.

### The library around it

The file `Mathlib.Data.Fintype.Pigeonhole` holds the three forms of the pigeonhole principle for types. The finite form `Fintype.exists_ne_map_eq_of_card_lt` is in Section 1. The two infinite forms are `Finite.exists_ne_map_eq_of_infinite` and `Finite.exists_infinite_fiber`. The strong finite form with a bound on the size of a fiber, `Fintype.exists_lt_card_fiber_of_mul_lt_card`, is in `Mathlib.Combinatorics.Pigeonhole`, and Section 2 proves it.

The facts about infinite types that the proofs use are in `Mathlib.Data.Fintype.EquivFin`: `Fintype.false` says that an infinite type has no `Fintype` instance, `Infinite.exists_notMem_finset` gives an element outside each finset, and `Finite.of_injective` passes finiteness back along an injection. Chapter 5 gives these results with proofs. For sets, an infinite fiber is often stated with `Set.Infinite`, and `Set.infinite_coe_iff` converts between `Infinite ↥s` and `s.Infinite`.

The version for cardinals is `Cardinal.exists_infinite_fiber` in `Mathlib.SetTheory.Cardinal.Pigeonhole`: if $|\alpha| < |\beta|$ and $\beta$ is infinite, then a map $\beta \to \alpha$ has an infinite fiber. The volume on set theory treats it.

### Exercises

1. (A) Let $f : \mathbb{N} \to \{0, 1, 2\}$ send $n$ to its remainder on division by $3$. Describe the three fibers, and show that each of them is infinite.
2. (A) Give a map $\mathbb{N} \to \{0, 1, 2\}$ with exactly one infinite fiber, and a map with exactly two infinite fibers.
3. (B) Prove the weak infinite pigeonhole principle by the second proof: show that an injective map from $\alpha$ to a finite type makes $\alpha$ finite, with the card of an image of Chapter 3, Section 1.
4. (B) Let $p_0, p_1, p_2, \ldots$ be infinitely many different points of $\mathbb{Z}^2$. Prove that there are $i \neq j$ such that the midpoint of $p_i$ and $p_j$ lies in $\mathbb{Z}^2$. Hint: send a point $(a, b)$ to the pair of the parities of $a$ and $b$.
5. (B) Let $a : \mathbb{N} \to \mathbb{R}$ take only finitely many values. Prove that $a$ has a constant subsequence. Then prove that $a$ converges if and only if it is constant from some index on.
6. (C) Color each $2$-subset of $\mathbb{N}$ red or blue. Prove that there is an infinite set $H \subseteq \mathbb{N}$ whose $2$-subsets all have the same color. Hint: pick $x_0 = 0$ and apply the infinite pigeonhole principle to the colors of the pairs $\{x_0, n\}$ to get an infinite set $A_1$ and a color $c_0$. Repeat inside $A_1$, and apply the principle once more to the colors $c_0, c_1, \ldots$.

### Notes and history

The pigeonhole principle has the name "Schubfachprinzip", the drawer principle, after Dirichlet, as Section 1 says. The infinite form is the base case of the infinite theorem of Ramsey, and Exercise 6 gives the case of pairs. Textbooks of analysis use the same idea for the theorem of Bolzano and Weierstrass: halve an interval that holds infinitely many terms of a sequence, and keep a half that still holds infinitely many. The book *Ramsey Theory* of Graham, Rothschild and Spencer gives the infinite theorem of Ramsey in full.

In Mathlib, the proof of the strong form needs a `Fintype β` instance, and it gets one from `Finite β` with `nonempty_fintype`. The statement itself uses only the propositions `Finite` and `Infinite`, so a user does not need to give a finset.

### Reference

<?reference?>
