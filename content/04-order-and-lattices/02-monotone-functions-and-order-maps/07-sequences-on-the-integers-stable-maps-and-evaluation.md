---
title: Sequences on the integers, stable maps and evaluation
kind: theory
modules:
  - Mathlib.Order.Monotone.Basic
  - Mathlib.Order.Monotone.Defs
  - Mathlib.Order.Hom.Basic
explains:
  E2: [strictMono_nat_of_lt_succ, antitone_nat_of_succ_le, strictAnti_nat_of_succ_lt, monotone_int_of_le_succ, antitone_int_of_succ_le, strictMono_int_of_lt_succ, strictAnti_int_of_succ_lt, IsStable, OrderEmbedding.toOrderHom, OrderHom.apply, OrderHom.coeFnHom]
  E1: auto
lower:
  strictMono_nat_of_lt_succ: "the strict form of monotone_nat_of_le_succ, the case of Nat.rel_of_forall_rel_succ_of_lt for the relation <"
  antitone_nat_of_succ_le: "the dual of monotone_nat_of_le_succ, by Antitone.dual_right"
  strictAnti_nat_of_succ_lt: "the dual of strictMono_nat_of_lt_succ, the same induction with the order reversed"
  monotone_int_of_le_succ: "the form of monotone_nat_of_le_succ on the integers, the case of Int.rel_of_forall_rel_succ_of_le for the relation ≤"
  antitone_int_of_succ_le: "the dual of monotone_int_of_le_succ"
  strictMono_int_of_lt_succ: "the strict form of monotone_int_of_le_succ, by Int.rel_of_forall_rel_succ_of_lt"
  strictAnti_int_of_succ_lt: "the dual of strictMono_int_of_lt_succ"
  IsStable: "a condition on a permutation that Tuple.sort satisfies by Tuple.isStable_sort; it is used for sorting and not for the theory of orders"
  OrderEmbedding.toOrderHom: "the passage from OrderEmbedding to OrderHom by forgetting that the map reflects the order, a coercion with OrderEmbedding.toOrderHom_coe"
  OrderHom.apply: "the evaluation at a point as a bundled monotone map, the composite of Pi.evalOrderHom with OrderHom.coeFnHom"
  OrderHom.coeFnHom: "the coercion of OrderHom to functions as a bundled monotone map, a restatement of the pointwise order of OrderHom"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sequences on the integers, stable maps and evaluation

### Overview

Section 1 proved that a sequence $a : \mathbb{N} \to \beta$ is monotone when $a_n \le a_{n+1}$ for each $n$. This section completes that result. It gives the four forms of the step criterion, for monotone, antitone, strictly monotone and strictly antitone sequences, and it extends them from $\mathbb{N}$ to $\mathbb{Z}$, where a sequence goes on without end in both directions. Then it defines the stable maps, the condition that a sorting algorithm keeps the order of equal entries, and it proves that a sort with this condition is unique. The last part treats three small maps between the spaces of monotone maps of Section 2: the coercion of a monotone map to a function, the evaluation at a point, and the passage from an order embedding to an order homomorphism.

In this section $\alpha$ and $\beta$ are preorders, and $\beta^{\mathrm{op}}$ is the dual order of Chapter 1, Section 2, in which $x \le y$ holds when $y \le x$ holds in $\beta$.

### Definitions

**Definition (Stable map).** Let $\alpha$ be a preorder, let $f : \alpha \to \gamma$ be a function to any type, and let $\sigma : \alpha \to \alpha$. The map $\sigma$ is stable for $f$ if, for all $i \le j$ in $\alpha$ with $f(\sigma(i)) = f(\sigma(j))$, also $\sigma(i) \le \sigma(j)$.

In Mathlib this is `IsStable f σ`, defined as `∀ ⦃i j⦄, i ≤ j → f (σ i) = f (σ j) → σ i ≤ σ j`. The condition uses only the equality of values of $f$ and no order on $\gamma$. So it does not change when the order on $\gamma$ is reversed, which is `isStable_toDual_comp_iff`.

The motivation is sorting. Let $f : \{0, \dots, n-1\} \to \gamma$ be a list of entries in a linear order. A sort is a permutation $\sigma$ such that $f \circ \sigma$ is monotone: the entry at position $i$ of the sorted list is $f(\sigma(i))$. If two entries are equal, a sort can put them in either order. A stable sort puts them in the order in which they were in the original list. The permutation `Tuple.sort f` of Mathlib is monotone by `Tuple.monotone_sort` and stable by `Tuple.isStable_sort`.

**Definition (The coercion as a monotone map).** Recall from Section 2 that $\alpha \to_o \beta$, the set of monotone maps, carries the pointwise order: $f \le g$ if $f(x) \le g(x)$ for each $x \in \alpha$. The set of all functions $\alpha \to \beta$ carries the same pointwise order. The coercion is the map from $\alpha \to_o \beta$ to $\alpha \to \beta$ that forgets the proof of monotonicity.

In Mathlib this map is `OrderHom.coeFnHom : (α →o β) →o α → β`, with `OrderHom.coeFnHom_coe` to evaluate it. It is itself a monotone map, by the proposition below.

**Definition (Evaluation at a point).** For $x \in \alpha$, the evaluation at $x$ is the map from $\alpha \to_o \beta$ to $\beta$ that sends $f$ to $f(x)$.

In Mathlib this is `OrderHom.apply x : (α →o β) →o β`. It is defined as the composite `(Pi.evalOrderHom x).comp OrderHom.coeFnHom`: first the coercion to functions, then the evaluation of a function at $x$, and `OrderHom.apply_coe` gives the same as a formula.

**Definition (An embedding as a homomorphism).** Each order embedding $f : \alpha \hookrightarrow_o \beta$ is monotone. The map $f$ seen as an element of $\alpha \to_o \beta$ is the order homomorphism of $f$.

In Mathlib this is `OrderEmbedding.toOrderHom f`, for preorders, and `OrderEmbedding.toOrderHom_coe` says that it has the same function as $f$. It uses `OrderEmbedding.monotone`.

### Theorems and proofs

**Theorem (The step criterion on $\mathbb{N}$).** Let $a : \mathbb{N} \to \beta$.

1. If $a_n \le a_{n+1}$ for each $n$, then $a$ is monotone.
2. If $a_n < a_{n+1}$ for each $n$, then $a$ is strictly monotone.
3. If $a_{n+1} \le a_n$ for each $n$, then $a$ is antitone.
4. If $a_{n+1} < a_n$ for each $n$, then $a$ is strictly antitone.

*Proof.* Parts 1 and 2 are the theorem "A sequence is monotone if each step goes up" of Section 1, proved there by induction on the length $k$ of the step from $m$ to $m + k$. For part 3, view $a$ as a sequence in $\beta^{\mathrm{op}}$. There the hypothesis says $a_n \le a_{n+1}$, so part 1 makes $a$ monotone into $\beta^{\mathrm{op}}$, which means that $a$ is antitone into $\beta$. Part 4 follows from part 2 in the same way. $\square$

In Mathlib the four parts are `monotone_nat_of_le_succ`, `strictMono_nat_of_lt_succ`, `antitone_nat_of_succ_le` and `strictAnti_nat_of_succ_lt`. All four come from one lemma for a relation: `Nat.rel_of_forall_rel_succ_of_le` asks for a reflexive and transitive relation $r$ with $r(a_n, a_{n+1})$ for each $n$, and gives $r(a_m, a_n)$ for $m \le n$, and `Nat.rel_of_forall_rel_succ_of_lt` asks only for a transitive relation and gives the same for $m < n$.

**Theorem (The step criterion on $\mathbb{Z}$).** Let $a : \mathbb{Z} \to \beta$. If $a_n \le a_{n+1}$ for each $n \in \mathbb{Z}$, then $a$ is monotone. If $a_n < a_{n+1}$ for each $n$, then $a$ is strictly monotone. The two dual statements, with $a_{n+1} \le a_n$ and with $a_{n+1} < a_n$, give an antitone and a strictly antitone sequence.

*Proof.* Let $m \le n$ in $\mathbb{Z}$. Then $n = m + k$ for a natural number $k$. Define $b : \mathbb{N} \to \beta$ by $b_j = a_{m + j}$. Then $b_j = a_{m+j} \le a_{m+j+1} = b_{j+1}$ for each $j$, so $b$ is monotone by the theorem on $\mathbb{N}$, and $a_m = b_0 \le b_k = a_n$. The strict case is the same, with $m < n$, so $k \ge 1$, and the strict form of the theorem on $\mathbb{N}$ gives $b_0 < b_k$. The dual statements follow by the passage to $\beta^{\mathrm{op}}$, as in the proof on $\mathbb{N}$. $\square$

In Mathlib the four results are `monotone_int_of_le_succ`, `strictMono_int_of_lt_succ`, `antitone_int_of_succ_le` and `strictAnti_int_of_succ_lt`, and the lemmas for a relation are `Int.rel_of_forall_rel_succ_of_le` and `Int.rel_of_forall_rel_succ_of_lt`. The proof works because each $n \ge m$ is reached from $m$ by finitely many steps of $+1$. The criterion fails on $\mathbb{Q}$ or $\mathbb{R}$, where no such steps exist, as an example below shows.

**Proposition (A monotone sequence on $\mathbb{Z}$ skips the gaps).** Let $a : \mathbb{Z} \to \beta$ be monotone, let $n \in \mathbb{Z}$, and let $x \in \beta$ satisfy $a_n < x < a_{n+1}$. Then $a_m \ne x$ for each $m \in \mathbb{Z}$.

*Proof.* Suppose $a_m = x$. If $m \le n$, then $x = a_m \le a_n$, which contradicts $a_n < x$. If $m \ge n + 1$, then $a_{n+1} \le a_m = x$, which contradicts $x < a_{n+1}$. Each integer $m$ satisfies $m \le n$ or $m \ge n + 1$. $\square$

In Mathlib this is `Monotone.ne_of_lt_of_lt_int`, and `Monotone.ne_of_lt_of_lt_nat` is the form on $\mathbb{N}$.

**Proposition (A stable sort is unique).** Let $\gamma$ be a linear order, let $f : \{0, \dots, n-1\} \to \gamma$, and let $\sigma$ and $\tau$ be permutations of $\{0, \dots, n-1\}$. If $f \circ \sigma$ and $f \circ \tau$ are monotone and $\sigma$ and $\tau$ are stable for $f$, then $\sigma = \tau$.

*Proof.* Let $v \in \gamma$, let $P_v = \{i : f(i) = v\}$ be the positions of the entry $v$, and let $c$ be the number of positions $i$ with $f(i) < v$. Since $f \circ \sigma$ is monotone, the indices $i$ with $f(\sigma(i)) < v$ come before the indices with $f(\sigma(i)) = v$, and these come before the indices with $f(\sigma(i)) > v$. Since $\sigma$ is a bijection, these three sets have the sizes of the corresponding sets of positions. So the set $I_v = \{i : f(\sigma(i)) = v\}$ is the interval of the $|P_v|$ indices that start at $c$, and $\sigma$ maps $I_v$ onto $P_v$. Stability and injectivity make this map strictly monotone. A strictly monotone bijection between two finite linear orders of the same size is unique: it sends the $k$-th element to the $k$-th element. The same holds for $\tau$, with the same interval $I_v$ and the same set $P_v$. So $\sigma$ and $\tau$ agree on each $I_v$, and the sets $I_v$ cover $\{0, \dots, n-1\}$. $\square$

In Mathlib the permutation `Tuple.sort f` has both properties, so it is the unique stable sort, and `Tuple.sort_eq_refl_iff_monotone` says that it is the identity exactly when $f$ is already monotone.

**Proposition (Coercion and evaluation are monotone).** The coercion from $\alpha \to_o \beta$ to the functions $\alpha \to \beta$ is monotone, and it reflects the order. For each $x \in \alpha$, the evaluation $f \mapsto f(x)$ from $\alpha \to_o \beta$ to $\beta$ is monotone.

*Proof.* Both $\alpha \to_o \beta$ and $\alpha \to \beta$ carry the pointwise order. So $f \le g$ in $\alpha \to_o \beta$ holds exactly when $f(y) \le g(y)$ for each $y$, which is $f \le g$ as functions. This proves the first claim. If $f \le g$, then in particular $f(x) \le g(x)$, which is the second claim. $\square$

In Mathlib the first claim is `OrderHom.coe_le_coe` and `OrderHom.le_def`, the bundled maps are `OrderHom.coeFnHom` and `OrderHom.apply`, and the evaluation of a function at a point is `Pi.evalOrderHom` of Section 5.

**Proposition (Embeddings among homomorphisms).** Let $\alpha$ be a partial order. A monotone map $f : \alpha \to \beta$ comes from an order embedding exactly when $f(a) \le f(b)$ implies $a \le b$. Two order embeddings with the same order homomorphism are equal.

*Proof.* An order embedding reflects the order by definition. Conversely, let $f$ reflect the order. Then $f(a) \le f(b) \iff a \le b$ for all $a$ and $b$. If $f(a) = f(b)$, then $a \le b$ and $b \le a$, so $a = b$ by antisymmetry, and $f$ is injective. So $f$ is an order embedding. For the second claim, an order embedding is determined by its function, and the order homomorphism has the same function. $\square$

In Mathlib the first claim is the construction `OrderEmbedding.ofMapLEIff`, and the passage in the other direction is `OrderEmbedding.toOrderHom`. For a linear order $\alpha$ a strictly monotone map already reflects the order, which gives `OrderEmbedding.ofStrictMono` of Section 2.

### Examples

**Example (Powers of two on the integers).** Let $a_n = 2^n$ for $n \in \mathbb{Z}$, as a rational number. Then $a_{n+1} = 2 a_n > a_n$, since $a_n > 0$. The step criterion on $\mathbb{Z}$ makes $a$ strictly monotone. A direct proof would compare $2^m$ and $2^n$ for integers of any sign; the criterion needs only one step.

**Example (Halving on the integers).** Let $a_n$ be the largest integer $k$ with $2k \le n$. Then $a_{n+1} \in \{a_n, a_n + 1\}$, so $a_n \le a_{n+1}$, and $a$ is monotone. It is not strictly monotone, since $a_0 = a_1 = 0$. The proposition on gaps does not apply, because no integer lies strictly between $a_n$ and $a_{n+1}$.

**Example (The criterion fails without successors).** Let $f : \mathbb{R} \to \mathbb{R}$ send $x$ to $x - \lfloor x \rfloor$, the fractional part. Then $f(x + 1) = f(x)$, so $f(x) \le f(x + 1)$ for each $x$. But $f$ is not monotone: $f(0.5) = 0.5$ and $f(1) = 0$. The step from $x$ to $x + 1$ does not reach the points in between.

**Example (A stable and an unstable sort).** Let the list be $f = (2, 1, 2, 1)$, at the positions $0, 1, 2, 3$. A sort must put the two entries $1$ first and the two entries $2$ last. The stable sort takes the entries $1$ from the positions $1, 3$ in this order and the entries $2$ from the positions $0, 2$, so $\sigma = (1, 3, 0, 2)$ as a list of values. The permutation $(3, 1, 0, 2)$ also sorts the list, but it is not stable, since it takes position $3$ before position $1$ for two equal entries.

**Example (Evaluation is not an embedding).** Let $\alpha = \{0, 1\}$ with $0 < 1$ and $\beta = \{0, 1\}$. The monotone maps $\alpha \to \beta$ are the constant maps $0$ and $1$ and the identity, with $0 \le \mathrm{id} \le 1$. The evaluation at $0$ sends them to $0$, $0$ and $1$. So it is monotone but not injective, and in particular not an order embedding. The coercion to functions, in contrast, reflects the order.

### The library around it

- `Monotone.ne_of_lt_of_lt_nat` and `Monotone.ne_of_lt_of_lt_int`: a monotone sequence takes no value strictly between two consecutive values, the proposition on gaps.
- `Nat.rel_of_forall_rel_succ_of_le` and `Nat.rel_of_forall_rel_succ_of_lt`: the step criterion for any transitive relation on a sequence on `ℕ`, with `Int.rel_of_forall_rel_succ_of_le` and `Int.rel_of_forall_rel_succ_of_lt` for `ℤ`.
- `Monotone.dual_right` and `Antitone.dual_right`: the passage between monotone and antitone maps by the dual order of the target, as in the proofs above.
- `isStable_toDual_comp_iff`: stability does not depend on the order of the codomain.
- `Tuple.sort`, `Tuple.monotone_sort` and `Tuple.isStable_sort`: the stable sort of a tuple `Fin n → α` and its two properties.
- `OrderHom.coeFnHom_coe` and `OrderHom.apply_coe`: the functions of the coercion and of the evaluation.
- `OrderEmbedding.toOrderHom_coe`: the order homomorphism of an embedding has the same function.
- `OrderEmbedding.ofMapLEIff`: an order embedding from a map that keeps and reflects `≤`, on a partial order.

### Exercises

1. (A) Use the step criterion to show that $n \mapsto n^3$ is strictly monotone on $\mathbb{Z}$. *Hint:* $(n+1)^3 - n^3 = 3n^2 + 3n + 1$.
2. (A) Find the stable sort of the list $(3, 1, 3, 2, 1)$, and count the permutations that sort it.
3. (B) Let $a : \mathbb{Z} \to \beta$ satisfy $a_{n+2} \le a_n$ for each $n$. Show by an example that $a$ need not be antitone, and show that $n \mapsto a_{2n}$ is antitone.
4. (B) Show that a map $\sigma$ with $\sigma(i) = i$ for each $i$ is stable for each $f$, and that a permutation is stable for an injective $f$.
5. (B) Show that the coercion from $\alpha \to_o \beta$ to $\alpha \to \beta$ is an order embedding, and that the evaluation maps at all points together determine the order on $\alpha \to_o \beta$: $f \le g$ exactly when $f(x) \le g(x)$ for each $x$.
6. (C) Let $a : \mathbb{Z} \to \mathbb{Z}$ be strictly monotone. Show that $a_n - n$ is monotone, and deduce that $a_n = n + c$ for a constant $c$ if $a$ is also surjective. *Hint:* $a_{n+1} \ge a_n + 1$; for the second part, use the proposition on gaps.

### Notes and history

The step criterion is the form of induction that the theory of monotone sequences uses most, and on $\mathbb{Z}$ it needs induction from an arbitrary starting point. Stable sorting is a notion from computer science: merge sort and insertion sort are stable, and stability is the reason why two stable sorts, first by a second key and then by a first key, sort by the pair of keys. The maps of the last part are the first steps of the study of $\alpha \to_o \beta$ as an order, which Section 5 and the chapter on complete lattices continue.

### Reference

<?reference?>
