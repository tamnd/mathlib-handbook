---
title: Recursion, folds and the multiset order
kind: theory
modules:
  - Mathlib.Data.Multiset.ZeroCons
  - Mathlib.Data.Multiset.MapFold
  - Mathlib.Data.Multiset.DershowitzManna
explains:
  E3: [Multiset.IsDershowitzMannaLT, Multiset.wellFounded_isDershowitzMannaLT]
  E2: [Multiset.rec, Multiset.foldr, Multiset.foldl]
  E1: auto
lower:
  Multiset.rec: "the recursion principle of the quotient type Multiset; Multiset.induction_on is its form for propositions, which proofs use"
  Multiset.foldr: "the fold behind Multiset.prod, by Multiset.prod_eq_foldr; Multiset.fold is its form for a commutative and associative operation"
  Multiset.foldl: "the left fold, a variant of Multiset.foldr; Multiset.foldr_swap relates the two"
families: []
requires: [V01.C02, V03.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Recursion, folds and the multiset order

### Overview

A multiset is a list up to order, by Section 1. A function on lists gives a function on multisets only when it does not see the order. This section turns that rule into the recursion principle of multisets, and into the folds, which compute a value from the elements of a multiset one at a time.

The second subject is an order on multisets. Let $\alpha$ be ordered. Replace one element $a$ of a multiset by any finite number of elements below $a$. The result is smaller in the order of Dershowitz and Manna. The main theorem says that this order is well founded when the order on $\alpha$ is well founded: no infinite chain goes down. This is a standard tool to prove that a process stops. For example, the process that replaces a number $n > 0$ of a multiset by a million copies of $n - 1$ stops, though the number of elements can grow at each step.

Section 4 lists the API of the folds and of the order. Here the focus is on the definitions and on the proof of the theorem.

### Definitions

In this section $\alpha$ and $\beta$ are types, $s$ and $t$ are multisets of $\alpha$, and $a ::_m s$ is the multiset $s$ with one more copy of $a$.

**Definition (Recursion on multisets).** Let $C(s)$ be a type for each multiset $s$. Let $c_0 \in C(0)$, and let $c$ give for each $a$, $s$ and $x \in C(s)$ a value $c(a, s, x) \in C(a ::_m s)$. Assume that two steps in either order give the same value:
$$c(a, b ::_m s, c(b, s, x)) = c(b, a ::_m s, c(a, s, x)).$$
Then there is a unique function $F$ with $F(0) = c_0$ and $F(a ::_m s) = c(a, s, F(s))$.

The condition is needed, because $a ::_m b ::_m s = b ::_m a ::_m s$. Without it, the two ways to compute $F$ on this multiset could give two values. For a proof by induction the values are proofs, and two proofs of the same statement are equal. So the condition holds with no work, and the principle becomes the induction on multisets of Section 3.

::: mathlib
`Multiset.rec` · `Mathlib.Data.Multiset.ZeroCons`

`Multiset.rec C_0 C_cons C_cons_heq m` is the value $F(m)$. The type of the value depends on the multiset, so the condition is a heterogeneous equality. `Multiset.recOn` takes the multiset first, and `Multiset.induction_on` is the form for propositions, with no condition.

<?decl Multiset.rec?>
:::

**Definition (Right fold).** Let $f : \alpha \to \beta \to \beta$ be *left commutative*: $f(a, f(a', x)) = f(a', f(a, x))$ for all $a, a', x$. For $b \in \beta$, the *right fold* is the function with
$$\operatorname{foldr}(f, b, 0) = b, \qquad \operatorname{foldr}(f, b, a ::_m s) = f(a, \operatorname{foldr}(f, b, s)).$$

So on the multiset of the list $[a_1, \ldots, a_n]$ the value is $f(a_1, f(a_2, \ldots f(a_n, b) \cdots))$. The condition of the recursion principle is the left commutativity of $f$. For example, the product of a multiset of a commutative monoid is $\operatorname{foldr}(\cdot, 1, s)$, and the map $f(a, x) = a \cdot x$ is left commutative because the multiplication is commutative and associative.

::: mathlib
`Multiset.foldr` · `Mathlib.Data.Multiset.MapFold`

`Multiset.foldr f b s` asks for an instance `LeftCommutative f`. Its rules are `Multiset.foldr_zero`, `Multiset.foldr_cons` and `Multiset.foldr_add`, and `Multiset.coe_foldr` computes it on a list. The product `Multiset.prod` is defined with it, by `Multiset.prod_eq_foldr`.

<?decl Multiset.foldr?>
:::

**Definition (Left fold).** Let $f : \beta \to \alpha \to \beta$ be *right commutative*: $f(f(x, a), a') = f(f(x, a'), a)$. The *left fold* is the function with
$$\operatorname{foldl}(f, b, 0) = b, \qquad \operatorname{foldl}(f, b, a ::_m s) = \operatorname{foldl}(f, f(b, a), s).$$

::: mathlib
`Multiset.foldl` · `Mathlib.Data.Multiset.MapFold`

`Multiset.foldl f b s` asks for an instance `RightCommutative f`. Its rules are `Multiset.foldl_zero`, `Multiset.foldl_cons` and `Multiset.foldl_add`. With the arguments of $f$ exchanged, it is the right fold, by `Multiset.foldr_swap`.

<?decl Multiset.foldl?>
:::

**Definition (Dershowitz and Manna order).** Let $\alpha$ be a preorder. For multisets $M$ and $N$ of $\alpha$, put $M <_{\mathrm{DM}} N$ when there are multisets $X$, $Y$ and $Z$ with

1. $Z \ne 0$,
2. $M = X + Y$ and $N = X + Z$,
3. for each $y \in Y$ there is $z \in Z$ with $y < z$.

So $N$ goes down to $M$ when a nonzero part $Z$ of $N$ is replaced by a multiset $Y$, and each element of $Y$ is below some element of $Z$. The multiset $Y$ can be empty, and it can have more elements than $Z$. The condition $Z \ne 0$ makes the relation irreflexive.

::: mathlib
`Multiset.IsDershowitzMannaLT` · `Mathlib.Data.Multiset.DershowitzManna`

`Multiset.IsDershowitzMannaLT M N` is the statement `∃ X Y Z, Z ≠ ∅ ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, y < z`, for a preorder on `α`, where `∅` is the multiset $0$. It is transitive, by `Multiset.IsDershowitzMannaLT.trans`. It is a relation, not the order of the class of orders on multisets, because `Multiset α` already has the order of inclusion.

<?decl Multiset.IsDershowitzMannaLT?>
:::

### Theorems and proofs

**Proposition (The folds are well defined).** If $f$ is left commutative, the right fold of a multiset does not depend on the list that represents it. Also, $\operatorname{foldr}(f, b, s + t) = \operatorname{foldr}(f, \operatorname{foldr}(f, b, t), s)$.

*Proof.* By Section 1, two lists represent the same multiset when one is a permutation of the other, and each permutation is a chain of swaps of two adjacent elements. A swap of $a$ and $a'$ in the list changes $f(a, f(a', x))$ into $f(a', f(a, x))$ in the value, and left commutativity says that this does not change it. For the second claim, use induction on $s$. For $s = 0$ both sides are $\operatorname{foldr}(f, b, t)$. For $a ::_m s$, both sides are $f(a, \cdot)$ applied to the two sides for $s$. $\square$

The rest of the section works with a relation that is well founded. A point $x$ is *accessible* for a relation $r$ when each $y$ with $r(y, x)$ is accessible. This is an inductive definition: the points with no predecessor are accessible first. The relation is *well founded* when each point is accessible, and this is the same as the absence of an infinite chain $\cdots\ r\ x_2\ r\ x_1\ r\ x_0$ when the axiom of choice is available. Two facts are used.

1. If $r(x, y)$ implies $r'(x, y)$ and $r'$ is well founded, then $r$ is well founded. The proof is an induction on the accessibility for $r'$.
2. If $r$ is well founded, then its transitive closure $r^+$ is well founded. The proof is an induction on the accessibility for $r$: if $y\ r^+\ x$, then $y\ r\ x$, or $y\ r^+\ z$ for some $z\ r\ x$. In both cases the induction hypothesis gives the accessibility of $y$ for $r^+$.

**Definition (One step).** Put $M <_1 N$ when there are $N'$, $a$ and $K$ with $N = a ::_m N'$, $M = N' + K$, and $k < a$ for each $k \in K$. This is the order $<_{\mathrm{DM}}$ with one element in $Z$.

**Lemma 1.** Let $a \in \alpha$. Assume that $b ::_m M$ is accessible for $<_1$ for each $b < a$ and each accessible $M$. Then $a ::_m M$ is accessible for each accessible $M$.

*Proof.* Use induction on the accessibility of $M$: assume that $a ::_m M'$ is accessible for each $M' <_1 M$. Let $P <_1 a ::_m M$. So $a ::_m M = c ::_m N'$ and $P = N' + K$ with $k < c$ for each $k \in K$. It is enough to show that $P$ is accessible.

If $c = a$, then $N' = M$ and $P = M + K$. Show by induction on $K$ that $M + K$ is accessible when each element of $K$ is below $a$. For $K = 0$ this is the accessibility of $M$. For $k ::_m K$, the multiset $M + K$ is accessible by induction, and $k < a$, so $k ::_m (M + K)$ is accessible by the hypothesis on $a$.

If $c \ne a$, then $c \in M$, because the count of $c$ is the same on the two sides of $a ::_m M = c ::_m N'$. Write $M = c ::_m M''$. Then $a ::_m c ::_m M'' = c ::_m N'$, so $N' = a ::_m M''$, and $P = a ::_m (M'' + K)$. Now $M'' + K <_1 c ::_m M'' = M$, so the induction hypothesis says that $a ::_m (M'' + K)$ is accessible. $\square$

**Lemma 2.** Let the order $<$ on $\alpha$ be well founded. Then $a ::_m M$ is accessible for $<_1$ for each $a$ and each accessible $M$.

*Proof.* Use well founded induction on $a$. The induction hypothesis for $a$ is the hypothesis of Lemma 1, and Lemma 1 gives the claim for $a$. $\square$

**Lemma 3.** Let the order $<$ on $\alpha$ be well founded. Then the relation $<_1$ is well founded.

*Proof.* Show that each multiset is accessible, by induction on multisets. The multiset $0$ is accessible, because it has no predecessor: $0 = a ::_m N'$ is impossible. If $M$ is accessible, then $a ::_m M$ is accessible by Lemma 2. $\square$

**Lemma 4.** If $M <_{\mathrm{DM}} N$, then $M <_1^+ N$, where $<_1^+$ is the transitive closure of $<_1$.

*Proof.* Show by induction on $n \ge 1$: for all $X$, $Y$ and $Z$ with $|Z| = n$ that satisfy the three conditions, $X + Y <_1^+ X + Z$. For $n = 1$, $Z = \{z\}$ and each $y \in Y$ is below $z$, so $X + Y <_1 X + Z$ with $N' = X$, $a = z$ and $K = Y$.

For $n \ge 2$, write $Z = z ::_m Z'$ with $Z' \ne 0$. Split $Y = Y_1 + Y_2$, where $Y_2$ holds the elements of $Y$ that are below some element of $Z'$. Each element of $Y_1$ is below some element of $Z$ and below no element of $Z'$, so it is below $z$. Hence $X + Y_1 + Z' <_1 X + Z' + \{z\} = X + Z$. Next, $X + Y = (X + Y_1) + Y_2$ and $X + Y_1 + Z' = (X + Y_1) + Z'$, where $|Z'| = n - 1$ and each element of $Y_2$ is below an element of $Z'$. The induction hypothesis with $X + Y_1$ in place of $X$ gives $X + Y <_1^+ X + Y_1 + Z'$. The two steps give $X + Y <_1^+ X + Z$. $\square$

The converse also holds: $<_1$ is a special case of $<_{\mathrm{DM}}$, and $<_{\mathrm{DM}}$ is transitive. So $<_{\mathrm{DM}}$ is exactly the transitive closure of $<_1$.

**Theorem (Dershowitz and Manna).** Let $\alpha$ be a preorder in which $<$ is well founded. Then the order $<_{\mathrm{DM}}$ on the multisets of $\alpha$ is well founded.

*Proof.* By Lemma 3 the relation $<_1$ is well founded. By the second fact, its transitive closure $<_1^+$ is well founded. By Lemma 4, $M <_{\mathrm{DM}} N$ implies $M <_1^+ N$. By the first fact, $<_{\mathrm{DM}}$ is well founded. $\square$

The proof has two parts with different ideas. Lemmas 1 to 3 are a nested induction: on the accessible multisets inside, on the elements of $\alpha$ outside. Lemma 4 cuts a large replacement into replacements of one element. The Mathlib proof follows the same plan, with private lemmas for the one step relation.

::: mathlib
`Multiset.wellFounded_isDershowitzMannaLT` · `Mathlib.Data.Multiset.DershowitzManna`

The statement is `WellFounded Multiset.IsDershowitzMannaLT`, for `[Preorder α] [WellFoundedLT α]`. The instance `Multiset.instWellFoundedIsDershowitzMannaLT` gives it as a well founded relation, so a proof of termination of a recursive definition can use it. Section 4 lists it with the other orders on multisets.

<?decl Multiset.wellFounded_isDershowitzMannaLT?>
:::

### Examples

**Example (A fold that counts).** Let $f(a, x) = x + 1$ on $\beta = \mathbb{N}$. It is left commutative, since both sides of the condition are $x + 2$. Then $\operatorname{foldr}(f, 0, s) = |s|$, by induction on $s$. With $f(a, x) = a + x$ on $\alpha = \beta = \mathbb{N}$ and $s = \{1, 2, 2\}$, the right fold with start $0$ is $1 + (2 + (2 + 0)) = 5$, the sum of $s$.

**Example (A fold that is not well defined).** Let $f(a, x) = a - x$ on $\mathbb{Z}$. On the list $[1, 2]$ with start $0$ the value is $1 - (2 - 0) = -1$, and on the list $[2, 1]$ it is $2 - (1 - 0) = 1$. The two lists give the same multiset $\{1, 2\}$. So this $f$ has no right fold on multisets, and indeed it is not left commutative.

**Example (Steps of the order).** On $\mathbb{N}$, $\{2, 2, 2, 1\} <_{\mathrm{DM}} \{3\}$, with $X = 0$, $Y = \{2, 2, 2, 1\}$ and $Z = \{3\}$. Also $\{5, 1, 1\} <_{\mathrm{DM}} \{5, 2\}$, with $X = \{5\}$, $Y = \{1, 1\}$ and $Z = \{2\}$. And $\{4, 4\} <_{\mathrm{DM}} \{5\}$, though the first multiset has more elements and a larger sum. So the order is not the order of the cards, and not the order of the sums.

**Example (A process that stops).** Start from a multiset of natural numbers. At each step, choose an element $n > 0$, remove one copy of it, and add $n$ copies of $n - 1$. From $\{2\}$ the process can go to $\{1, 1\}$, then $\{0, 1\}$, then $\{0, 0\}$, and then it stops. Each step goes down in $<_{\mathrm{DM}}$, with $Z = \{n\}$ and $Y$ the $n$ copies of $n - 1$. The order $<$ on $\mathbb{N}$ is well founded, so the theorem says that each run of the process stops, from any start.

**Counterexample (An order that is not well founded).** On $\mathbb{Z}$ the order $<$ is not well founded. The chain $\{0\}, \{-1\}, \{-2\}, \ldots$ goes down forever in $<_{\mathrm{DM}}$, since $\{-k-1\} <_{\mathrm{DM}} \{-k\}$ with $X = 0$. So the theorem needs the hypothesis on $\alpha$.

### The library around it

- `Multiset.rec`: the recursion principle, with `Multiset.recOn` and the form for propositions `Multiset.induction_on`. The induction on the order of inclusion is `Multiset.strongInductionOn`.
- `Multiset.foldr`: the right fold, with `Multiset.foldr_cons`, `Multiset.foldr_add` and `Multiset.coe_foldr`.
- `Multiset.foldl`: the left fold, with `Multiset.foldl_cons`, `Multiset.foldl_add` and `Multiset.coe_foldl`.
- `Multiset.fold`: the fold of a commutative and associative operation, in `Mathlib.Data.Multiset.Fold`; Section 4 gives its API.
- `Multiset.IsDershowitzMannaLT`: the order of Dershowitz and Manna, with `Multiset.IsDershowitzMannaLT.trans`.
- `Multiset.wellFounded_isDershowitzMannaLT`: the theorem of the section, with the instance `Multiset.instWellFoundedIsDershowitzMannaLT`.

### Exercises

1. (A) Compute $\operatorname{foldr}(f, 1, \{2, 3, 3\})$ for $f(a, x) = a \cdot x$ on $\mathbb{N}$, and check that $f$ is left commutative.
2. (A) Show that $f(a, x) = \max(a, x)$ on $\mathbb{N}$ is left commutative, and describe $\operatorname{foldr}(f, 0, s)$.
3. (A) Give $X$, $Y$ and $Z$ that show $\{3, 3, 1\} <_{\mathrm{DM}} \{4, 1\}$ on $\mathbb{N}$.
4. (B) Prove that $M <_{\mathrm{DM}} N$ implies $M \ne N$. Hint: if $M = N$, then $Y = Z$, and a finite nonzero multiset has an element that is below no element of it.
5. (B) Prove that $M \le N$ for the order of inclusion and $M \ne N$ imply $M <_{\mathrm{DM}} N$.
6. (B) Prove that $\operatorname{foldl}(f, b, s) = \operatorname{foldr}(g, b, s)$ with $g(a, x) = f(x, a)$, for a right commutative $f$.
7. (C) Use the theorem to prove that the following process stops. A state is a multiset of pairs $(i, j)$ of natural numbers with the order of pairs by the first coordinate, then by the second. A step removes one pair $(i, j)$ with $i > 0$ and adds any finite number of pairs $(i - 1, k)$.
8. (C) Prove the second fact of the section: the transitive closure of a well founded relation is well founded.

### Notes and history

Nachum Dershowitz and Zohar Manna defined the order in a paper on the proofs of termination of programs. It is a standard tool to prove that a rewriting system stops. The module docstring says that the Mathlib proof takes its ideas from CoLoR, a library on rewriting and termination for the Coq proof assistant.

### Reference

<?reference?>
