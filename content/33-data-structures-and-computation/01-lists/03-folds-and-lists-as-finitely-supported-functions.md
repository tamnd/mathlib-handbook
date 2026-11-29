---
title: Folds and lists as finitely supported functions
kind: theory
modules:
  - Mathlib.Data.List.Fold
  - Mathlib.Data.List.ToFinsupp
explains:
  E3: [List.foldl_eq_foldr_of_commute, List.foldl_flip_eq_foldr]
  E2: [List.foldl_eq_foldr, List.foldr_flip_eq_foldl, List.toFinsupp]
  E1: auto
lower:
  List.foldl_eq_foldr: "the special case of List.foldl_eq_foldr_of_commute for a commutative function, where each start value commutes with each element"
  List.foldr_flip_eq_foldl: "the mirror form of List.foldl_flip_eq_foldr for a right commutative function, obtained by flipping the arguments"
  List.toFinsupp: "a computable form of Finsupp.onFinset for the function that reads the entries of a list, a change of point of view with no new theorem"
families: []
requires: [V01.C01, V01.C03, V03.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Folds and lists as finitely supported functions

### Overview

A fold combines the entries of a list with a function and a start value. The right fold $\mathrm{foldr}$ groups from the right end: $\mathrm{foldr}\ f\ b\ [a_1, a_2, a_3] = f\,a_1\,(f\,a_2\,(f\,a_3\,b))$. The left fold $\mathrm{foldl}$ groups from the left end: $\mathrm{foldl}\ v\ b\ [a_1, a_2, a_3] = v\,(v\,(v\,b\,a_1)\,a_2)\,a_3$. Sums, products, maxima, the set of entries and the reverse of a list are folds. A program often needs to change one fold into the other: the left fold runs in constant space, and the right fold follows the structure of the list and suits proofs by induction.

The duality theorems of Bird and Wadler say when the two folds agree. The first theorem asks for an associative function and a start value that commutes with each entry. The second theorem asks for a left commutative function. The third theorem relates a fold of a list to the other fold of the reverse list. This section proves the first two in full and states the third, which is in the core library of Lean.

The last part reads a list $l$ of elements of a type with zero as a function $\mathbb{N} \to M$ with finite support: entry $i$ goes to $i$, and each index past the end goes to $0$. In this form, a list is a sequence of coefficients, as for a polynomial. The append of lists becomes a sum of a function and a shifted function.

### Definitions

**Definition (Folds).** Let $f : \alpha \to \beta \to \beta$ and $v : \beta \to \alpha \to \beta$. The right fold is given by $\mathrm{foldr}\ f\ b\ [\,] = b$ and $\mathrm{foldr}\ f\ b\ (a :: l) = f\,a\,(\mathrm{foldr}\ f\ b\ l)$. The left fold is given by $\mathrm{foldl}\ v\ b\ [\,] = b$ and $\mathrm{foldl}\ v\ b\ (a :: l) = \mathrm{foldl}\ v\ (v\,b\,a)\ l$. The flip of a function is $\mathrm{flip}\ f\ b\ a = f\,a\,b$.

In Lean, the right fold takes the entry first and the left fold takes the accumulator first. So the flip appears in each statement that compares the two folds for one function. The left fold is tail recursive: its recursive call is the last step.

**Definition (Associative and commuting functions).** A function $f : \alpha \to \alpha \to \alpha$ is associative when $f\,(f\,x\,y)\,z = f\,x\,(f\,y\,z)$ for all $x, y, z$, and commutative when $f\,x\,y = f\,y\,x$ for all $x, y$. An element $a$ commutes with each element when $f\,a\,x = f\,x\,a$ for each $x$. A function $f : \alpha \to \beta \to \beta$ is left commutative when $f\,a_1\,(f\,a_2\,b) = f\,a_2\,(f\,a_1\,b)$. A function $v : \beta \to \alpha \to \beta$ is right commutative when $v\,(v\,b\,a_1)\,a_2 = v\,(v\,b\,a_2)\,a_1$.

Left commutativity says that the order in which two entries act on an accumulator does not matter. It does not ask $\alpha = \beta$. For example, $\mathrm{insert} : \alpha \to \mathrm{Finset}\ \alpha \to \mathrm{Finset}\ \alpha$ is left commutative.

**Definition (A list as a finitely supported function).** Let $M$ have a zero and let $l$ be a list of elements of $M$, such that $l_i \neq 0$ is decidable. The function $\mathrm{toFinsupp}\ l : \mathbb{N} \to M$ sends $i$ to $l_i$ for $i < |l|$ and to $0$ for $i \geq |l|$. Its support is the finite set $\{ i < |l| \mid l_i \neq 0 \}$.

The definition turns a list into an element of the type of finitely supported functions $\mathbb{N} \to M$. It is the bridge from lists to the coefficient sequences of polynomials and to sums over finite supports.

### Theorems and proofs

**Lemma (An associative fold).** Let $f$ be associative. For all $a$, $b$ and $l$, $\mathrm{foldl}\ f\ (f\,a\,b)\ l = f\,a\,(\mathrm{foldl}\ f\ b\ l)$.

*Proof.* Induction on $l$, for all $b$. For $l = [\,]$, both sides are $f\,a\,b$. For $x :: l$, the left side is $\mathrm{foldl}\ f\ (f\,(f\,a\,b)\,x)\ l$. By associativity, this is $\mathrm{foldl}\ f\ (f\,a\,(f\,b\,x))\ l$. The induction hypothesis for the value $f\,b\,x$ gives $f\,a\,(\mathrm{foldl}\ f\ (f\,b\,x)\ l) = f\,a\,(\mathrm{foldl}\ f\ b\ (x :: l))$. $\square$

**Theorem (First duality theorem).** Let $f : \alpha \to \alpha \to \alpha$ be associative, and let $a$ commute with each element: $f\,a\,x = f\,x\,a$ for each $x$. Then $\mathrm{foldl}\ f\ a\ l = \mathrm{foldr}\ f\ a\ l$ for each list $l$.

*Proof.* Induction on $l$, with $a$ fixed. For $l = [\,]$, both sides are $a$. Let $l = x :: l'$ and suppose $\mathrm{foldl}\ f\ a\ l' = \mathrm{foldr}\ f\ a\ l'$. Then
$$\mathrm{foldl}\ f\ a\ (x :: l') = \mathrm{foldl}\ f\ (f\,a\,x)\ l' = \mathrm{foldl}\ f\ (f\,x\,a)\ l' = f\,x\,(\mathrm{foldl}\ f\ a\ l').$$
The first step is the definition of the left fold. The second step uses that $a$ commutes with $x$. The third step is the lemma on an associative fold. By the induction hypothesis, the right side is $f\,x\,(\mathrm{foldr}\ f\ a\ l')$, which is $\mathrm{foldr}\ f\ a\ (x :: l')$ by the definition of the right fold. $\square$

Both hypotheses are needed. The counterexamples below show a function that is not associative, and an associative function with a start value that does not commute.

::: mathlib
`List.foldl_eq_foldr_of_commute` · `Mathlib.Data.List.Fold`

Mathlib asks for associativity as the class `Std.Associative f` and for the commuting start value as an explicit hypothesis `∀ x, f a x = f x a`. The proof is the induction of the text, with the core lemma `foldl_assoc` in the place of the lemma on an associative fold.

<?decl List.foldl_eq_foldr_of_commute?>
:::

**Corollary (First duality theorem, commutative case).** If $f$ is associative and commutative, then $\mathrm{foldl}\ f\ a\ l = \mathrm{foldr}\ f\ a\ l$ for all $a$ and $l$.

*Proof.* Commutativity gives $f\,a\,x = f\,x\,a$ for each $x$, so the theorem applies. $\square$

**Lemma (Moving the head of a right fold).** Let $f : \alpha \to \beta \to \beta$ be left commutative. Then $\mathrm{foldr}\ f\ b\ (a :: l) = \mathrm{foldr}\ f\ (f\,a\,b)\ l$ for all $a$, $b$ and $l$.

*Proof.* Induction on $l$, for all $a$ and $b$. For $l = [\,]$, both sides are $f\,a\,b$. For $c :: l$, the left side is $f\,a\,(f\,c\,(\mathrm{foldr}\ f\ b\ l))$. By left commutativity, this is $f\,c\,(f\,a\,(\mathrm{foldr}\ f\ b\ l)) = f\,c\,(\mathrm{foldr}\ f\ b\ (a :: l))$. The induction hypothesis turns this into $f\,c\,(\mathrm{foldr}\ f\ (f\,a\,b)\ l) = \mathrm{foldr}\ f\ (f\,a\,b)\ (c :: l)$. $\square$

**Theorem (Second duality theorem).** Let $f : \alpha \to \beta \to \beta$ be left commutative. Then $\mathrm{foldl}\ (\mathrm{flip}\ f)\ b\ l = \mathrm{foldr}\ f\ b\ l$ for each $b$ and each list $l$.

*Proof.* Induction on $l$, for all $b$. For $l = [\,]$, both sides are $b$. Let $l = a :: l'$. By the definition of the left fold and of the flip,
$$\mathrm{foldl}\ (\mathrm{flip}\ f)\ b\ (a :: l') = \mathrm{foldl}\ (\mathrm{flip}\ f)\ (f\,a\,b)\ l'.$$
The induction hypothesis for the value $f\,a\,b$ makes this $\mathrm{foldr}\ f\ (f\,a\,b)\ l'$. By the lemma on moving the head, this is $\mathrm{foldr}\ f\ b\ (a :: l')$. $\square$

The theorem does not ask $\alpha = \beta$, and it does not ask for associativity. The left fold sends the entries to the accumulator in the order $a_1, a_2, \dots$, and the right fold sends them in the order $a_n, \dots, a_1$. Left commutativity makes the order of the entries irrelevant.

::: mathlib
`List.foldl_flip_eq_foldr` · `Mathlib.Data.List.Fold`

The hypothesis is the class `LeftCommutative f` of `Mathlib.Logic.OpClass`, whose field `LeftCommutative.left_comm` is the equation of the definition. The lemma on moving the head is `List.foldr_cons_eq_foldr_apply`.

<?decl List.foldl_flip_eq_foldr?>
:::

**Corollary (Second duality theorem, mirror form).** Let $v : \beta \to \alpha \to \beta$ be right commutative. Then $\mathrm{foldr}\ (\mathrm{flip}\ v)\ b\ l = \mathrm{foldl}\ v\ b\ l$.

*Proof.* The function $\mathrm{flip}\ v : \alpha \to \beta \to \beta$ is left commutative: $\mathrm{flip}\ v\ a_1\,(\mathrm{flip}\ v\ a_2\,b) = v\,(v\,b\,a_2)\,a_1 = v\,(v\,b\,a_1)\,a_2 = \mathrm{flip}\ v\ a_2\,(\mathrm{flip}\ v\ a_1\,b)$. The theorem for $\mathrm{flip}\ v$ gives $\mathrm{foldl}\ (\mathrm{flip}(\mathrm{flip}\ v))\ b\ l = \mathrm{foldr}\ (\mathrm{flip}\ v)\ b\ l$, and $\mathrm{flip}(\mathrm{flip}\ v) = v$. $\square$

**Proposition (Third duality theorem).** For each $f$, $v$, $b$ and $l$: $\mathrm{foldl}\ v\ b\ (\mathrm{reverse}\ l) = \mathrm{foldr}\ (\mathrm{flip}\ v)\ b\ l$ and $\mathrm{foldr}\ f\ b\ (\mathrm{reverse}\ l) = \mathrm{foldl}\ (\mathrm{flip}\ f)\ b\ l$.

*Proof idea.* Induction on $l$, with $\mathrm{reverse}(a :: l) = \mathrm{reverse}\ l \mathbin{++} [a]$ and the rules for a fold of an append: a left fold of $l_1 \mathbin{++} l_2$ folds $l_2$ from the result on $l_1$, and a right fold of $l_1 \mathbin{++} l_2$ folds $l_1$ onto the result on $l_2$. The core library of Lean states these as `foldl_reverse` and `foldr_reverse`, with the forms `foldr_eq_foldl_reverse` and `foldl_eq_foldr_reverse`. $\square$

**Proposition (Values of a list as a function).** Let $M$ have a zero. Then $\mathrm{toFinsupp}\ [\,] = 0$, and $\mathrm{toFinsupp}\ [x]$ is the single function with value $x$ at $0$. If $M$ is an additive monoid with zero, then
$$\mathrm{toFinsupp}(l_1 \mathbin{++} l_2) = \mathrm{toFinsupp}\ l_1 + \tau_{|l_1|}(\mathrm{toFinsupp}\ l_2),$$
where $(\tau_n g)(i) = g(i - n)$ for $i \geq n$ and $(\tau_n g)(i) = 0$ for $i < n$. In particular $\mathrm{toFinsupp}(l \mathbin{++} [x]) = \mathrm{toFinsupp}\ l + \mathrm{single}\ |l|\ x$.

*Proof.* The values of $\mathrm{toFinsupp}\ [\,]$ are all $0$, and $[x]$ has the entry $x$ at $0$ and no other entry. For the append, evaluate both sides at $i$. If $i < |l_1|$, the left side is the entry $i$ of $l_1$, and the right side is this entry plus $0$. If $i \geq |l_1|$, the left side is the entry $i - |l_1|$ of $l_2$, or $0$ past the end, and the right side is $0$ plus the same value. For the last equation, $\tau_{|l|}$ of the single function at $0$ is the single function at $|l|$. $\square$

By induction from the right end with the last equation, $\mathrm{toFinsupp}\ l = \sum_{i < |l|} \mathrm{single}\ i\ l_i$. Mathlib states this sum as a sum over the list of the singles of the entries.

### Examples

**Example (Sums both ways).** Addition on $\mathbb{N}$ is associative and commutative. Then $\mathrm{foldl}\ (+)\ 0\ [1, 2, 3] = ((0 + 1) + 2) + 3 = 6$ and $\mathrm{foldr}\ (+)\ 0\ [1, 2, 3] = 1 + (2 + (3 + 0)) = 6$, as the corollary says.

**Counterexample (Subtraction).** Subtraction on $\mathbb{Z}$ is not associative. Here $\mathrm{foldl}\ (-)\ 0\ [1, 2, 3] = ((0 - 1) - 2) - 3 = -6$, but $\mathrm{foldr}\ (-)\ 0\ [1, 2, 3] = 1 - (2 - (3 - 0)) = 2$. The start value $0$ also does not commute with $1$, since $0 - 1 \neq 1 - 0$.

**Counterexample (A start value that does not commute).** Append of lists of numbers is associative, but not commutative. Take the start value $a = [0]$ and the list $l = [[1]]$ of one list. Then $\mathrm{foldl}\ (\mathbin{++})\ [0]\ l = [0] \mathbin{++} [1] = [0, 1]$, but $\mathrm{foldr}\ (\mathbin{++})\ [0]\ l = [1] \mathbin{++} [0] = [1, 0]$. With the start value $[\,]$, which commutes with each list, both folds give the concatenation of the lists of $l$. This is the case of the theorem that the commutative corollary does not cover.

**Example (The set of entries).** The function $\mathrm{insert}$ on finite sets of natural numbers is left commutative. For $l = [1, 2, 1]$, the right fold is $\mathrm{insert}\ 1\ (\mathrm{insert}\ 2\ (\mathrm{insert}\ 1\ \varnothing)) = \{1, 2\}$. The left fold of the flip inserts $1$, then $2$, then $1$ into $\varnothing$, and gives $\{1\}$, $\{1, 2\}$, $\{1, 2\}$. Both are $\{1, 2\}$, as the second theorem says.

**Counterexample (The reverse).** The function $\mathrm{cons}$ is not left commutative, since $1 :: 2 :: [\,] \neq 2 :: 1 :: [\,]$. Here $\mathrm{foldr}\ \mathrm{cons}\ [\,]\ [1, 2] = [1, 2]$, but $\mathrm{foldl}\ (\mathrm{flip}\ \mathrm{cons})\ [\,]\ [1, 2] = [2, 1]$. In general, the left fold of the flip of $\mathrm{cons}$ from $[\,]$ is the reverse.

**Example (A list of coefficients).** Let $l = [3, 0, 5]$ in $\mathbb{N}$. Then $\mathrm{toFinsupp}\ l$ sends $0 \mapsto 3$, $1 \mapsto 0$, $2 \mapsto 5$ and each $i \geq 3$ to $0$. Its support is $\{0, 2\}$, because the entry at $1$ is $0$. As a sum, it is $\mathrm{single}\ 0\ 3 + \mathrm{single}\ 2\ 5$, the coefficients of the polynomial $3 + 5X^2$. The append $l \mathbin{++} [4]$ adds $\mathrm{single}\ 3\ 4$, the term $4X^3$.

### The library around it

::: mathlib
`List.toFinsupp` · `Mathlib.Data.List.ToFinsupp`

`List.toFinsupp` gives an element of `ℕ →₀ M` with the explicit support `{i ∈ Finset.range l.length | l.getD i 0 ≠ 0}`, and so it needs the decidability of `l.getD i 0 ≠ 0`. The docstring calls it a computable form of `Finsupp.onFinset`.

<?decl List.toFinsupp?>
:::

- `List.foldl_eq_foldr`: the commutative corollary, with the classes `Std.Commutative f` and `Std.Associative f`.
- `List.foldr_flip_eq_foldl`: the mirror form of the second theorem, with the class `RightCommutative v` and its field `RightCommutative.right_comm`.
- `List.foldl_cons_eq_apply_foldl` and `List.foldr_cons_eq_foldr_apply`: the moves of the head of a fold for right and left commutative functions.
- `List.foldl1_eq_foldr1`: for an associative $f$, $f\,(\mathrm{foldl}\ f\ a\ l)\,b = f\,a\,(\mathrm{foldr}\ f\ b\ l)$.
- `List.foldl_cons_nil`: the left fold of the flip of `cons` from `[]` is the reverse.
- `List.toFinsupp_apply`, `List.toFinsupp_apply_lt`, `List.toFinsupp_apply_le` and `List.toFinsupp_support`: the values and the support.
- `List.toFinsupp_nil`, `List.toFinsupp_singleton`, `List.toFinsupp_append`, `List.toFinsupp_cons_eq_single_add_embDomain` and `List.toFinsupp_concat_eq_toFinsupp_add_single`: the proposition on values, with the shift written as `Finsupp.embDomain (addLeftEmbedding n)`.
- `List.toFinsupp_eq_sum_mapIdx_single`: the list as a sum of `Finsupp.single` terms.

Common errors of a learner: The first error is to give the same function to `foldl` and `foldr`; their arguments come in the opposite order, so one of them needs `flip`. The second error is to expect the commutative corollary for append of lists; the theorem with a commuting start value is the right tool.

### Exercises

1. (A) Compute $\mathrm{foldl}\ \max\ 0\ [3, 1, 4, 1, 5]$ and $\mathrm{foldr}\ \max\ 0\ [3, 1, 4, 1, 5]$, and say which result of this section explains the equality.
2. (A) Compute $\mathrm{toFinsupp}\ [0, 2, 0, 7]$ and its support. Hint: the support has two elements.
3. (B) Prove that $\mathrm{foldl}\ v\ b\ (a :: l) = v\,(\mathrm{foldl}\ v\ b\ l)\,a$ for a right commutative $v$. Hint: induction on $l$, for all $a$ and $b$.
4. (B) Let $v\,b\,a = 10\,b + a$ on $\mathbb{N}$. Compute $\mathrm{foldl}\ v\ 0\ [1, 2, 3]$ and $\mathrm{foldr}\ (\mathrm{flip}\ v)\ 0\ [1, 2, 3]$. Show that $v$ is not right commutative.
5. (B) Prove that $\mathrm{toFinsupp}(x :: l) = \mathrm{single}\ 0\ x + \tau_1(\mathrm{toFinsupp}\ l)$. Hint: write $x :: l = [x] \mathbin{++} l$.
6. (B) Let $f$ be associative and let $e$ be a two sided identity of $f$. Prove that $\mathrm{foldl}\ f\ e\ l = \mathrm{foldr}\ f\ e\ l$, and apply this to the concatenation of a list of lists.
7. (C) Derive the commutative corollary from the second duality theorem, without the lemma on an associative fold. Hint: show that an associative and commutative $f$ is left commutative, and that $\mathrm{flip}\ f = f$.

### Notes and history

The three duality theorems are from the textbook of Richard Bird and Philip Wadler, "Introduction to Functional Programming". The Mathlib file `Mathlib.Data.List.Fold` cites it, and it cites a note of Olivier Danvy for the form with a start value that commutes with each element. In the language of algebra, the first theorem with the start value an identity is a case of the general associative law of a monoid: the product of a list does not depend on the grouping.

The Mathlib files are by these authors, read from their headers: `Mathlib.Data.List.Fold` by Jeremy Tan, and `Mathlib.Data.List.ToFinsupp` by Yakov Pechersky.

### Reference

<?reference?>
