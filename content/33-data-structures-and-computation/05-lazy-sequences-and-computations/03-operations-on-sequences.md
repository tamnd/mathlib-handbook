---
title: Operations on possibly finite sequences
kind: theory
modules:
  - Mathlib.Data.Seq.Defs
  - Mathlib.Data.Seq.Basic
explains:
  E3: []
  E2: [Stream'.Seq.recOn, Stream'.Seq.drop, Stream'.Seq.splitAt, Stream'.Seq.zipWith, Stream'.Seq.zip, Stream'.Seq.unzip, Stream'.Seq.enum, Stream'.Seq.fold, Stream'.Seq.update, Stream'.Seq.Pairwise]
  E1: auto
lower:
  Stream'.Seq.recOn: "the case analysis by Stream'.Seq.destruct of Section 1 written as an eliminator, with no recursive call"
  Stream'.Seq.drop: "the API of Stream'.Seq: drop n is the n-fold tail, and its content is the lemma Stream'.Seq.drop_get?"
  Stream'.Seq.splitAt: "the pair of Stream'.Seq.take and Stream'.Seq.drop computed in one pass, with no lemma of its own in Mathlib"
  Stream'.Seq.zipWith: "the API of Stream'.Seq: an entrywise combination of two sequences, given by Stream'.Seq.get?_zipWith"
  Stream'.Seq.zip: "the special case of Stream'.Seq.zipWith for the pair constructor"
  Stream'.Seq.unzip: "the pair of the two maps of a sequence of pairs by the projections, a direct use of Stream'.Seq.map"
  Stream'.Seq.enum: "the special case of Stream'.Seq.zip with the sequence Stream'.Seq.nats, given by Stream'.Seq.get?_enum"
  Stream'.Seq.fold: "the sequence of running values of a left fold, a corecursive definition with the equations Stream'.Seq.fold_nil and Stream'.Seq.fold_cons"
  Stream'.Seq.update: "the API of Stream'.Seq: a change of one entry, given by Stream'.Seq.get?_update, with Stream'.Seq.set as a special case"
  Stream'.Seq.Pairwise: "the form for sequences of the pairwise relation on lists of Chapter 2, with the proof principle Stream'.Seq.Pairwise.coind"
families: []
requires: [V01.C02, V03.C02, V24.C06, V33.C02, V33.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Operations on possibly finite sequences

### Overview

Section 1 builds the type $\mathrm{Seq}\ \alpha$ of sequences that may stop or may run forever, with its constructors, its destructor, corecursion and bisimulation. This section gives the everyday operations of the type. Most of them copy a list operation of Chapter 1: drop a prefix, split at an index, zip two sequences, number the entries, fold with running values, change one entry. The last operation is a predicate: the pairwise relation of Chapter 2, for sequences.

Each operation is defined in one of three ways, and the method of proof follows the way. Some operations, such as zip and update, are defined entry by entry, so their facts follow from a comparison of entries. Some, such as drop and split, are defined by recursion on a natural number, so their facts follow by induction on that number. The fold is defined by corecursion, so its facts follow from the equation of corecursion of Section 1. The pairwise relation is a property of all pairs of entries, and it has its own principle of coinduction.

The section also gives the case analysis of a sequence as an eliminator. With it, a proof can split a sequence into $\mathrm{nil}$ and $\mathrm{cons}\ a\ s$ as for a list. It does not give an induction: a sequence can be infinite.

### Definitions

Write $s_n$ for $\mathrm{get?}\ s\ n$, the entry of $s$ at $n$, which is $\mathrm{none}$ or $\mathrm{some}\ a$.

**Definition (Case analysis).** Let $C$ be a family of types over $\mathrm{Seq}\ \alpha$, let $c_0 : C\ \mathrm{nil}$, and let $c_1$ give an element of $C(\mathrm{cons}\ a\ t)$ for each $a$ and $t$. Then $\mathrm{recOn}\ s\ c_0\ c_1 : C\ s$ is $c_0$ when $\mathrm{destruct}\ s = \mathrm{none}$, and $c_1\ a\ t$ when $\mathrm{destruct}\ s = \mathrm{some}(a, t)$.

It is well typed because $s = \mathrm{nil}$ in the first case and $s = \mathrm{cons}\ a\ t$ in the second, by Definition (Destruct) of Section 1. It is the tool for a proof or a definition by cases on the first entry. It calls $c_1$ on $t$ only once and does not recurse on $t$.

**Definition (Drop and split).** The sequence $\mathrm{drop}\ s\ n$ is given by $\mathrm{drop}\ s\ 0 = s$ and $\mathrm{drop}\ s\ (n + 1) = \mathrm{tail}(\mathrm{drop}\ s\ n)$. The pair $\mathrm{splitAt}\ n\ s$ is given by $\mathrm{splitAt}\ 0\ s = ([\,], s)$, and for $n + 1$: it is $([\,], \mathrm{nil})$ if $\mathrm{destruct}\ s = \mathrm{none}$, and $(a :: l, r)$ if $\mathrm{destruct}\ s = \mathrm{some}(a, t)$ and $\mathrm{splitAt}\ n\ t = (l, r)$.

Drop removes a prefix, and split cuts a sequence into a finite list and the rest. Split computes the prefix and the rest in one pass.

**Definition (Zips and enumeration).** For $f : \alpha \to \beta \to \gamma$, the sequence $\mathrm{zipWith}\ f\ s\ t$ has the entry $\mathrm{map}_2\ f\ s_n\ t_n$ at $n$, where $\mathrm{map}_2\ f\ (\mathrm{some}\ a)\ (\mathrm{some}\ b) = \mathrm{some}(f\,a\,b)$ and $\mathrm{map}_2$ is $\mathrm{none}$ when one argument is $\mathrm{none}$. The zip is $\mathrm{zip} = \mathrm{zipWith}(a, b \mapsto (a, b))$. For a sequence of pairs, $\mathrm{unzip}\ s = (\mathrm{map}\ \pi_1\ s, \mathrm{map}\ \pi_2\ s)$, with the two projections $\pi_1, \pi_2$. The enumeration is $\mathrm{enum}\ s = \mathrm{zip}\ \mathrm{nats}\ s$, where $\mathrm{nats}$ is the infinite sequence $0, 1, 2, \dots$.

A zip stops at the end of the shorter sequence. The entries of $\mathrm{zipWith}\ f\ s\ t$ satisfy the sequence condition: if $\mathrm{map}_2\ f\ s_n\ t_n = \mathrm{none}$, then $s_n$ or $t_n$ is $\mathrm{none}$, and so is $s_{n+1}$ or $t_{n+1}$. The enumeration pairs each entry with its index, for a search or a filter that needs the place of an entry.

**Definition (Running fold).** For $f : \beta \to \alpha \to \beta$ and $b : \beta$, the sequence $\mathrm{fold}\ s\ b\ f$ is $\mathrm{cons}\ b\ (\mathrm{corec}\ g\ (b, s))$, where the step is $g(c, t) = \mathrm{none}$ if $\mathrm{destruct}\ t = \mathrm{none}$, and $g(c, t) = \mathrm{some}(f\,c\,a, (f\,c\,a, t'))$ if $\mathrm{destruct}\ t = \mathrm{some}(a, t')$.

So $\mathrm{fold}\ s\ b\ f$ is the sequence $b, f\,b\,a_0, f\,(f\,b\,a_0)\,a_1, \dots$ of the running values of a left fold, where $a_0, a_1, \dots$ are the entries of $s$. A left fold of an infinite sequence has no final value, but each running value is a finite computation.

**Definition (Update and set).** For $f : \alpha \to \alpha$, the sequence $\mathrm{update}\ s\ n\ f$ has the entry $\mathrm{Option.map}\ f\ s_n$ at $n$ and $s_m$ at each $m \neq n$. The sequence $\mathrm{set}\ s\ n\ a$ is $\mathrm{update}\ s\ n\ (x \mapsto a)$.

Update changes one entry and keeps the sequence condition, because $\mathrm{Option.map}\ f\ s_n$ is $\mathrm{none}$ exactly when $s_n$ is. So an update or a set at an index past the end does not change the sequence.

**Definition (Pairwise relation).** For a relation $R$ on $\alpha$, the sequence $s$ is pairwise $R$ when $R\,x\,y$ holds for all $i < j$, each $x$ with $s_i = \mathrm{some}\ x$ and each $y$ with $s_j = \mathrm{some}\ y$.

So each entry is related to each later entry. For $R = (\neq)$, the predicate says that $s$ has no duplicates. For $R = (<)$ on an order, it says that $s$ is strictly increasing.

### Theorems and proofs

**Proposition (Entries of a drop).** For all $s$, $n$ and $m$: $(\mathrm{drop}\ s\ n)_m = s_{n + m}$ and $\mathrm{drop}\ s\ (m + n) = \mathrm{drop}(\mathrm{drop}\ s\ m)\ n$. Also $\mathrm{drop}\ \mathrm{nil}\ n = \mathrm{nil}$ and $\mathrm{drop}(\mathrm{cons}\ a\ s)(n + 1) = \mathrm{drop}\ s\ n$.

*Proof.* For the first equation, induct on $n$, for all $m$. The case $n = 0$ is the definition. For $n + 1$, the entry $m$ of a tail is the entry $m + 1$ of the sequence, so $(\mathrm{drop}\ s\ (n + 1))_m = (\mathrm{drop}\ s\ n)_{m + 1} = s_{n + m + 1}$. The other equations follow from the first by a comparison of entries: both sides have the entries $s_{m + n + k}$, $\mathrm{none}$ and $s_{n + k}$. $\square$

**Proposition (Split is take and drop).** For all $n$ and $s$, $\mathrm{splitAt}\ n\ s = (\mathrm{take}\ n\ s, \mathrm{drop}\ s\ n)$.

*Proof.* Induction on $n$, for all $s$. For $n = 0$, both sides are $([\,], s)$. For $n + 1$, split on $\mathrm{destruct}\ s$. If it is $\mathrm{none}$, then $s = \mathrm{nil}$, $\mathrm{take}(n + 1)\ \mathrm{nil} = [\,]$ and $\mathrm{drop}\ \mathrm{nil}\ (n + 1) = \mathrm{nil}$. If it is $\mathrm{some}(a, t)$, then $s = \mathrm{cons}\ a\ t$. The induction hypothesis gives $\mathrm{splitAt}\ n\ t = (\mathrm{take}\ n\ t, \mathrm{drop}\ t\ n)$, so $\mathrm{splitAt}(n + 1)\ s = (a :: \mathrm{take}\ n\ t, \mathrm{drop}\ t\ n)$. This is $(\mathrm{take}(n + 1)\ s, \mathrm{drop}\ s\ (n + 1))$ by the definition of take and the last equation on drops. $\square$

Mathlib has no lemma for $\mathrm{splitAt}$. The proposition reduces each question on it to $\mathrm{take}$ and $\mathrm{drop}$.

**Proposition (Entries of zips).** For all $s$, $t$ and $n$: $(\mathrm{zip}\ s\ t)_n = \mathrm{map}_2\ (\cdot, \cdot)\ s_n\ t_n$ and $(\mathrm{enum}\ s)_n = \mathrm{Option.map}(x \mapsto (n, x))\ s_n$. Also $\mathrm{zip}\ \mathrm{nil}\ t = \mathrm{zip}\ s\ \mathrm{nil} = \mathrm{nil}$ and $\mathrm{zip}(\mathrm{cons}\ a\ s)(\mathrm{cons}\ b\ t) = \mathrm{cons}(a, b)(\mathrm{zip}\ s\ t)$. The two parts of $\mathrm{unzip}\ u$ have the entries $\mathrm{Option.map}\ \pi_1\ u_n$ and $\mathrm{Option.map}\ \pi_2\ u_n$.

*Proof.* The first equation is the definition. For the enumeration, $\mathrm{nats}_n = \mathrm{some}\ n$, so $\mathrm{map}_2$ gives $\mathrm{some}(n, x)$ when $s_n = \mathrm{some}\ x$ and $\mathrm{none}$ otherwise. The equations for $\mathrm{nil}$ and $\mathrm{cons}$ follow by a comparison of entries: at $0$ the entries are $\mathrm{none}$ or $\mathrm{some}(a, b)$, and at $n + 1$ they are the entries of the tails. For unzip, the entries of $\mathrm{map}\ g\ u$ are $\mathrm{Option.map}\ g\ u_n$ by the definition of map. $\square$

**Proposition (Equations of the running fold).** $\mathrm{fold}\ \mathrm{nil}\ b\ f = \mathrm{cons}\ b\ \mathrm{nil}$ and $\mathrm{fold}(\mathrm{cons}\ a\ s)\ b\ f = \mathrm{cons}\ b\ (\mathrm{fold}\ s\ (f\,b\,a)\ f)$. If $s$ has at least $n$ entries, then $(\mathrm{fold}\ s\ b\ f)_n = \mathrm{some}(\mathrm{foldl}\ f\ b\ (\mathrm{take}\ n\ s))$.

*Proof.* By Lemma (Equations of corecursion) of Section 1, $\mathrm{corec}\ g\ (b, \mathrm{nil}) = \mathrm{nil}$, because $g(b, \mathrm{nil}) = \mathrm{none}$. This gives the first equation. For the second, $g(b, \mathrm{cons}\ a\ s) = \mathrm{some}(f\,b\,a, (f\,b\,a, s))$, so $\mathrm{corec}\ g\ (b, \mathrm{cons}\ a\ s) = \mathrm{cons}(f\,b\,a)(\mathrm{corec}\ g\ (f\,b\,a, s))$, which is $\mathrm{fold}\ s\ (f\,b\,a)\ f$. For the entries, induct on $n$, for all $s$ and $b$. At $0$, the entry is $\mathrm{some}\ b$ and $\mathrm{take}\ 0\ s = [\,]$. At $n + 1$, $s = \mathrm{cons}\ a\ s'$ with at least $n$ entries in $s'$. The second equation and the induction hypothesis give $\mathrm{some}(\mathrm{foldl}\ f\ (f\,b\,a)\ (\mathrm{take}\ n\ s'))$, which is $\mathrm{some}(\mathrm{foldl}\ f\ b\ (a :: \mathrm{take}\ n\ s'))$. $\square$

**Proposition (Entries of an update).** $(\mathrm{update}\ s\ n\ f)_m$ is $\mathrm{Option.map}\ f\ s_m$ if $m = n$ and $s_m$ otherwise. Also $\mathrm{update}\ \mathrm{nil}\ n\ f = \mathrm{nil}$, $\mathrm{update}(\mathrm{cons}\ a\ s)\ 0\ f = \mathrm{cons}(f\,a)\ s$ and $\mathrm{update}(\mathrm{cons}\ a\ s)(n + 1)\ f = \mathrm{cons}\ a\ (\mathrm{update}\ s\ n\ f)$.

*Proof.* The first statement is the definition. The other three follow by a comparison of entries. For $\mathrm{nil}$, each entry is $\mathrm{none}$, and $\mathrm{Option.map}\ f\ \mathrm{none} = \mathrm{none}$. For a cons, the entry $0$ is $\mathrm{some}(f\,a)$ or $\mathrm{some}\ a$, and the entry $k + 1$ of the update is the entry $k$ of the update of $s$ at the index one lower. $\square$

**Proposition (Pairwise relation of a cons).** The sequence $\mathrm{nil}$ is pairwise $R$. The sequence $\mathrm{cons}\ a\ t$ is pairwise $R$ if and only if $R\,a\,x$ for each entry $x$ of $t$ and $t$ is pairwise $R$. In particular, the drops and the tail of a pairwise $R$ sequence are pairwise $R$.

*Proof.* The sequence $\mathrm{nil}$ has no entries. In $\mathrm{cons}\ a\ t$, a pair of indices $i < j$ is either $0 < j + 1$, with entries $a$ and $t_j$, or $i + 1 < j + 1$, with entries $t_i$ and $t_j$. The first kind of pair gives the condition on $a$, and the second kind gives the pairwise relation of $t$. For a drop, the pairs of indices of $\mathrm{drop}\ s\ n$ are the pairs $n + i < n + j$ of $s$, by the entries of a drop. $\square$

**Proposition (Coinduction for the pairwise relation).** Let $M$ be a predicate on sequences with $M\ s$. Suppose that $M(\mathrm{cons}\ a\ t)$ implies $R\,a\,x$ for each entry $x$ of $t$ and $M\ t$. Then $s$ is pairwise $R$. If $R$ is transitive, it is enough that $M(\mathrm{cons}\ a\ t)$ implies $R\,a\,x$ for the head $x$ of $t$ and $M\ t$.

*Proof.* First, $M(\mathrm{drop}\ s\ i)$ for each $i$, by induction on $i$: the drop is $\mathrm{nil}$, which is the tail of itself, or a cons, whose tail satisfies $M$. Let $i < j$ with $s_i = \mathrm{some}\ x$ and $s_j = \mathrm{some}\ y$. Then $\mathrm{drop}\ s\ i = \mathrm{cons}\ x\ t$ with $t_{j - i - 1} = \mathrm{some}\ y$, by the entries of a drop. The hypothesis on $M$ gives $R\,x\,y$. For a transitive $R$, the weaker hypothesis gives $R$ between consecutive entries, and a chain of $j - i$ steps gives $R\,x\,y$. $\square$

The principle is a coinduction: it asks for an invariant $M$ that is kept by the tail, as a bisimulation does in Section 1.

### Examples

**Example (Drop and split).** Let $s = \mathrm{ofList}[1, 2, 3, 4]$. Then $\mathrm{drop}\ s\ 2$ has the entries $s_2 = \mathrm{some}\ 3$, $s_3 = \mathrm{some}\ 4$ and then $\mathrm{none}$, so it is $\mathrm{ofList}[3, 4]$. By the proposition on split, $\mathrm{splitAt}\ 2\ s = ([1, 2], \mathrm{ofList}[3, 4])$ and $\mathrm{splitAt}\ 6\ s = ([1, 2, 3, 4], \mathrm{nil})$.

**Example (A zip stops at the shorter end).** Let $t = \mathrm{ofList}[a, b]$. Then $\mathrm{enum}\ t = \mathrm{zip}\ \mathrm{nats}\ t$ has the entries $\mathrm{some}(0, a)$, $\mathrm{some}(1, b)$ and then $\mathrm{none}$, because $t_2 = \mathrm{none}$ although $\mathrm{nats}_2 = \mathrm{some}\ 2$. The sequence $\mathrm{zipWith}\ (+)\ \mathrm{nats}\ \mathrm{nats}$ has the entry $\mathrm{some}(2n)$ at each $n$, so it is the infinite sequence of even numbers.

**Example (Triangular numbers).** Let $s = \mathrm{nats}$, $b = 0$ and $f\,c\,a = c + a$. By the proposition on the running fold, the entries of $\mathrm{fold}\ s\ 0\ f$ are $\mathrm{foldl}\ (+)\ 0\ [0, 1, \dots, n - 1]$, that is $0, 0, 1, 3, 6, 10, \dots$. The entry at $n$ is $n(n - 1)/2$.

**Example (Update).** Let $s = \mathrm{ofList}[1, 2, 3]$ and $f\,x = 10x$. Then $\mathrm{update}\ s\ 1\ f$ has the entries $\mathrm{some}\ 1$, $\mathrm{Option.map}\ f\ (\mathrm{some}\ 2) = \mathrm{some}\ 20$ and $\mathrm{some}\ 3$, so it is $\mathrm{ofList}[1, 20, 3]$. The update at $5$ changes the entry $s_5 = \mathrm{none}$ to $\mathrm{Option.map}\ f\ \mathrm{none} = \mathrm{none}$, so it does not change $s$. The same holds for $\mathrm{set}\ s\ 5\ 7$: a set cannot extend a sequence.

**Example (A sorted infinite sequence).** The sequence $\mathrm{nats}$ is pairwise $(<)$: for $i < j$ the entries are $i$ and $j$. The coinduction gives the same result with the invariant $M\ t$: "$t = \mathrm{drop}\ \mathrm{nats}\ k$ for some $k$". Such a $t$ is $\mathrm{cons}\ k\ (\mathrm{drop}\ \mathrm{nats}\ (k + 1))$, its head is $k$, the next entry is $k + 1 > k$, and its tail satisfies $M$. Since $(<)$ is transitive, the second form of the principle applies.

**Counterexample (A duplicate).** The sequence $\mathrm{ofList}[1, 2, 1]$ is not pairwise $(\neq)$: the indices $0 < 2$ carry the same entry $1$. The consecutive entries $1, 2$ and $2, 1$ are different, so the second form of the coinduction needs the transitivity of $R$, and $(\neq)$ is not transitive.

### The library around it

::: mathlib
`Stream'.Seq.drop_get?` · `Mathlib.Data.Seq.Basic`

This is the first equation of the proposition on drops. The others are `Stream'.Seq.dropn_add`, `Stream'.Seq.dropn_tail`, `Stream'.Seq.drop_nil` and `Stream'.Seq.drop_succ_cons`, with `Stream'.Seq.head_dropn` for the head of a drop and `Stream'.Seq.take_drop` for a take of a drop.

<?decl Stream'.Seq.drop_get??>
:::

- `Stream'.Seq.recOn`: the case analysis of the definition. It has the attribute of a cases eliminator, so the tactic `cases s` splits a sequence into `nil` and `cons x s`.
- `Stream'.Seq.drop`: the drop of the definition, by recursion on `n`.
- `Stream'.Seq.splitAt`: the split of the definition; Mathlib states no lemma for it.
- `Stream'.Seq.zipWith`: the entrywise combination, with `Stream'.Seq.get?_zipWith`, `Stream'.Seq.zipWith_nil_left`, `Stream'.Seq.zipWith_nil_right`, `Stream'.Seq.zipWith_cons_cons` and `Stream'.Seq.zipWith_map`.
- `Stream'.Seq.zip`: `zipWith Prod.mk`, with `Stream'.Seq.get?_zip`, `Stream'.Seq.zip_nil_left`, `Stream'.Seq.zip_nil_right`, `Stream'.Seq.zip_cons_cons` and `Stream'.Seq.zip_map`.
- `Stream'.Seq.unzip`: the pair of the two maps by the projections.
- `Stream'.Seq.enum`: the zip with `Stream'.Seq.nats`, with `Stream'.Seq.get?_enum`, `Stream'.Seq.enum_nil` and `Stream'.Seq.enum_cons`; `Stream'.Seq.nats_get?` gives the entries of `Stream'.Seq.nats`.
- `Stream'.Seq.fold`: the running fold, with `Stream'.Seq.fold_nil`, `Stream'.Seq.fold_cons` and `Stream'.Seq.fold_head`.
- `Stream'.Seq.update`: the change of one entry, with `Stream'.Seq.get?_update`, `Stream'.Seq.update_nil`, `Stream'.Seq.update_cons_zero` and `Stream'.Seq.update_cons_succ`. For `Stream'.Seq.set`, the lemmas `Stream'.Seq.get?_set_of_not_terminatedAt`, `Stream'.Seq.get?_set_of_terminatedAt`, `Stream'.Seq.get?_set_of_ne` and `Stream'.Seq.drop_set_of_lt` describe the entries.
- `Stream'.Seq.Pairwise`: the pairwise relation, with `Stream'.Seq.Pairwise.nil`, `Stream'.Seq.Pairwise.cons`, `Stream'.Seq.Pairwise.cons_elim`, `Stream'.Seq.Pairwise_tail` and `Stream'.Seq.Pairwise_drop`.

::: mathlib
`Stream'.Seq.Pairwise.coind` · `Mathlib.Data.Seq.Basic`

The invariant is the argument `motive`, and the step asks `(∀ x ∈ tl, R hd x) ∧ motive tl` for each cons. `Stream'.Seq.Pairwise.coind_trans` is the form for a relation with `IsTrans α R`, and `Stream'.Seq.all_coind_drop_motive` is the first step of the proof, the invariant on each drop.

<?decl Stream'.Seq.Pairwise.coind?>
:::

Common errors of a learner: The first error is to expect `Stream'.Seq.set` to extend a sequence; past the end it does nothing. The second error is to use `Stream'.Seq.recOn` as an induction; it gives no hypothesis on the tail.

### Exercises

1. (A) Compute $\mathrm{drop}\ s\ 3$ and $\mathrm{splitAt}\ 3\ s$ for $s = \mathrm{ofList}[5, 6, 7, 8, 9]$.
2. (A) Compute $\mathrm{unzip}(\mathrm{ofList}[(1, a), (2, b)])$. Hint: use the entries of a map.
3. (B) Prove that the first part of $\mathrm{unzip}(\mathrm{zip}\ s\ t)$ is $s$ when $t$ does not terminate. Give an example that shows that the hypothesis on $t$ is needed.
4. (B) Prove that $\mathrm{drop}\ s\ n$ terminates if and only if $s$ terminates. Hint: use the entries of a drop and the sequence condition.
5. (B) Prove that $\mathrm{set}\ s\ n\ a$ has the entry $\mathrm{some}\ a$ at $n$ when $s_n \neq \mathrm{none}$, and that it equals $s$ when $s_n = \mathrm{none}$.
6. (B) Show that $\mathrm{fold}\ s\ b\ f$ terminates if and only if $s$ terminates, and that it then has one more entry than $s$. Hint: use the two equations of the running fold.
7. (C) Let $R$ be transitive. Prove that $s$ is pairwise $R$ if and only if $R\,x\,y$ holds for each $n$ with $s_n = \mathrm{some}\ x$ and $s_{n + 1} = \mathrm{some}\ y$. Hint: for the converse, use the second form of the coinduction with the invariant "$t$ is a drop of $s$".

### Notes and history

The operations of this section follow the list functions of the same names in Chapter 1 and in the core library of Lean. For a possibly infinite sequence, the proofs replace an induction on the sequence by an induction on an index, a comparison of entries, or a coinduction. The pairwise relation is the relation of Chapter 2 for sequences.

The Mathlib files are by these authors, read from their headers: `Mathlib.Data.Seq.Defs` by Mario Carneiro, and `Mathlib.Data.Seq.Basic` by Mario Carneiro and Vasilii Nesterov.

### Reference

<?reference?>
