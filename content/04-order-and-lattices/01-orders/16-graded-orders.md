---
title: Graded orders
kind: theory
modules:
  - Mathlib.Order.Grade
explains:
  E3: [GradeOrder]
  E2: [grade, GradeOrder.grade, CovBy.grade, IsMin.grade, IsMax.grade, GradeMinOrder, GradeMaxOrder, GradeBoundedOrder]
  E1: auto
lower:
  grade: "the function of a GradeOrder instance, with the grading type explicit; the class GradeOrder carries the E3 treatment"
  GradeOrder.grade: "the field of GradeOrder behind grade; the text uses grade, which names the grading type"
  CovBy.grade: "the second axiom of GradeOrder in dot notation, GradeOrder.covBy_grade with the grading type explicit"
  IsMin.grade: "the axiom of GradeMinOrder in dot notation; the converse is isMin_grade_iff"
  IsMax.grade: "the axiom of GradeMaxOrder in dot notation, the dual of IsMin.grade"
  GradeMinOrder: "a refinement of GradeOrder by one axiom on minimal elements; the class GradeOrder carries the E3 treatment"
  GradeMaxOrder: "the dual of GradeMinOrder, a refinement of GradeOrder by one axiom on maximal elements"
  GradeBoundedOrder: "the combination of GradeMinOrder and GradeMaxOrder, with no new axiom"
families: []
requires: [V01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Graded orders

### Overview

In many orders, each element has a natural number that counts its distance from the bottom. A finite set has its number of elements, a positive integer has its number of prime factors, and a subspace has its dimension. In each case the number increases by exactly $1$ along each cover $a \lessdot b$, where $a \lessdot b$ means that $a < b$ and no element is strictly between $a$ and $b$. An order with such a function is *graded*, and the function is its *grade* or *rank*.

The section on covering relations gave the API of the covering relation and a short description of the module `Mathlib.Order.Grade`. This section gives the theory. It defines a grading with values in an arbitrary preorder $\beta$, as Mathlib does, and the refinements that ask a grading to keep minimal and maximal elements. Then it proves the main facts: a grading detects the covers, it keeps the minimal elements exactly when it is a grading with bounds, a grading by $\mathbb{N}$ makes the order well-founded, and in an order graded by $\mathbb{N}$ two chains of covers between the same two elements have the same length. The last fact is the chain condition of Jordan and Dedekind, and it gives the standard test that shows that an order has no grading.

The section needs the covering relation and the minimal and maximal elements of the second section of this chapter.

### Definitions

In this section $\alpha$ and $\beta$ are preorders. An element $m$ is minimal if $x \le m$ gives $m \le x$, and maximal if $m \le x$ gives $x \le m$, as in the second section of this chapter.

**Definition (Graded order).** Let $\alpha$ and $\beta$ be preorders. A $\beta$-*grading* of $\alpha$ is a function $g : \alpha \to \beta$ such that:

1. $g$ is strictly monotone: $a < b$ gives $g(a) < g(b)$;
2. $g$ maps covers to covers: $a \lessdot b$ gives $g(a) \lessdot g(b)$.

An order with a $\beta$-grading is $\beta$-*graded*, and $g(a)$ is the *grade* of $a$.

::: mathlib
`GradeOrder` · `Mathlib.Order.Grade`

The class `GradeOrder 𝕆 α` has the fields `GradeOrder.grade`, `GradeOrder.grade_strictMono` and `GradeOrder.covBy_grade`, the two axioms of the text. The grading type `𝕆` is a parameter of the class, so one order can have instances for several grading types, for example `ℕ`, `ℤ` and `Fin n`.

<?decl GradeOrder?>
:::

The motivation is the rank function of combinatorics. For $\beta = \mathbb{N}$, the cover $m \lessdot n$ holds in $\mathbb{N}$ exactly when $n = m + 1$ (`Nat.covBy_iff_add_one_eq`). So axiom 2 says that the grade increases by exactly $1$ along each cover. Axiom 1 is necessary because an order can have few covers. In $\mathbb{Q}$ no element covers another, so axiom 2 holds for each function, and axiom 1 is the only condition.

The first properties follow from the axioms.

1. A grading detects the covers: $a \lessdot b$ if and only if $a < b$ and $g(a) \lessdot g(b)$. If $a < c < b$, then $g(a) < g(c) < g(b)$, and $g(a) \lessdot g(b)$ fails.
2. If $\alpha$ is a partial order, a grading is monotone. Indeed $a \le b$ gives $a = b$ or $a < b$.
3. If $\alpha$ is a linear order, a grading is injective, and $g(a) \le g(b)$ holds exactly when $a \le b$. Indeed, if $a \le b$ fails, then $b < a$, so $g(b) < g(a)$, and $g(a) \le g(b)$ fails. For $a \ne b$, one of $a < b$ and $b < a$ holds, and it gives $g(a) \ne g(b)$.
4. Each preorder is graded by itself, with the identity as the grading.

**Definition (The grade function).** For a $\beta$-graded order $\alpha$, the *grade function* is the function $a \mapsto g(a)$ of the grading, written $\operatorname{grade}_\beta(a)$.

The index $\beta$ is part of the notation because one order can have several gradings. The set $\mathbb{N}$ is graded by $\mathbb{N}$ with the identity and by $\mathbb{Z}$ with the inclusion.

::: mathlib
`grade` · `Mathlib.Order.Grade`

The function `grade 𝕆 a` takes the grading type as an explicit argument, and it unfolds to the field `GradeOrder.grade` of the instance. Write `grade ℕ a`, because the instance cannot be found without the grading type.

<?decl grade?>
:::

**Definition (Gradings with bounds).** A $\beta$-grading $g$ of $\alpha$ *keeps minimal elements* if $g(a)$ is minimal in $\beta$ for each minimal $a \in \alpha$, and it *keeps maximal elements* if $g(a)$ is maximal in $\beta$ for each maximal $a \in \alpha$. A grading is *bounded* if it keeps minimal and maximal elements.

For $\beta = \mathbb{N}$, a grading that keeps minimal elements gives the grade $0$ to each minimal element. So the grade counts the steps from the bottom, and not from an arbitrary base point. A finite order of rank $n$ in the sense of the books on combinatorics is an order with a bounded grading by $\{0, 1, \dots, n\}$.

::: mathlib
`GradeMinOrder` · `Mathlib.Order.Grade`

The classes `GradeMinOrder 𝕆 α`, `GradeMaxOrder 𝕆 α` and `GradeBoundedOrder 𝕆 α` extend `GradeOrder 𝕆 α`. The first two add one field each, and `GradeBoundedOrder` extends both of them. The fields are `GradeMinOrder.isMin_grade` and `GradeMaxOrder.isMax_grade`.

<?decl GradeMinOrder?>
:::

### Theorems and proofs

**Lemma (The axioms in dot notation).** Let $g$ be a $\beta$-grading of $\alpha$.

1. If $a \lessdot b$, then $g(a) \lessdot g(b)$.
2. If $g$ keeps minimal elements and $a$ is minimal, then $g(a)$ is minimal.
3. If $g$ keeps maximal elements and $a$ is maximal, then $g(a)$ is maximal.

*Proof.* Part 1 is axiom 2 of a grading, and parts 2 and 3 are the definitions of a grading that keeps minimal or maximal elements. $\square$

In Mathlib the three parts are `CovBy.grade`, `IsMin.grade` and `IsMax.grade`. Each takes the grading type as its first explicit argument, so `h.grade ℕ` turns a proof `h : a ⋖ b` into `grade ℕ a ⋖ grade ℕ b`.

**Proposition (Minimal elements and their grades).** Let $g$ be a $\beta$-grading of $\alpha$. If $g(a)$ is minimal in $\beta$, then $a$ is minimal in $\alpha$. So for a grading that keeps minimal elements, $a$ is minimal if and only if $g(a)$ is minimal.

*Proof.* Let $x \le a$, and suppose that $a \le x$ fails. Then $x < a$, so $g(x) < g(a)$. In particular $g(x) \le g(a)$, and the minimality of $g(a)$ gives $g(a) \le g(x)$. This contradicts $g(x) < g(a)$. So $a \le x$, and $a$ is minimal. $\square$

The equivalence is `isMin_grade_iff`, and the dual for maximal elements is `isMax_grade_iff`. With a bottom element, `grade_bot` gives $\operatorname{grade}_\beta(\bot) = \bot$, and `grade_eq_zero_iff` says that for $\beta = \mathbb{N}$ the grade of $a$ is $0$ exactly when $a = \bot$.

**Proposition (A grading by $\mathbb{N}$ gives a well-founded order).** Let $\alpha$ have a grading $g$ by a preorder $\beta$ whose strict order is well-founded. Then the strict order of $\alpha$ is well-founded. In particular, each $\mathbb{N}$-graded order is well-founded.

*Proof.* Let $(x_n)$ be a sequence in $\alpha$ with $x_{n+1} < x_n$ for each $n$. Then $g(x_{n+1}) < g(x_n)$ for each $n$, a descending sequence in $\beta$. This is impossible by the theorem on descending sequences of the section on well-founded orders, and the same theorem gives the claim. $\square$

The proposition is `GradeOrder.wellFoundedLT`. The order $\mathbb{Q}$ is graded by itself, and it is not well-founded, so the hypothesis on $\beta$ is necessary.

The next theorem is the main property of an order graded by $\mathbb{N}$. A *chain of covers* of length $n$ from $a$ to $b$ is a sequence $a = c_0 \lessdot c_1 \lessdot \cdots \lessdot c_n = b$.

**Theorem (Chain condition of Jordan and Dedekind).** Let $g$ be an $\mathbb{N}$-grading of $\alpha$. Each chain of covers from $a$ to $b$ has length $g(b) - g(a)$. In particular, two chains of covers from $a$ to $b$ have the same length.

*Proof.* Let $a = c_0 \lessdot c_1 \lessdot \cdots \lessdot c_n = b$. Prove $g(c_k) = g(a) + k$ by induction on $k \le n$. For $k = 0$ this is $g(c_0) = g(a)$. If $g(c_k) = g(a) + k$ and $k < n$, then $c_k \lessdot c_{k+1}$, so $g(c_k) \lessdot g(c_{k+1})$ in $\mathbb{N}$ by axiom 2. A cover in $\mathbb{N}$ adds $1$, so $g(c_{k+1}) = g(a) + k + 1$. For $k = n$ the claim is $g(b) = g(a) + n$, so $n = g(b) - g(a)$. The second claim follows, because the number $g(b) - g(a)$ depends only on $a$ and $b$. $\square$

The theorem gives a test that an order has no $\mathbb{N}$-grading: find two chains of covers with the same ends and different lengths. The first counterexample below uses this test. The converse direction is also true for a finite order with a least element: if all chains of covers from the least element to $x$ have the same length, then this length is an $\mathbb{N}$-grading. Exercise 5 asks for the proof.

::: mathlib
`CovBy.grade` · `Mathlib.Order.Grade`

The lemma turns `h : a ⋖ b` into `grade 𝕆 a ⋖ grade 𝕆 b`. For `𝕆 = ℕ`, the lemma `Nat.covBy_iff_add_one_eq` turns the result into `grade ℕ a + 1 = grade ℕ b`, the step of the induction above.

<?decl CovBy.grade?>
:::

### Examples

**Example (Finite sets).** Order the finite subsets of a set $X$ by inclusion, and let $g(s) = |s|$, the number of elements. If $s \subsetneq t$, then $|s| < |t|$, so axiom 1 holds. If $s \lessdot t$, then $t = s \cup \{x\}$ for one $x \notin s$: otherwise $t$ has two elements $x, y \notin s$, and $s \subsetneq s \cup \{x\} \subsetneq t$. So $|t| = |s| + 1$, and axiom 2 holds. The only minimal element is $\emptyset$, of grade $0$, so the grading keeps minimal elements. For the subsets of $\{1, 2, 3\}$, the chain $\emptyset \lessdot \{2\} \lessdot \{2, 3\} \lessdot \{1, 2, 3\}$ has length $3 = 3 - 0$, as the theorem says. In Mathlib this is the instance `Finset.instGradeMinOrder_nat`, and `Finset.grade_eq` says `grade ℕ s = s.card`.

**Example (Divisors).** Order the positive divisors of $360 = 2^3 \cdot 3^2 \cdot 5$ by divisibility. Let $g(d)$ be the number of prime factors of $d$, counted with multiplicity, so $g(1) = 0$, $g(12) = 3$ and $g(360) = 6$. A cover $d \lessdot e$ holds exactly when $e/d$ is a prime, and then $g(e) = g(d) + 1$. If $d \mid e$ and $d \ne e$, then $e/d > 1$ has a prime factor, so $g(d) < g(e)$. So $g$ is an $\mathbb{N}$-grading. It keeps minimal elements, since $g(1) = 0$. Each chain of covers from $1$ to $360$ multiplies by one prime at each step, and so it has length $6$. One of them is $1, 2, 4, 8, 24, 72, 360$.

**Example (Each order is graded by itself).** Let $\alpha$ be a preorder and let $g$ be the identity of $\alpha$. Both axioms hold with no proof, and the identity keeps minimal and maximal elements. So each preorder has a bounded grading by itself. In Mathlib this is the instance `Preorder.toGradeBoundedOrder`, and `grade_self` says `grade α a = a`. This grading is of little use by itself, but it shows that the general definition with an arbitrary $\beta$ includes orders with no covers, such as $\mathbb{Q}$.

**Counterexample (The pentagon).** Let $N_5$ be the lattice with elements $0 < a < b < 1$ and $0 < c < 1$, where $c$ is incomparable with $a$ and $b$. The covers are $0 \lessdot a$, $a \lessdot b$, $b \lessdot 1$, $0 \lessdot c$ and $c \lessdot 1$. The chain of covers $0, a, b, 1$ has length $3$, and the chain $0, c, 1$ has length $2$. By the chain condition of Jordan and Dedekind, $N_5$ has no $\mathbb{N}$-grading. The lattice $M_3$ with elements $0 < x, y, z < 1$ has the grading $0 \mapsto 0$, $x, y, z \mapsto 1$ and $1 \mapsto 2$.

**Counterexample (Covers are not enough).** On $\mathbb{N}$, the function $g(n) = 0$ for each $n$ fails axiom 1, and the function $g(n) = 2n$ satisfies axiom 1 and fails axiom 2, since $0 \lessdot 1$ and $0 \lessdot 2$ fails. The only $\mathbb{N}$-gradings of $\mathbb{N}$ are the maps $n \mapsto n + k$ for $k \in \mathbb{N}$, and only $k = 0$ keeps minimal elements.

### The library around it

The module `Mathlib.Order.Grade` has the classes, the lemmas of this section and a few constructions.

- `grade`: the grade function `grade 𝕆 a` of a `GradeOrder 𝕆 α` instance, with the grading type explicit.
- `GradeOrder.grade`: the field of the class behind `grade`; use `grade` in statements.
- `CovBy.grade`: a cover goes to a cover of the grades, the second axiom in dot notation.
- `IsMin.grade`: in a `GradeMinOrder`, a minimal element has a minimal grade.
- `IsMax.grade`: in a `GradeMaxOrder`, a maximal element has a maximal grade.
- `GradeMaxOrder`: a grading that keeps maximal elements, the dual of `GradeMinOrder`.
- `GradeBoundedOrder`: a grading that keeps minimal and maximal elements; it extends `GradeMinOrder` and `GradeMaxOrder`.

The lemmas `grade_strictMono` and `grade_mono` are the two monotonicity properties, and `covBy_iff_lt_covBy_grade` is the first property of the Definitions part. For a linear order, `grade_le_grade_iff`, `grade_lt_grade_iff` and `grade_injective` give the third property.

A grading moves along maps. The constructions `GradeOrder.liftLeft` and `GradeOrder.liftRight` compose a grading with a strictly monotone map that keeps covers, on the side of the grading type or on the side of the order. The instance `GradeOrder.natToInt` turns an $\mathbb{N}$-grading into a $\mathbb{Z}$-grading, and `GradeOrder.finToNat` turns a grading by `Fin n` into an $\mathbb{N}$-grading. The order dual has the dual grading `OrderDual.gradeOrder`, with values in the dual of the grading type, and each maximal chain inherits the grading of the order by `Flag.instGradeOrderSubtypeMem`.

### Exercises

1. (A) Check that the map $n \mapsto n$ from $\mathbb{N}$ to $\mathbb{Z}$ is a $\mathbb{Z}$-grading of $\mathbb{N}$, and that it does not keep minimal elements.
2. (A) Find an $\mathbb{N}$-grading of the lattice of subspaces of $\mathbb{R}^3$, and describe the chains of covers from $0$ to $\mathbb{R}^3$ through the plane $z = 0$.
3. (B) Show that a product $\alpha \times \alpha'$ of two $\mathbb{N}$-graded partial orders, with the product order, has the $\mathbb{N}$-grading $(a, a') \mapsto g(a) + g'(a')$. *Hint:* a cover of the product changes one coordinate by a cover.
4. (B) Let $g$ be an $\mathbb{N}$-grading of $\alpha$ and let $a \le b$. Show that the interval $[a, b]$ has at most $g(b) - g(a) + 1$ elements in each chain.
5. (C) Let $\alpha$ be a finite partial order with a least element $\bot$. Assume that for each $x$, all chains of covers from $\bot$ to $x$ have the same length $h(x)$. Show that $h$ is an $\mathbb{N}$-grading that keeps minimal elements.
6. (C) Show that a partial order with an $\mathbb{N}$-grading and a greatest element has finite chains only, and that it can still be infinite.

### Notes and history

Graded orders are the ranked posets of the books on combinatorics, for example Stanley, *Enumerative Combinatorics*, Volume 1, where the rank function is the grade of this section. The chain condition has the names of Jordan and Dedekind, and it is the order form of the statement of the Jordan-Hölder theorem that two composition series have the same length. The general definition with an arbitrary grading type comes from the Mathlib module, where the grading type can be $\mathbb{N}$, $\mathbb{Z}$, `Fin n` or the order itself.

### Reference

<?reference?>
