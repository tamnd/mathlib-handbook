---
title: Rows, columns and the size of a Young diagram
kind: theory
modules:
  - Mathlib.Combinatorics.Young.YoungDiagram
explains:
  E3: []
  E2: [YoungDiagram.card, YoungDiagram.row, YoungDiagram.col]
  E1: auto
lower:
  YoungDiagram.card: "a definition of the API of YoungDiagram: the number of cells, the size of the partition in YoungDiagram.equivPartition"
  YoungDiagram.row: "a definition of the API of YoungDiagram: the cells of a row as a finite set, with the short facts mem_row_iff and row_eq_prod"
  YoungDiagram.col: "a definition of the API of YoungDiagram: the cells of a column, the twin of YoungDiagram.row by the transpose"
families: []
requires: [V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Rows, columns and the size of a Young diagram

### Overview

Section 2 of this chapter draws a partition as a Young diagram and uses the diagram to define the conjugate partition. That section uses the rows, the columns and the number of cells of a diagram, but it does not prove the facts about them. This section gives these facts, as Mathlib states them, with proofs.

The facts all come from one property. A Young diagram is a finite lower set of cells in $\mathbb{N} \times \mathbb{N}$. So each row is an initial segment $\{0, 1, \dots, \ell - 1\}$ of columns, and its length $\ell$ is the first column that is not in the row. The row lengths decrease from the top row to the bottom row. The number of cells is the sum of the row lengths, and it is also the sum of the column lengths. The last equality is the statement that a partition and its conjugate have the same size.

Mathlib defines a row as a filter of the finite set of cells, and it defines the row length by the first gap, with `Nat.find`. These are two different definitions, and the first theorem below says that they agree. The columns have the same definitions with the coordinates exchanged. Most facts about columns then follow from the facts about rows by the transpose. This pattern, prove it for rows and transpose it to columns, is the method of the whole module.

Throughout, $\mu$ is a Young diagram. A cell is a pair $(i, j) \in \mathbb{N} \times \mathbb{N}$, with $i$ the row and $j$ the column, as in the coordinates of a matrix. Row $0$ is at the top and column $0$ is at the left.

### Definitions

**Definition (Young diagram).** A *Young diagram* is a finite set $\mu \subseteq \mathbb{N} \times \mathbb{N}$ that is a lower set for the product order: if $(i, j) \in \mu$, $i' \le i$ and $j' \le j$, then $(i', j') \in \mu$.

In words, with each cell the diagram contains all the cells above it and all the cells to its left. Mathlib states this property as `YoungDiagram.up_left_mem`.

**Definition (Rows and columns).** Let $i, j \ge 0$. Row $i$ of $\mu$ is the set $\mu_{i, \ast} = \{c \in \mu : c_1 = i\}$ of the cells with first coordinate $i$. Column $j$ of $\mu$ is the set $\mu_{\ast, j} = \{c \in \mu : c_2 = j\}$ of the cells with second coordinate $j$.

::: mathlib
`YoungDiagram.row` · `Mathlib.Combinatorics.Young.YoungDiagram`

`μ.row i : Finset (ℕ × ℕ)` is `μ.cells.filter fun c => c.fst = i`. The lemma `YoungDiagram.mem_row_iff` says `c ∈ μ.row i ↔ c ∈ μ ∧ c.fst = i`, and `YoungDiagram.mk_mem_row_iff` is the form for a pair `(i, j)`. The column `YoungDiagram.col` is `μ.cells.filter fun c => c.snd = j`, with `YoungDiagram.mem_col_iff`.

<?decl YoungDiagram.row?>
:::

The rows and columns are defined for all $i$ and $j$. Most of them are empty, because $\mu$ is finite.

**Definition (Row length and column length).** The *length* of row $i$ is the least $j \ge 0$ with $(i, j) \notin \mu$. The *length* of column $j$ is the least $i \ge 0$ with $(i, j) \notin \mu$. Write $r_i(\mu)$ and $c_j(\mu)$ for them.

These numbers exist because $\mu$ is finite: row $i$ cannot contain the cell $(i, j)$ for every $j$. Mathlib proves this as `YoungDiagram.exists_notMem_row` and then takes `Nat.find` of it. The definition by the first gap is the definition of `YoungDiagram.rowLen` and `YoungDiagram.colLen`. The docstring of the module says that the definition by the number of cells is not convenient, because the first gap gives the order properties at once.

**Definition (Size).** The *size* of $\mu$ is its number of cells, $|\mu|$.

::: mathlib
`YoungDiagram.card` · `Mathlib.Combinatorics.Young.YoungDiagram`

`μ.card : ℕ` is `μ.cells.card`. It is an abbreviation, so lemmas about `Finset.card` apply to it directly. It is the size $n$ in `YoungDiagram.equivPartition : { μ : YoungDiagram // μ.card = n } ≃ Nat.Partition n` of Section 2, and `YoungDiagram.card_transpose` says that the transpose keeps it.

<?decl YoungDiagram.card?>
:::

The *transpose* of $\mu$ is $\mu^t = \{(j, i) : (i, j) \in \mu\}$, as in Section 2. It is again a lower set, so it is a Young diagram.

### Theorems and proofs

The first three results are about rows. They are the four facts that the docstring of the rows part of the module lists.

**Lemma (Membership by the row length).** For all $i, j$, $(i, j) \in \mu$ if and only if $j < r_i(\mu)$.

*Proof.* Let $\ell = r_i(\mu)$. If $j < \ell$, then $(i, j) \in \mu$, because $\ell$ is the least $j'$ with $(i, j') \notin \mu$. Conversely, let $(i, j) \in \mu$ and suppose $\ell \le j$. The cell $(i, \ell)$ is to the left of $(i, j)$ or equal to it, so it is in $\mu$ by the lower set property. This contradicts the choice of $\ell$. So $j < \ell$. $\square$

This is `YoungDiagram.mem_iff_lt_rowLen`. In Lean the first direction is `Nat.lt_find_iff`, and the second direction is `YoungDiagram.up_left_mem`.

**Lemma (A row is a product).** For each $i$, row $i$ of $\mu$ is $\{i\} \times \{0, 1, \dots, r_i(\mu) - 1\}$. So the length of row $i$ is its number of cells: $r_i(\mu) = |\mu_{i, \ast}|$.

*Proof.* A cell $(a, b)$ is in row $i$ if and only if $a = i$ and $(i, b) \in \mu$. By the lemma above, the second condition is $b < r_i(\mu)$. This is the membership condition of the product. The product of a set of one element and a set of $\ell$ elements has $\ell$ elements, by `Finset.card_product`. $\square$

These are `YoungDiagram.row_eq_prod` and `YoungDiagram.rowLen_eq_card`. The lemma shows that the two possible definitions of the row length agree. The proof of each later fact uses the definition that makes it short.

**Proposition (The row lengths decrease).** If $i_1 \le i_2$, then $r_{i_2}(\mu) \le r_{i_1}(\mu)$.

*Proof.* Suppose $r_{i_1}(\mu) < r_{i_2}(\mu)$, and let $j = r_{i_1}(\mu)$. By the membership lemma, $(i_2, j) \in \mu$. The cell $(i_1, j)$ is above it, so $(i_1, j) \in \mu$. Again by the membership lemma, $j < r_{i_1}(\mu) = j$, which is false. $\square$

This is `YoungDiagram.rowLen_anti`.

The next result moves the three facts to the columns.

**Proposition (Columns are rows of the transpose).** For each $j$, the length of column $j$ of $\mu$ is the length of row $j$ of $\mu^t$: $c_j(\mu) = r_j(\mu^t)$. So $(i, j) \in \mu$ if and only if $i < c_j(\mu)$, column $j$ is $\{0, \dots, c_j(\mu) - 1\} \times \{j\}$, its number of cells is $c_j(\mu)$, and $j_1 \le j_2$ implies $c_{j_2}(\mu) \le c_{j_1}(\mu)$.

*Proof.* The cell $(i, j)$ is in $\mu$ if and only if $(j, i)$ is in $\mu^t$. So the least $i$ with $(i, j) \notin \mu$ is the least $i$ with $(j, i) \notin \mu^t$, and the two lengths are equal. Apply the membership lemma and the proposition on rows to $\mu^t$, and translate back by the same equivalence. The description of the column as a product then follows as for rows. $\square$

In Mathlib these are `YoungDiagram.rowLen_transpose` and `YoungDiagram.colLen_transpose`, then `YoungDiagram.mem_iff_lt_colLen`, `YoungDiagram.col_eq_prod`, `YoungDiagram.colLen_eq_card` and `YoungDiagram.colLen_anti`. The Lean proofs of the column facts rewrite with the transpose and use the row facts.

**Proposition (The non-empty rows).** Row $i$ of $\mu$ is non-empty if and only if $i < c_0(\mu)$. So $\mu$ has exactly $c_0(\mu)$ non-empty rows, and they are the rows $0, 1, \dots, c_0(\mu) - 1$.

*Proof.* Row $i$ is non-empty if and only if $r_i(\mu) > 0$, by the product lemma. By the membership lemma, $r_i(\mu) > 0$ if and only if $(i, 0) \in \mu$. By the column form of the membership lemma, this holds if and only if $i < c_0(\mu)$. $\square$

So the list of the non-zero row lengths, `YoungDiagram.rowLens`, has length $c_0(\mu)$. This is `YoungDiagram.length_rowLens`.

**Theorem (The size as a sum of lengths).** The size of $\mu$ is the sum of its row lengths and also the sum of its column lengths:
$$|\mu| = \sum_{i = 0}^{c_0(\mu) - 1} r_i(\mu) = \sum_{j = 0}^{r_0(\mu) - 1} c_j(\mu).$$

*Proof.* Each cell $(i, j) \in \mu$ has $i < c_0(\mu)$, because the cell $(i, 0)$ is to its left and is in $\mu$. So the map $c \mapsto c_1$ sends $\mu$ into $\{0, \dots, c_0(\mu) - 1\}$. Count the cells of $\mu$ by the value of this map: the cells with $c_1 = i$ are the cells of row $i$, and there are $r_i(\mu)$ of them by the product lemma. This gives the first equality.

For the second equality, apply the first one to $\mu^t$. The transpose is a bijection from $\mu$ to $\mu^t$, so $|\mu^t| = |\mu|$. By the proposition on columns, the rows of $\mu^t$ have the lengths $r_j(\mu^t) = c_j(\mu)$, and $c_0(\mu^t) = r_0(\mu)$. $\square$

The first equality is `YoungDiagram.sum_rowLens_eq_card`, and its proof in Lean is the count by fibres, `Finset.card_eq_sum_card_fiberwise`. The equality of the sizes of $\mu$ and $\mu^t$ is `YoungDiagram.card_transpose`.

**Corollary (A diagram fills a rectangle).** The diagram $\mu$ is contained in the rectangle $\{0, \dots, c_0(\mu) - 1\} \times \{0, \dots, r_0(\mu) - 1\}$. So $|\mu| \le r_0(\mu)\, c_0(\mu)$.

*Proof.* Let $(i, j) \in \mu$. The cell $(i, 0)$ is in $\mu$, so $i < c_0(\mu)$. The cell $(0, j)$ is in $\mu$, so $j < r_0(\mu)$. In the theorem, each of the $c_0(\mu)$ terms of the first sum is at most $r_0(\mu)$, by the proposition on rows. $\square$

In the language of partitions, $r_0(\mu)$ is the largest part, $c_0(\mu)$ is the number of parts, and the column lengths are the parts of the conjugate partition. So the theorem says again that a partition and its conjugate are partitions of the same number.

### Examples

**Example (The diagram of $(5, 3, 3, 1)$).** The docstring of the module draws this diagram:
$$\begin{array}{ccccc} \square & \square & \square & \square & \square \\ \square & \square & \square & & \\ \square & \square & \square & & \\ \square & & & & \end{array}$$
Its row lengths are $r_0 = 5$, $r_1 = 3$, $r_2 = 3$, $r_3 = 1$, and $r_i = 0$ for $i \ge 4$. Row $2$ is $\{(2, 0), (2, 1), (2, 2)\} = \{2\} \times \{0, 1, 2\}$, as the product lemma says. The column lengths are $c_0 = 4$, $c_1 = 3$, $c_2 = 3$, $c_3 = 1$, $c_4 = 1$, and $c_j = 0$ for $j \ge 5$. Column $3$ is $\{(0, 3)\}$, because only the top row is long enough. The two sums of the theorem are
$$5 + 3 + 3 + 1 = 12 = 4 + 3 + 3 + 1 + 1.$$
The diagram has $c_0 = 4$ non-empty rows, and it fits in the rectangle of $4$ rows and $5$ columns, with $12 \le 20$. The conjugate partition is $(4, 3, 3, 1, 1)$.

**Example (A hook).** The diagram of $(3, 1, 1)$ has the cells $(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)$. Its row lengths are $3, 1, 1$ and its column lengths are $3, 1, 1$. So $c_j(\mu) = r_j(\mu)$ for all $j$, and by the proposition on columns, $\mu$ and $\mu^t$ have the same rows. A diagram is equal to its transpose exactly when this happens: the partition is *self-conjugate*.

**Counterexample (The lower set property is needed).** Let $S = \{(0, 0), (0, 2)\}$. This set is not a Young diagram, because $(0, 1) \notin S$ while $(0, 2) \in S$. Its first row as a filter has $2$ cells, but the first gap of the row is the column $1$. So the two definitions of the row length give $2$ and $1$, and the product lemma fails. Each proof above uses the lower set property in this way.

### The library around it

The module `Mathlib.Combinatorics.Young.YoungDiagram` puts the results of this section in two parts, one for rows and one for columns. The rows part proves the membership lemma, the product lemma and the monotonicity. The columns part has the same API and proves it from the rows part by `YoungDiagram.rowLen_transpose`. The last part of the module defines the list `YoungDiagram.rowLens` of the non-zero row lengths, proves that it decreases (`YoungDiagram.rowLens_sorted`) and that its sum is the size (`YoungDiagram.sum_rowLens_eq_card`). It builds a diagram from a decreasing list with `YoungDiagram.ofRowLens`, and `YoungDiagram.equivListRowLens` is the bijection between Young diagrams and decreasing lists of positive integers.

- `YoungDiagram.card`: the size $|\mu|$, an abbreviation for the number of elements of `μ.cells`.
- `YoungDiagram.row`: row $i$ as a finite set of cells, a filter of `μ.cells`.
- `YoungDiagram.col`: column $j$ as a finite set of cells. `YoungDiagram.col_eq_prod` and `YoungDiagram.colLen_eq_card` are its product lemma.

The module has no hook lengths and no corners of a diagram. The order on diagrams is inclusion, with `YoungDiagram.mem_sup` and `YoungDiagram.mem_inf` for the union and the intersection, and `YoungDiagram.transposeOrderIso` packs the transpose as an order isomorphism.

### Exercises

1. (A) Let $\mu$ be the diagram of $(4, 2, 1)$. Write row $1$ and column $1$ as sets of cells. Compute all $r_i(\mu)$ and $c_j(\mu)$, and check the two sums of the theorem.
2. (A) Show that $r_i(\mu) = 0$ if and only if $i \ge c_0(\mu)$, and that $c_j(\mu) = 0$ if and only if $j \ge r_0(\mu)$.
3. (A) Show that $|\mu| = r_0(\mu)\, c_0(\mu)$ if and only if $\mu$ is the full rectangle of the corollary.
4. (B) Let $\mu$ and $\nu$ be Young diagrams. Show that $r_i(\mu \cup \nu) = \max(r_i(\mu), r_i(\nu))$ and $r_i(\mu \cap \nu) = \min(r_i(\mu), r_i(\nu))$ for each $i$. Hint: use the membership lemma for each of the three diagrams.
5. (B) Show that $c_j(\mu)$ is the number of $i$ with $r_i(\mu) > j$. Deduce that the parts of the conjugate of a partition $\lambda$ are the numbers $\lambda'_j = |\{i : \lambda_i > j\}|$.
6. (B) Let $\mu \subseteq \nu$ be Young diagrams. Show that $r_i(\mu) \le r_i(\nu)$ for each $i$, and that $\mu = \nu$ if and only if $|\mu| = |\nu|$.
7. (C) The *Durfee square* of $\mu$ is the largest square $\{0, \dots, d - 1\}^2$ contained in $\mu$. Show that $d$ is the number of $i$ with $r_i(\mu) > i$, that $\mu^t$ has the same $d$, and that $d^2 \le |\mu| \le d^2 + d\,(r_0(\mu) + c_0(\mu) - 2d)$.

### Notes and history

The coordinates of this section are the "English notation" of the docstring: row $0$ is at the top and the rows go down, as in a matrix. In the "French notation" the diagram is drawn upside down, with the first row at the bottom, and the cell $(i, j)$ has the coordinates of a point in the plane. The results do not depend on the drawing, but the words "up", "left" and "corner" do. The books of Stanley, *Enumerative Combinatorics*, Volume 2, and of Fulton, *Young Tableaux*, use the English notation.

### Reference

<?reference?>
