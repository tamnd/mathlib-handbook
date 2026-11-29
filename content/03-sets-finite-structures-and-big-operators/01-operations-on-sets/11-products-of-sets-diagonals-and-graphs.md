---
title: "Products of sets, diagonals and graphs"
kind: theory
modules:
  - Mathlib.Data.Set.Operations
explains:
  E3: [Set.prod]
  E2: [Set.pi, Set.diagonal, Set.offDiag, Set.graphOn, Set.image2, Set.seq]
  E1: auto
lower:
  Set.pi: "the form of Set.prod for a family of sets indexed by a type; its API is Set.mem_pi and Set.pi_nonempty_iff"
  Set.diagonal: "a fixed set of the product of a type with itself; Set.prod_sdiff_diagonal gives its relation to Set.offDiag"
  Set.offDiag: "the part of Set.prod s s outside Set.diagonal, by Set.prod_sdiff_diagonal"
  Set.graphOn: "the image of a set under the map to pairs, a subset of Set.prod; Set.mem_graphOn is its membership rule"
  Set.image2: "the image of Set.prod s t under the uncurried function, by Set.image_prod"
  Set.seq: "the special case of Set.image2 for the application of functions, by Set.seq_eq_image2"
families: []
requires: [V01.C02, V01.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Products of sets, diagonals and graphs

### Overview

The product $\alpha \times \beta$ of two types is the type of pairs $(a, b)$. For sets $s \subseteq \alpha$ and $t \subseteq \beta$, the product $s \times t$ is the set of the pairs whose first coordinate is in $s$ and whose second coordinate is in $t$. A rectangle in the plane is the product of two intervals. The product is the base of many constructions: the graph of a function on $s$ is a subset of a product, the diagonal and the off diagonal split the square $s \times s$, and the image of two sets under a function of two arguments is the image of a product.

This section gives the definition of the product, proves its main properties, and then treats the related constructions: the product of a family of sets, the diagonal, the off diagonal, the graph of a function on a set, and the binary image. Section 6 of this chapter gives the full API of these constructions. Here the focus is on the proofs, and on the empty factor, which is the source of the extra conditions in many rules.

### Definitions

In this section $s, s_1, s_2 \subseteq \alpha$ and $t, t_1, t_2 \subseteq \beta$ are sets. For a pair $p$, the coordinates are $p_1$ and $p_2$.

**Definition (Product of two sets).** The *product* of $s$ and $t$ is the set
$$s \times t = \{p \in \alpha \times \beta \mid p_1 \in s \text{ and } p_2 \in t\}.$$

So $(a, b) \in s \times t$ if and only if $a \in s$ and $b \in t$. The product is a subset of the product type, not a new type. This lets the operations on sets of pairs (union, intersection, complement, image) apply to it with no change.

::: mathlib
`Set.prod` · `Mathlib.Data.Set.Operations`

`Set.prod s t` is the set `{p | p.1 ∈ s ∧ p.2 ∈ t}`, written `s ×ˢ t`. The superscript in the notation separates it from the product of types `α × β`. The membership rule is `Set.mem_prod`, and it holds by definition.

<?decl Set.prod?>
:::

**Definition (Product of a family).** Let $\iota$ be a type, let $\alpha_i$ be a type for each $i \in \iota$, and let $t_i \subseteq \alpha_i$. For $s \subseteq \iota$, the *product of the family over* $s$ is the set of dependent functions $f$ with $f(i) \in t_i$ for each $i \in s$.

For $s = \iota$ this is the usual product of a family of sets. For a smaller $s$ the indices outside $s$ have no condition. So the product over $s = \emptyset$ is the set of all functions.

::: mathlib
`Set.pi` · `Mathlib.Data.Set.Operations`

`Set.pi s t` has the type `Set ((i : ι) → α i)`, and `Set.mem_pi` gives its membership rule. The case $s = \iota$ is written `Set.univ.pi t`. The product over the empty index set is everything, by `Set.empty_pi`.

<?decl Set.pi?>
:::

**Definition (Diagonal and off diagonal).** The *diagonal* of $\alpha$ is the set $\Delta_\alpha = \{p \in \alpha \times \alpha \mid p_1 = p_2\}$. The *off diagonal* of $s \subseteq \alpha$ is the set of pairs $(x, y)$ with $x, y \in s$ and $x \ne y$.

::: mathlib
`Set.diagonal` · `Mathlib.Data.Set.Operations`

`Set.diagonal α` takes the type as an explicit argument. Its membership rule is `Set.mem_diagonal_iff`, and `Set.diagonal_subset_iff` says that it lies in a set $u$ of pairs if and only if $(x, x) \in u$ for each $x$.

<?decl Set.diagonal?>
:::

::: mathlib
`Set.offDiag` · `Mathlib.Data.Set.Operations`

`Set.offDiag s` has the membership rule `Set.mem_offDiag`. The lemma `Set.offDiag_eq_sep_prod` writes it as a part of `s ×ˢ s`, and `Set.offDiag_subset_prod` gives the inclusion.

<?decl Set.offDiag?>
:::

**Definition (Graph on a set).** The *graph* of $f : \alpha \to \beta$ on $s$ is the set of pairs $(x, f(x))$ with $x \in s$. It is the image of $s$ under the map $x \mapsto (x, f(x))$.

::: mathlib
`Set.graphOn` · `Mathlib.Data.Set.Operations`

`Set.graphOn f s` is defined as an image. Its membership rule `Set.mem_graphOn` says $p \in$ `Set.graphOn f s` if and only if $p_1 \in s$ and $f(p_1) = p_2$. The graph on the whole type is a range, by `Set.graphOn_univ_eq_range`.

<?decl Set.graphOn?>
:::

**Definition (Binary image).** Let $f : \alpha \to \beta \to \gamma$. The *binary image* of $s$ and $t$ under $f$ is the set $\operatorname{image2}(f, s, t) = \{f(a, b) \mid a \in s,\ b \in t\}$.

The sum $s + t$ of two sets of numbers is the binary image under addition. If $s$ is a set of functions $\alpha \to \beta$ and $t \subseteq \alpha$, the binary image under the application $(g, a) \mapsto g(a)$ is the set of all values $g(a)$ with $g \in s$ and $a \in t$.

::: mathlib
`Set.image2` · `Mathlib.Data.Set.Operations`

`Set.image2 f s t` takes a curried function `f : α → β → γ`. Its membership rule is `Set.mem_image2`. The API of the binary image is in `Mathlib.Data.Set.NAry`.

<?decl Set.image2?>
:::

::: mathlib
`Set.seq` · `Mathlib.Data.Set.Operations`

`Set.seq s t` takes a set `s` of functions `α → β` and a set `t ⊆ α`. It is the binary image under the application of functions, by `Set.seq_eq_image2`. It gives the operation of the structure of an applicative functor on `Set`.

<?decl Set.seq?>
:::

### Theorems and proofs

**Theorem (Products and the lattice operations).**

1. If $s_1 \subseteq s_2$ and $t_1 \subseteq t_2$, then $s_1 \times t_1 \subseteq s_2 \times t_2$.
2. $(s_1 \times t_1) \cap (s_2 \times t_2) = (s_1 \cap s_2) \times (t_1 \cap t_2)$.
3. $s \times (t_1 \cup t_2) = (s \times t_1) \cup (s \times t_2)$.
4. The complement of $s \times t$ is $(s^c \times \beta) \cup (\alpha \times t^c)$.

*Proof.* Each part follows from the membership rule. Let $p$ be a pair. For 1, if $p_1 \in s_1$ and $p_2 \in t_1$, then $p_1 \in s_2$ and $p_2 \in t_2$. For 2, $p$ lies in both products if and only if $p_1 \in s_1$, $p_2 \in t_1$, $p_1 \in s_2$ and $p_2 \in t_2$, and this is the condition for $(s_1 \cap s_2) \times (t_1 \cap t_2)$. For 3, $p_2 \in t_1 \cup t_2$ if and only if $p_2 \in t_1$ or $p_2 \in t_2$, and the condition $p_1 \in s$ is common. For 4, $p \notin s \times t$ if and only if $p_1 \notin s$ or $p_2 \notin t$. The first case is $p \in s^c \times \beta$, and the second case is $p \in \alpha \times t^c$. $\square$

The union of two products is not a product in general. For example $(\{0\} \times \{0\}) \cup (\{1\} \times \{1\})$ contains $(0, 0)$ and $(1, 1)$ and not $(0, 1)$, but a product that contains the two first pairs also contains $(0, 1)$. In Mathlib the four parts are `Set.prod_mono`, `Set.prod_inter_prod`, `Set.prod_union` and `Set.compl_prod_eq_union`.

**Theorem (Empty factors).** The product $s \times t$ is empty if and only if $s = \emptyset$ or $t = \emptyset$. Hence, $s \times t \subseteq s_1 \times t_1$ holds if and only if $s \subseteq s_1$ and $t \subseteq t_1$, or $s = \emptyset$, or $t = \emptyset$.

*Proof.* If $s$ is empty, then no pair has its first coordinate in $s$, so $s \times t$ is empty, and in the same way for $t$. Conversely, if $a \in s$ and $b \in t$, then $(a, b) \in s \times t$. This proves the first claim.

For the second claim, the cases $s = \emptyset$ and $t = \emptyset$ give an empty product, which lies in each set. The first case of the condition gives the inclusion by the monotonicity of the product. Conversely, let $s \times t \subseteq s_1 \times t_1$ with $s$ and $t$ nonempty, and fix $b \in t$. For $a \in s$, the pair $(a, b)$ lies in $s \times t$, so $a \in s_1$. Thus $s \subseteq s_1$, and the same argument with a fixed $a \in s$ gives $t \subseteq t_1$. $\square$

The proof shows where the condition comes from: a point of $t$ is needed to test the points of $s$. In Mathlib the two claims are `Set.prod_eq_empty_iff` and `Set.prod_subset_prod_iff`. The form for nonempty sets is `Set.prod_nonempty_iff`.

**Theorem (Finite products).** If $s$ and $t$ are finite, then $s \times t$ is finite, and $|s \times t| = |s| \cdot |t|$.

*Proof.* Let $s = \{a_1, \ldots, a_m\}$ and $t = \{b_1, \ldots, b_n\}$ with distinct elements. The product is the union of the sets $\{a_i\} \times t$ for $i = 1, \ldots, m$. These sets are disjoint, because their pairs have different first coordinates. Each set $\{a_i\} \times t$ is the image of $t$ under the injective map $b \mapsto (a_i, b)$, so it has $n$ elements. So $s \times t$ is finite with $m \cdot n$ elements. $\square$

In Mathlib the finiteness is `Set.Finite.prod`, and the count is `Set.ncard_prod`, stated with `Set.ncard`. Chapter 5 gives the theory of `Set.ncard`. The same argument with the countable sets of Chapter 8 gives `Set.Countable.prod`.

**Proposition (The square splits).** For $s \subseteq \alpha$, the off diagonal of $s$ is the set $(s \times s) \setminus \Delta_\alpha$.

*Proof.* A pair $p$ lies in $(s \times s) \setminus \Delta_\alpha$ if and only if $p_1 \in s$, $p_2 \in s$ and $p_1 \ne p_2$. This is the definition of the off diagonal. $\square$

So $s \times s$ is the disjoint union of the off diagonal and of the pairs $(x, x)$ with $x \in s$. For a finite $s$ with $n$ elements, the theorem on finite products gives $n^2$ pairs, and the off diagonal has $n^2 - n = n(n - 1)$ of them. In Mathlib this is `Set.prod_sdiff_diagonal`.

**Proposition (The graph on a set).** The graph of $f$ on $s$ is a subset of $s \times \beta$, and the first projection is injective on it.

*Proof.* A pair of the graph is $(x, f(x))$ with $x \in s$, so its first coordinate lies in $s$. Two pairs $(x, f(x))$ and $(y, f(y))$ with the same first coordinate have $x = y$, so they are equal. $\square$

This is the property that makes a subset of a product the graph of a function: each first coordinate appears at most once. In Mathlib the injectivity of the projection is `Set.fst_injOn_graph`, stated with `Set.InjOn` of Section 10.

**Proposition (Binary images are images of products).** For $f : \alpha \to \beta \to \gamma$, the binary image $\operatorname{image2}(f, s, t)$ is the image of $s \times t$ under the map $p \mapsto f(p_1, p_2)$. If $s$ and $t$ are finite, then the binary image is finite.

*Proof.* A point $c$ lies in the image of $s \times t$ if and only if $c = f(p_1, p_2)$ for a pair $p$ with $p_1 \in s$ and $p_2 \in t$. This is the condition $c = f(a, b)$ with $a \in s$ and $b \in t$. The image of the finite set $s \times t$ is finite. $\square$

In Mathlib the first claim is `Set.image_prod`, and `Set.image2_mk_eq_prod` is the special case $f(a, b) = (a, b)$, which gives the product back. The finiteness is `Set.Finite.image2`.

### Examples

**Example (A rectangle).** Let $s = [0, 2]$ and $t = [0, 1]$ in $\mathbb{R}$. Then $s \times t$ is the closed rectangle with corners $(0, 0)$ and $(2, 1)$. With $s_2 = [1, 3]$ and $t_2 = [0, 1]$, the theorem on lattice operations gives $(s \times t) \cap (s_2 \times t_2) = [1, 2] \times [0, 1]$. The union of the two rectangles is $[0, 3] \times [0, 1]$, which is a product because the second factors are equal, by `Set.union_prod`.

**Example (A finite product and its off diagonal).** Let $s = \{1, 2, 3\} \subseteq \mathbb{N}$. Then $s \times s$ has $3 \cdot 3 = 9$ pairs. The pairs $(1, 1)$, $(2, 2)$ and $(3, 3)$ lie on the diagonal, and the off diagonal is the set of the other $6$ pairs: $(1, 2)$, $(1, 3)$, $(2, 1)$, $(2, 3)$, $(3, 1)$ and $(3, 2)$. This is $3 \cdot 2 = 6$, as the splitting of the square says.

**Example (A binary image).** Let $s = \{1, 2\}$ and $t = \{10, 20\}$ in $\mathbb{N}$, and let $f(a, b) = a + b$. The product $s \times t$ has four pairs, and their values are $11$, $21$, $12$ and $22$. So $\operatorname{image2}(f, s, t) = \{11, 12, 21, 22\}$. With $t = \{1, 2\}$ the four pairs give the values $2, 3, 3, 4$, and the binary image $\{2, 3, 4\}$ has only three points. So the binary image can be smaller than the product.

**Counterexample (A product with an empty factor).** Let $s = \{0, 1\}$, $s_1 = \{0\}$ and $t = t_1 = \emptyset$. Then $s \times t = \emptyset$, so $s \times t \subseteq s_1 \times t_1$. But $s \not\subseteq s_1$. So the inclusion of products does not give the inclusion of the factors without the conditions of the theorem on empty factors.

### The library around it

- `Set.prod`: the product of two sets, with `Set.mem_prod`, `Set.prod_mono`, `Set.prod_inter_prod`, `Set.prod_eq_empty_iff`, `Set.prod_subset_prod_iff`, `Set.Finite.prod` and `Set.ncard_prod`. Section 6 of this chapter lists more of its API.
- `Set.pi`: the product of a family of sets over an index set, with `Set.mem_pi`, `Set.empty_pi` and `Set.pi_nonempty_iff`. The last one uses a choice of a point in each set.
- `Set.diagonal`: the pairs with equal coordinates, with `Set.mem_diagonal_iff` and `Set.diagonal_nonempty`.
- `Set.offDiag`: the pairs of distinct points of a set, with `Set.mem_offDiag`, `Set.prod_sdiff_diagonal` and `Set.Finite.offDiag`.
- `Set.graphOn`: the graph of a function on a set, with `Set.mem_graphOn`, `Set.graphOn_comp` and `Set.fst_injOn_graph`.
- `Set.image2`: the binary image, with `Set.mem_image2`, `Set.image_prod`, `Set.image2_swap` and `Set.Nonempty.image2`.
- `Set.seq`: the binary image under application, with `Set.mem_seq_iff` and `Set.seq_eq_image2`.

### Exercises

1. (A) List the pairs of $\{0, 1\} \times \{a, b, c\}$, and check the count of the theorem on finite products.
2. (A) Prove $(s_1 \cup s_2) \times t = (s_1 \times t) \cup (s_2 \times t)$ from the membership rule.
3. (A) Prove that the diagonal of $\alpha$ is the graph of the identity map on the whole type.
4. (B) Let $s$ be nonempty. Prove that $s \times t_1 = s \times t_2$ implies $t_1 = t_2$. Give a counterexample when $s$ is empty.
5. (B) Let $u \subseteq \alpha \times \beta$ be a set such that for each $x \in \alpha$ there is exactly one $y$ with $(x, y) \in u$. Prove that $u$ is the graph of a function on the whole type $\alpha$.
6. (B) Compute $\operatorname{image2}(f, s, t)$ for $f(a, b) = a \cdot b$ and $s = t = \{1, 2, 3\}$ in $\mathbb{N}$, and compare its size with $|s \times t|$.
7. (C) Let $f : \alpha \to \beta \to \gamma$, and let $s$ and $t$ be finite. Prove that $|\operatorname{image2}(f, s, t)| = |s| \cdot |t|$ if and only if the map $p \mapsto f(p_1, p_2)$ is injective on $s \times t$.

### Notes and history

The product of two sets carries the name of René Descartes, who described the points of the plane by pairs of coordinates. The product of an infinite family is nonempty when all its factors are nonempty only by the axiom of choice, and this statement is one of the standard forms of the axiom.

### Reference

<?reference?>
