---
title: Countable dense linear orders and the back-and-forth method
kind: theory
modules:
  - Mathlib.Order.CountableDenseLinearOrder
explains:
  E3: [Order.iso_of_countable_dense]
  E2: [Order.PartialIso, Order.PartialIso.exists_across, Order.exists_between_finsets, Order.embedding_from_countable_to_dense]
  E1: auto
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Countable dense linear orders and the back-and-forth method

### Overview

The rational numbers, the rationals in the open interval $(0, 1)$, the dyadic rationals $k / 2^n$ and the rationals other than $0$ look different, but as orders they are the same: any two of them are order isomorphic. The theorem of Cantor explains this. A countable linear order that is dense, nonempty and without a least or a greatest element is isomorphic to $\mathbb{Q}$. So four simple properties determine the order up to isomorphism.

The proof is the back-and-forth method. It builds the isomorphism one point at a time, as a growing finite map that keeps the order. The steps alternate: a step forward gives an image to the next point of the first order, and a step back gives a preimage to the next point of the second order. This section proves the theorem with this method, after two lemmas on finite partial maps. It uses the order isomorphisms of Section 2 of this chapter.

### Definitions

**Definition (Dense, without endpoints).** A linear order $\alpha$ is *dense* if for $x < y$ in $\alpha$ there is $z$ with $x < z < y$. It has *no least element* if for each $x$ there is $y < x$, and *no greatest element* if for each $x$ there is $y > x$.

The order $\mathbb{Q}$ is dense, because $x < (x + y)/2 < y$, and $x - 1 < x < x + 1$ shows that it has no endpoints. The order $\mathbb{Z}$ has no endpoints, but it is not dense: no integer lies strictly between $0$ and $1$.

**Definition (Finite partial isomorphism).** Let $\alpha$ and $\beta$ be linear orders. A *finite partial isomorphism* from $\alpha$ to $\beta$ is a finite set $f$ of pairs $(a, b) \in \alpha \times \beta$ such that, for any two pairs $(a, b)$ and $(a', b')$ of $f$,
$$a < a' \iff b < b', \qquad a = a' \iff b = b'.$$
Then $f$ is the graph of an order isomorphism from the finite set of its first coordinates onto the finite set of its second coordinates. The inverse set $\{(b, a) \mid (a, b) \in f\}$ is a finite partial isomorphism from $\beta$ to $\alpha$.

### Theorems and proofs

**Lemma 1 (Filling a gap).** Let $\beta$ be a nonempty dense linear order without endpoints, and let $L, H \subseteq \beta$ be finite sets with $l < h$ for each $l \in L$ and $h \in H$. Then there is $m \in \beta$ with $l < m$ for each $l \in L$ and $m < h$ for each $h \in H$.

*Proof.* There are four cases. If $L$ and $H$ are empty, any element of $\beta$ works, and $\beta$ is nonempty. If $L$ is empty and $H$ is not, let $h_0$ be the least element of the finite set $H$. Since $\beta$ has no least element, there is $m < h_0$, and then $m < h$ for each $h \in H$. If $H$ is empty and $L$ is not, the dual argument with the greatest element of $L$ works. If neither is empty, let $l_0 = \max L$ and $h_0 = \min H$. Then $l_0 < h_0$, and density gives $m$ with $l_0 < m < h_0$. $\square$

Each hypothesis on $\beta$ enters exactly once: nonemptiness in the first case, the absence of endpoints in the second and third, density in the fourth.

**Lemma 2 (One more point).** Let $\alpha$ be a linear order, let $\beta$ be a nonempty dense linear order without endpoints, and let $f$ be a finite partial isomorphism from $\alpha$ to $\beta$. For each $a \in \alpha$ there is $b \in \beta$ such that $f \cup \{(a, b)\}$ is a finite partial isomorphism.

*Proof.* Let $f = \{(a_1, b_1), \dots, (a_k, b_k)\}$. If $a = a_i$ for some $i$, take $b = b_i$. Then the new pair is already in $f$.

Otherwise $a \ne a_i$ for each $i$. Let $L = \{b_i \mid a_i < a\}$ and $H = \{b_i \mid a_i > a\}$. Each $b_i$ is in exactly one of the two sets. If $b_i \in L$ and $b_j \in H$, then $a_i < a < a_j$, so $a_i < a_j$, and $b_i < b_j$ because $f$ keeps the order. So Lemma 1 applies and gives $b$ with $L < b < H$. Now compare the new pair $(a, b)$ with a pair $(a_i, b_i)$. If $a_i < a$, then $b_i \in L$ and $b_i < b$. If $a_i > a$, then $b_i \in H$ and $b_i > b$. The case $a_i = a$ does not occur, and $b \ne b_i$ in both cases. So $f \cup \{(a, b)\}$ is a finite partial isomorphism. $\square$

Lemma 2 applied to the inverse of $f$ gives the step back: if $\alpha$ is a nonempty dense linear order without endpoints, then for each $b \in \beta$ there is $a \in \alpha$ such that $f \cup \{(a, b)\}$ is a finite partial isomorphism.

**Theorem (Cantor).** Let $\alpha$ and $\beta$ be countable, nonempty, dense linear orders without endpoints. Then $\alpha$ and $\beta$ are order isomorphic.

*Proof.* Each of the sets is countable and nonempty, so there are surjections $n \mapsto a_n$ from $\mathbb{N}$ onto $\alpha$ and $n \mapsto b_n$ from $\mathbb{N}$ onto $\beta$. The lists can repeat elements.

*Construction.* Define finite partial isomorphisms $f_0 \subseteq f_1 \subseteq f_2 \subseteq \cdots$ by induction. Let $f_0 = \emptyset$. Given $f_{2n}$, Lemma 2 gives $f_{2n+1} = f_{2n} \cup \{(a_n, c)\}$ for some $c \in \beta$. Given $f_{2n+1}$, the step back gives $f_{2n+2} = f_{2n+1} \cup \{(d, b_n)\}$ for some $d \in \alpha$. Each step uses the hypotheses on the order on the other side. Let $F = \bigcup_k f_k$.

*Two pairs of $F$ lie in one $f_k$.* If $(a, b) \in f_i$ and $(a', b') \in f_j$, both pairs are in $f_{\max(i, j)}$, since the sets increase.

*$F$ is the graph of a function $h : \alpha \to \beta$.* Each $a \in \alpha$ is $a_n$ for some $n$, and $f_{2n+1}$ contains a pair $(a_n, c)$. If $(a, b)$ and $(a, b')$ are in $F$, they lie in one $f_k$, and $a = a$ gives $b = b'$ by the definition of a partial isomorphism. Put $h(a) = b$.

*$h$ is strictly monotone.* If $a < a'$, the pairs $(a, h(a))$ and $(a', h(a'))$ lie in one $f_k$, so $h(a) < h(a')$.

*$h$ is surjective.* Each $b \in \beta$ is $b_n$ for some $n$, and $f_{2n+2}$ contains a pair $(d, b_n)$. Then $h(d) = b_n$.

By the theorem on strictly monotone surjections of Section 2 of this chapter, a strictly monotone surjection from a linear order is an order isomorphism. So $h$ is an order isomorphism from $\alpha$ to $\beta$. $\square$

The steps back are necessary. Without them the construction gives a strictly monotone map, but its range can miss points. The theorem fails without each hypothesis, as the examples below show.

::: mathlib
`Order.iso_of_countable_dense` · `Mathlib.Order.CountableDenseLinearOrder`

The hypotheses are the classes `[Countable α]`, `[DenselyOrdered α]`, `[NoMinOrder α]`, `[NoMaxOrder α]` and `[Nonempty α]` for both types, and the conclusion is `Nonempty (α ≃o β)`. The finite partial isomorphisms are the type `Order.PartialIso α β`, and Lemma 2 is `Order.PartialIso.exists_across`, stated with `cmp`. The Lean proof does not alternate by hand: it takes a directed family of partial isomorphisms that meets each of the countably many conditions "defined at $a$" and "defined at $b$", which is the same argument in the language of order ideals.

<?decl Order.iso_of_countable_dense?>
:::

### Examples

**Example (An explicit isomorphism).** Let $\beta = \mathbb{Q} \cap (-1, 1)$. It is countable, nonempty, dense, and has no endpoints: for $y \in \beta$, the numbers $(y - 1)/2$ and $(y + 1)/2$ lie in $\beta$ below and above $y$. So the theorem gives $\mathbb{Q} \cong \beta$. Here a formula exists: $h(x) = x / (1 + |x|)$. It maps $\mathbb{Q}$ to $\beta$, since $|h(x)| = |x|/(1 + |x|) < 1$. Its inverse is $y \mapsto y / (1 - |y|)$, which maps $\beta$ to $\mathbb{Q}$. For $0 \le x < x'$, $h(x') - h(x) = (x' - x)/((1 + x)(1 + x')) > 0$, and $h$ is odd, so $h$ is strictly increasing.

**Example (The first steps for the dyadic rationals).** Let $\alpha = \mathbb{Q}$ and let $\beta = D$ be the dyadic rationals $k / 2^n$, which are countable, dense (the mean of two dyadic rationals is dyadic) and without endpoints. Fix lists that start $0, 1, 1/3, 2, \dots$ for $\mathbb{Q}$ and $0, 1/2, 1, 1/4, \dots$ for $D$. In each step, take the first element of the other list that fits in the gap. Step 1 sends $0$ to $0$. Step 2 must cover $0 \in D$, which is already covered. Step 3 sends $1$ to the first element of $D$ above $0$, which is $1/2$. Step 4 must cover $1/2$, already covered. Step 5 sends $1/3$, which lies between $0$ and $1$, to the first element of $D$ between $0$ and $1/2$, which is $1/4$. Step 6 must cover $1 \in D$, which lies above $1/2$, so it takes the first rational above $1$, which is $2$. After six steps the map is $0 \mapsto 0$, $1/3 \mapsto 1/4$, $1 \mapsto 1/2$, $2 \mapsto 1$. The theorem says that this process never gets stuck and covers both orders.

**Example (A hole does not matter).** The set $\mathbb{Q} \setminus \{0\}$ is countable and has no endpoints. It is dense: if $x < y$ are nonzero rationals, the interval between them contains infinitely many rationals, and at most one of them is $0$. So $\mathbb{Q} \setminus \{0\}$ is isomorphic to $\mathbb{Q}$, although the gap at $0$ looks like a cut. In $\mathbb{Q}$ such a cut exists too, at $\sqrt 2$.

**Counterexample (Each hypothesis is needed).** The order $\mathbb{Z}$ is countable without endpoints but not dense, and it is not isomorphic to $\mathbb{Q}$, since $0$ has a next element in $\mathbb{Z}$. The order $\mathbb{Q} \cap [0, 1)$ is countable and dense but has the least element $0$, and an isomorphism keeps least elements. The order $\mathbb{R}$ is dense without endpoints but not countable, so no bijection with $\mathbb{Q}$ exists. Each of these orders differs from $\mathbb{Q}$ in exactly one hypothesis.

### The library around it

The module `Mathlib.Order.CountableDenseLinearOrder` also proves `Order.embedding_from_countable_to_dense`: each countable linear order embeds into each dense linear order with at least two elements. The proof uses only the steps forward, into an open interval of the target, which is dense without endpoints. Lemma 1 is `Order.exists_between_finsets`. The predicate for an order without endpoints is the pair of classes `NoMinOrder` and `NoMaxOrder` of `Mathlib.Order.Max`, and density is `DenselyOrdered`, with `exists_between` as its main lemma.

### Exercises

1. (A) Show that $\mathbb{Q} \cap (0, 1)$ and $\mathbb{Q} \cap (0, \infty)$ satisfy the hypotheses of the theorem, and give an explicit order isomorphism between them.
2. (A) Show that the dyadic rationals are dense in $\mathbb{R}$ and form a dense order without endpoints.
3. (B) Let $\alpha$ be a countable, dense linear order with a least and a greatest element, and at least two elements. Show that $\alpha$ is isomorphic to $\mathbb{Q} \cap [0, 1]$.
4. (B) Show that the lexicographic product $\mathbb{Q} \times \mathbb{Z}$ is not dense, and that $\mathbb{Z} \times \mathbb{Q}$ is isomorphic to $\mathbb{Q}$.
5. (B) Run the forward steps of the construction for $\alpha = \mathbb{Z}$ and $\beta = \mathbb{Q}$, and show that the result is a strictly monotone map that is not surjective. Explain why the steps back fail for $\mathbb{Z}$.
6. (C) Use the steps forward only to show that each countable linear order embeds into $\mathbb{Q}$.

### Notes and history

The theorem has the name of Cantor in the textbooks of set theory and model theory. The back-and-forth method is the standard proof, and the same method proves the uniqueness of other countable structures in model theory, for example the countable random graph.

### Reference

<?reference?>
