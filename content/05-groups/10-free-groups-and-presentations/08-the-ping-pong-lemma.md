---
title: The ping-pong lemma
kind: theory
modules:
  - Mathlib.GroupTheory.CoprodI
explains:
  E3: [Monoid.CoprodI.lift_injective_of_ping_pong]
  E2: [Monoid.CoprodI.NeWord.singleton, Monoid.CoprodI.NeWord.append, Monoid.CoprodI.NeWord.head, Monoid.CoprodI.NeWord.inv, Monoid.CoprodI.Word.Pair.head, Monoid.CoprodI.Word.Pair.tail]
  E1: auto
lower:
  Monoid.CoprodI.NeWord.singleton: "a constructor of the type of nonempty reduced words, the base case of the induction in the ping-pong lemma"
  Monoid.CoprodI.NeWord.append: "a constructor of the type of nonempty reduced words, the step case of the induction in the ping-pong lemma"
  Monoid.CoprodI.NeWord.head: "the first letter of a nonempty reduced word, a projection defined by recursion"
  Monoid.CoprodI.NeWord.inv: "the reversed and inverted word, a recursive definition used once in the proof of the ping-pong lemma"
  Monoid.CoprodI.Word.Pair.head: "the field of a structure that holds the letter of one factor in front of a reduced word"
  Monoid.CoprodI.Word.Pair.tail: "the field of a structure that holds the reduced word behind the first letter"
families: []
requires: [V05.C01, V05.C02, V05.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The ping-pong lemma

### Overview

The free product $\coprod_i H_i$ of a family of groups has a simple universal property, and Section 1 shows that each element is the product of exactly one reduced word. But how can a student see that a given group contains a free product, or a free group? A family of homomorphisms $f_i : H_i \to G$ gives one homomorphism $\coprod_i H_i \to G$, and the question is whether it is injective.

The ping-pong lemma answers this question with an action. Let $G$ act on a set $\alpha$. Assume that each $H_i$ has a region $X_i \subseteq \alpha$, that the regions are nonempty and pairwise disjoint, and that each nontrivial element of $H_i$ sends each other region into $X_i$. Then a reduced word moves points from region to region like a ball between players, and the last region that it reaches is the region of its first letter. So a nonempty reduced word cannot act as the identity, and the homomorphism is injective. A small extra condition is necessary: the family has at least three members, or one of the groups has at least three elements.

The lemma is the standard tool to find free subgroups. It shows that two integer matrices of determinant $1$ generate a free group, and that two maps $z \mapsto -1/z$ and $z \mapsto 1 - 1/z$ on the irrational numbers generate a copy of $\mathbb{Z}/2 * \mathbb{Z}/3$.

The section uses the free product `Monoid.CoprodI` and its reduced words from Section 1, and the group actions of Chapter 6.

### Definitions

Fix a family of monoids $(M_i)_{i \in \iota}$. Section 1 defines a reduced word as a list of letters $\langle i_1, x_1 \rangle \cdots \langle i_n, x_n \rangle$ with $x_k \in M_{i_k}$, each $x_k \neq 1$, and $i_k \neq i_{k+1}$. The proof of the lemma needs two more forms of words.

**Definition (Nonempty reduced word with known ends).** For $i, j \in \iota$, the type `Monoid.CoprodI.NeWord M i j` holds the nonempty reduced words whose first letter is in $M_i$ and whose last letter is in $M_j$. It is an inductive type with two constructors:

1. `Monoid.CoprodI.NeWord.singleton`: a letter $x \in M_i$ with $x \neq 1$ gives a word from $i$ to $i$.
2. `Monoid.CoprodI.NeWord.append`: a word from $i$ to $j$ and a word from $k$ to $l$ with $j \neq k$ give a word from $i$ to $l$.

The condition $j \neq k$ keeps the word reduced at the joint. The indices in the type make it possible to prove a statement by induction on the word and to know at each step where the word starts and ends. The first letter is `Monoid.CoprodI.NeWord.head`, in $M_i$, and the last letter is `Monoid.CoprodI.NeWord.last`, in $M_j$. The product in the free product is `Monoid.CoprodI.NeWord.prod`.

**Definition (Inverse word).** When each $M_i$ is a group, the inverse of a word $w$ from $i$ to $j$ is the word from $j$ to $i$ with the letters of $w$ in the opposite order, each letter replaced by its inverse. This is `Monoid.CoprodI.NeWord.inv`. Its product is the inverse of the product of $w$ (`Monoid.CoprodI.NeWord.inv_prod`), and its first letter is the inverse of the last letter of $w$ (`Monoid.CoprodI.NeWord.inv_head`).

**Definition (Head and tail with respect to one factor).** For an index $i$, the structure `Monoid.CoprodI.Word.Pair M i` holds an element $h \in M_i$, the head, and a reduced word $t$, the tail, whose first letter is not in $M_i$. The fields are `Monoid.CoprodI.Word.Pair.head` and `Monoid.CoprodI.Word.Pair.tail`. The head may be $1$.

Each reduced word $w$ has exactly one such split: if the first letter of $w$ is in $M_i$, then the head is that letter and the tail is the rest; otherwise the head is $1$ and the tail is $w$. The equivalence `Monoid.CoprodI.Word.equivPair` gives this split. It is the tool that lets $M_i$ act on reduced words in Section 1: $m \in M_i$ multiplies the head by $m$, and a head equal to $1$ is then dropped. The normal form theorem of Section 1 depends on this action, and the ping-pong lemma depends on the normal form.

### Theorems and proofs

Fix a group $G$ that acts on a set $\alpha$, a family of groups $(H_i)_{i \in \iota}$ and homomorphisms $f_i : H_i \to G$. Let $\varphi : \coprod_i H_i \to G$ be the homomorphism with $\varphi \circ \mathrm{of}_i = f_i$. Fix subsets $X_i \subseteq \alpha$ with the ping-pong property (P):
$$f_i(h) \cdot X_j \subseteq X_i \quad \text{for all } i \neq j \text{ and all } h \in H_i \text{ with } h \neq 1.$$

For a word $w$, write $\varphi(w)$ for the image of its product.

**Lemma 1 (The ball lands in the first region).** Assume (P). Let $w$ be a nonempty reduced word from $i$ to $j$, and let $k \neq j$. Then $\varphi(w) \cdot X_k \subseteq X_i$.

*Proof.* Induction on $w$. If $w$ is the one letter $x \in H_i$ with $x \neq 1$, then $i = j$, so $k \neq i$, and (P) gives $f_i(x) \cdot X_k \subseteq X_i$. Let $w$ be the joint of a word $u$ from $i$ to $j'$ and a word $v$ from $k'$ to $j$, with $j' \neq k'$. Then $\varphi(w) = \varphi(u) \varphi(v)$. Since $k \neq j$, the induction hypothesis for $v$ gives $\varphi(v) \cdot X_k \subseteq X_{k'}$. Since $k' \neq j'$, the induction hypothesis for $u$ gives $\varphi(u) \cdot X_{k'} \subseteq X_i$. So $\varphi(w) \cdot X_k \subseteq \varphi(u) \cdot X_{k'} \subseteq X_i$. $\square$

**Lemma 2 (A third region).** Assume (P), and that the sets $X_i$ are nonempty and pairwise disjoint. Let $w$ be a nonempty reduced word from $i$ to $j$. If there is an index $k$ with $k \neq i$ and $k \neq j$, then $\varphi(w) \neq 1$.

*Proof.* Take $x \in X_k$. By Lemma 1, $\varphi(w) \cdot x \in X_i$. Since $k \neq i$, the sets $X_k$ and $X_i$ are disjoint, so $\varphi(w) \cdot x \neq x$. So $\varphi(w)$ is not the identity of $G$. $\square$

**Lemma 3 (Conjugation to equal ends).** Assume (P), that the sets $X_i$ are nonempty and pairwise disjoint, and that $\iota$ has at least two elements. Let $w$ be a nonempty reduced word from $i$ to $j$ with $i \neq j$, and assume that $H_i$ has at least three elements. Then $\varphi(w) \neq 1$.

*Proof.* Let $a \in H_i$ be the first letter of $w$. Since $H_i$ has at least three elements, there is $h \in H_i$ with $h \neq 1$ and $h \neq a^{-1}$. Form the word $w'$ from $h w h^{-1}$: replace the first letter $a$ by $h a$, which is not $1$, and add the letter $h^{-1}$ at the end, which is reduced since $j \neq i$. So $w'$ is a nonempty reduced word from $i$ to $i$. Since $\iota$ has two elements, there is $k \neq i$, and Lemma 2 gives $\varphi(w') \neq 1$. But $\varphi(w') = f_i(h) \varphi(w) f_i(h)^{-1}$, so $\varphi(w) \neq 1$. $\square$

**Theorem 4 (Ping-pong lemma).** Let $G$ act on $\alpha$, let $f_i : H_i \to G$ be homomorphisms from groups, and let $X_i \subseteq \alpha$ be nonempty and pairwise disjoint sets with the property (P). Assume that $\iota$ has at least two elements, and that $\iota$ has at least three elements or some $H_i$ has at least three elements. Then $\varphi : \coprod_i H_i \to G$ is injective.

*Proof.* Let $g \in \coprod_i H_i$ with $\varphi(g) = 1$. By the normal form theorem of Section 1, $g$ is the product of a reduced word $w$. Assume that $w$ is not empty. Then $w$ is a word from $i$ to $j$ for some $i$ and $j$. Show that $\varphi(w) \neq 1$, by cases.

1. If $i = j$, then take $k \neq i$, which exists since $\iota$ has two elements. Lemma 2 applies.
2. If $i \neq j$ and $\iota$ has a third index $k \notin \{i, j\}$, then Lemma 2 applies.
3. If $i \neq j$ and $H_i$ has at least three elements, then Lemma 3 applies.
4. If $i \neq j$ and $H_j$ has at least three elements, then the inverse word $w^{-1}$ goes from $j$ to $i$, and Lemma 3 gives $\varphi(w^{-1}) \neq 1$. Since $\varphi(w^{-1}) = \varphi(w)^{-1}$, also $\varphi(w) \neq 1$.

If none of the cases holds, then $\iota = \{i, j\}$ and neither $H_i$ nor $H_j$ has three elements, against the hypothesis. Each case contradicts $\varphi(w) = 1$, so $w$ is empty and $g = 1$. A homomorphism of groups with trivial kernel is injective. $\square$

::: mathlib
`Monoid.CoprodI.lift_injective_of_ping_pong` · `Mathlib.GroupTheory.CoprodI`

For `f : (i : ι) → H i →* G`, the hypothesis `3 ≤ Cardinal.mk ι ∨ ∃ i, 3 ≤ Cardinal.mk (H i)`, a `MulAction G α`, and `X : ι → Set α` with `∀ i, (X i).Nonempty`, `Pairwise (Disjoint on X)` and the property (P), and with `[Nontrivial ι]`, the lift `Monoid.CoprodI.lift f` is injective. The three lemmas above are `Monoid.CoprodI.lift_word_ping_pong`, `Monoid.CoprodI.lift_word_prod_nontrivial_of_other_i` and `Monoid.CoprodI.lift_word_prod_nontrivial_of_head_card`, and the last step is `Monoid.CoprodI.empty_of_word_prod_eq_one`.

<?decl Monoid.CoprodI.lift_injective_of_ping_pong?>
:::

**Corollary 5 (Ping-pong for free groups).** Let $G$ act on $\alpha$, and let $(a_i)_{i \in \iota}$ be elements of $G$ with $\iota$ of at least two elements. Let $X_i$ and $Y_i$ be subsets of $\alpha$, with each $X_i$ nonempty, and all the sets $X_i$ and $Y_j$ pairwise disjoint. If $a_i \cdot (\alpha \setminus Y_i) \subseteq X_i$ and $a_i^{-1} \cdot (\alpha \setminus X_i) \subseteq Y_i$ for each $i$, then the elements $a_i$ generate a free group with basis $(a_i)$.

*Proof idea.* Take $H_i = \mathbb{Z}$ with $f_i(n) = a_i^n$ and the region $X_i \cup Y_i$. For $n > 0$, induction on $n$ gives $a_i^n \cdot (\alpha \setminus Y_i) \subseteq X_i$, and for $n < 0$ the same argument gives $a_i^n \cdot (\alpha \setminus X_i) \subseteq Y_i$, so (P) holds. Each $H_i$ is infinite, so Theorem 4 applies, and `freeGroupEquivCoprodI` identifies the free group on $\iota$ with the free product of copies of the free group on one generator, which is $\mathbb{Z}$ by `FreeGroup.freeGroupUnitEquivInt`. $\square$

This is `FreeGroup.injective_lift_of_ping_pong`.

### Examples

**Example 1 (A free subgroup of integer matrices).** Let $a = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ and $b = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ act on $\mathbb{R}^2$. Let $X_1 = \{(x, y) : \lvert x \rvert > \lvert y \rvert\}$ and $X_2 = \{(x, y) : \lvert x \rvert < \lvert y \rvert\}$. These sets are nonempty and disjoint. For $n \neq 0$, the matrix $a^n$ sends $(x, y)$ to $(x + 2 n y, y)$. If $\lvert x \rvert < \lvert y \rvert$, then $\lvert x + 2 n y \rvert \ge 2 \lvert y \rvert - \lvert x \rvert > \lvert y \rvert$, so $a^n \cdot X_2 \subseteq X_1$. In the same way $b^n \cdot X_1 \subseteq X_2$. Take $H_1 = H_2 = \mathbb{Z}$, with $f_1(n) = a^n$ and $f_2(n) = b^n$. The groups are infinite, so Theorem 4 says that $\mathbb{Z} * \mathbb{Z}$ maps injectively onto the group that $a$ and $b$ generate. So $a$ and $b$ generate a free group of rank $2$.

**Example 2 (A free product of a group of order $2$ and a group of order $3$).** Let $\alpha$ be the set of irrational real numbers, and let $s(z) = -1/z$ and $u(z) = 1 - 1/z$. Both maps send irrational numbers to irrational numbers, and they are bijections of $\alpha$: $s^2 = 1$, and a short computation gives $u^2(z) = -1/(z - 1)$ and $u^3 = 1$. Let $X_1$ be the negative irrational numbers and $X_2$ the positive ones. If $z > 0$, then $s(z) < 0$, so $s \cdot X_2 \subseteq X_1$. If $z < 0$, then $u(z) = 1 + 1/\lvert z \rvert > 0$ and $u^2(z) = 1/(1 - z) > 0$, so $u \cdot X_1 \subseteq X_2$ and $u^2 \cdot X_1 \subseteq X_2$. Take $H_1 = \mathbb{Z}/2$ and $H_2 = \mathbb{Z}/3$, acting by $s$ and $u$. The group $H_2$ has three elements, so Theorem 4 applies: the permutations $s$ and $u$ generate a copy of $\mathbb{Z}/2 * \mathbb{Z}/3$.

**Example 3 (The extra hypothesis is necessary).** Let $\alpha = \{p, q\}$, let $G = \mathbb{Z}/2$ act on $\alpha$ by the swap $\sigma$, and let $H_1 = H_2 = \mathbb{Z}/2$ with both maps $f_i$ sending the generator to $\sigma$. Take $X_1 = \{p\}$ and $X_2 = \{q\}$. Then $\sigma \cdot X_2 = X_1$ and $\sigma \cdot X_1 = X_2$, so (P) holds, and the sets are nonempty and disjoint. But $\mathbb{Z}/2 * \mathbb{Z}/2$ is infinite and $G$ is finite, so $\varphi$ is not injective: the word $\langle 1, \sigma \rangle \langle 2, \sigma \rangle$ maps to $\sigma^2 = 1$. This word goes from $1$ to $2$, there is no third index, and no group has three elements. This is the only case of the proof that fails.

**Example 4 (Words with known ends).** In $\mathbb{Z}/2 * \mathbb{Z}/3$, write $s$ and $u$ for the generators. The word $s u s u^2$ is a word from $1$ to $2$. As a term of `Monoid.CoprodI.NeWord`, it is the joint of `Monoid.CoprodI.NeWord.singleton` terms for $s$, $u$, $s$ and $u^2$. Its head is $s$, its last letter is $u^2$, and its inverse word is $u s u^2 s$, a word from $2$ to $1$. With respect to the index $2$, its split as a `Monoid.CoprodI.Word.Pair` has head $1$ and tail $s u s u^2$. With respect to the index $1$, the head is $s$ and the tail is $u s u^2$.

### The library around it

- `Monoid.CoprodI.NeWord.singleton`: the word of one letter $x \neq 1$ of $M_i$, a word from $i$ to $i$.
- `Monoid.CoprodI.NeWord.append`: the joint of a word from $i$ to $j$ and a word from $k$ to $l$ when $j \neq k$.
- `Monoid.CoprodI.NeWord.head`: the first letter of a nonempty reduced word, in $M_i$.
- `Monoid.CoprodI.NeWord.inv`: the inverse word in a free product of groups, from $j$ to $i$.
- `Monoid.CoprodI.Word.Pair.head`: the letter of $M_i$ in front of a reduced word, possibly $1$.
- `Monoid.CoprodI.Word.Pair.tail`: the reduced word behind the head, whose first letter is not in $M_i$.

Other lemmas on these words are `Monoid.CoprodI.NeWord.append_head`, `Monoid.CoprodI.NeWord.inv_prod`, `Monoid.CoprodI.NeWord.inv_head` and `Monoid.CoprodI.NeWord.of_word`, which says that each nonempty reduced word is a term of `Monoid.CoprodI.NeWord M i j` for some $i$ and $j$. The case $i = j$ of the proof is `Monoid.CoprodI.lift_word_prod_nontrivial_of_head_eq_last`, and `Monoid.CoprodI.lift_word_prod_nontrivial_of_not_empty` collects the cases. Section 1 of this chapter describes the rest of the API of `Monoid.CoprodI`.

### Exercises

1. (A) Check that the matrices $a^n$ and $b^n$ of Example 1 satisfy (P) for $n = -1$ and $n = 3$ on the points $(1, 2)$ and $(2, 1)$.
2. (A) In Example 2, compute $u^2(z)$ and $u^3(z)$, and check that $s$ and $u$ send irrational numbers to irrational numbers.
3. (A) Write the word $u^2 s u s$ of $\mathbb{Z}/2 * \mathbb{Z}/3$ with the constructors of `Monoid.CoprodI.NeWord`, and give its head, its last letter and its inverse word.
4. (B) Show that the matrices $\begin{pmatrix} 1 & 3 \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 3 & 1 \end{pmatrix}$ generate a free group of rank $2$.
5. (B) Show that in Example 3 the kernel of $\varphi$ has index $2$ in $\mathbb{Z}/2 * \mathbb{Z}/2$.
6. (B) Prove Corollary 5 in full from Theorem 4.
7. (C) Let $G$ be the group of all permutations of $\mathbb{Z}$. Find two elements of $G$ that generate a free group of rank $2$, with the regions of the ping-pong lemma.

### Notes and history

The lemma is also called the table-tennis lemma. It is the main step of the proof of the Tits alternative: a finitely generated linear group over a field either contains a free group of rank $2$ or has a solvable subgroup of finite index. The form for free products shows that the modular group is $\mathbb{Z}/2 * \mathbb{Z}/3$, with the action of Example 2.

### Reference

<?reference?>
