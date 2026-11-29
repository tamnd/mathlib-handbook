---
title: The Nielsen-Schreier theorem
kind: theory
modules:
  - Mathlib.GroupTheory.FreeGroup.NielsenSchreier
explains:
  E3: [Subgroup.isFreeGroupOfIsFreeGroup]
  E1: auto
families: []
requires: [V01, V05.C01, V05.C02, V05.C03, V05.C04, V05.C05, V05.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Nielsen-Schreier theorem

### Overview

A subgroup of a free group is free. This is the theorem of Nielsen and Schreier. It is not obvious: the subgroup can need more generators than the group, and even infinitely many. The kernel of the map $F(a, b) \to \mathbb{Z}$ with $a \mapsto 1$ and $b \mapsto 0$ is free on the infinite set $\{a^n b a^{-n} : n \in \mathbb{Z}\}$.

This section gives the combinatorial proof with Schreier transversals. Choose a representative of each coset of the subgroup $H$ such that the representatives are closed under prefixes. Each pair of a representative and a generator gives an element of $H$, a Schreier generator. These elements generate $H$, by a telescoping product. The nontrivial ones form a free basis, because in a product of them the middle letter of each factor never cancels. The proof needs only the normal form of Section 6 of this chapter.

Mathlib proves the theorem in a different way, with groupoids in place of covering spaces. Section 3 of this chapter sketches that proof. In this section $S$ is a set, $F = F(S)$, and each element of $F$ is identified with its reduced word, by Theorem 2 (Normal form) of Section 6. The length $|w|$ of an element is the length of its reduced word. A prefix of a word $x_1 \cdots x_k$ is a word $x_1 \cdots x_j$ with $0 \le j \le k$.

### Definitions

**Definition (Free basis).** A subset $Y$ of a group $G$ is a free basis if the homomorphism $F(Y) \to G$ that extends the inclusion of $Y$ is an isomorphism. A group is free if it has a free basis.

By the universal property of Section 6, $Y$ is a free basis exactly when $Y$ generates $G$ and no nonempty reduced word in the letters $y^{\pm 1}$ with $y \in Y$ has the product $1$ in $G$. The library form is the class `IsFreeGroup`, which asks for a `FreeGroupBasis`, an isomorphism with `FreeGroup ι` for some type $\iota$. The group $F(S)$ is free with the basis $\mathrm{of}(S)$.

**Definition (Schreier transversal).** Let $H \le F$. A Schreier transversal of $H$ is a set $T \subseteq F$ that contains exactly one element of each right coset $H g$, and that contains each prefix of the reduced word of each of its elements. For $g \in F$, let $\bar g$ be the element of $T$ in $H g$.

The empty word is a prefix of each word, so $1 \in T$ and $\bar h = 1$ for $h \in H$. The first properties are these: $\overline{h g} = \bar g$ for $h \in H$, $\overline{\bar g x} = \overline{g x}$ for $x \in F$, and $g \bar g^{-1} \in H$.

**Definition (Schreier generators).** For $t \in T$ and $a \in S$, the Schreier generator is $\gamma(t, a) = t \, a \, (\overline{t a})^{-1}$. It lies in $H$, since $H t a = H \overline{t a}$.

### Theorems and proofs

**Lemma 1 (Schreier transversals exist).** Each subgroup $H \le F$ has a Schreier transversal.

*Proof.* For a coset $c$, let $\ell(c)$ be the least length of an element of $c$. Choose the representatives $t_c$ by induction on $\ell(c)$, with $|t_c| = \ell(c)$ and with the prefix property. For $\ell(c) = 0$, the coset is $H$ and $t_H = 1$. Let $\ell(c) = \ell \ge 1$, and choose $w \in c$ with $|w| = \ell$. Write $w = w' x$ with a last letter $x$. The coset $c' = H w'$ has $\ell(c') \le \ell - 1$. Also $\ell(c') \ge \ell - 1$: if $v \in c'$ had $|v| < \ell - 1$, then $v x \in c$ would have length less than $\ell$. So $\ell(c') = \ell - 1$, and $t_{c'}$ is already chosen with $|t_{c'}| = \ell - 1$. Put $t_c = t_{c'} x$. Then $t_c \in H w' x = c$. The word $t_{c'} x$ has $\ell$ letters, and its reduced length is at least $\ell(c) = \ell$, so it is reduced. Its prefixes are $t_c$ and the prefixes of $t_{c'}$, which lie in $T$ by induction. The choices use the axiom of choice when there are infinitely many cosets. $\square$

**Lemma 2 (The Schreier generators generate).** The elements $\gamma(t, a)$ with $t \in T$ and $a \in S$ generate $H$.

*Proof.* Let $h \in H$ with the reduced word $x_1 \cdots x_k$. Put $u_i = \overline{x_1 \cdots x_i}$, so $u_0 = 1$ and $u_k = \bar h = 1$. Then the product telescopes:
$$h = \prod_{i=1}^{k} u_{i-1} \, x_i \, u_i^{-1}.$$
Here $u_i = \overline{u_{i-1} x_i}$, by the first properties. If $x_i = a \in S$, the factor is $\gamma(u_{i-1}, a)$. If $x_i = a^{-1}$, put $v = u_i$. Then $\overline{v a} = \overline{u_{i-1} a^{-1} a} = u_{i-1}$, so the factor is $u_{i-1} a^{-1} v^{-1} = (v \, a \, u_{i-1}^{-1})^{-1} = \gamma(v, a)^{-1}$. $\square$

Let $Y$ be the set of pairs $(t, a)$ with $\gamma(t, a) \ne 1$. For $y = (t, a) \in Y$, write $\gamma_y^{+1} = t \, a \, u^{-1}$ and $\gamma_y^{-1} = u \, a^{-1} \, t^{-1}$, with $u = \overline{t a}$. Each of the two has the form $p \, x \, q^{-1}$ with $p, q \in T$, a letter $x$, and $q = \overline{p x}$.

**Lemma 3 (Shape of a Schreier generator).** Let $p \, x \, q^{-1}$ be $\gamma_y^{\pm 1}$ for some $y \in Y$. Then $p x \notin T$ and $q x^{-1} \notin T$. The last letter of $p$ is not $x^{-1}$, and the last letter of $q$ is not $x$. So the word $p \, x \, q^{-1}$ is reduced.

*Proof.* If $p x \in T$, then $p x = \overline{p x} = q$, and the element is $1$. If $q x^{-1} \in T$, then $q x^{-1} = \overline{q x^{-1}} = \overline{p x x^{-1}} = p$, since $\overline{q x^{-1}} = \overline{p x x^{-1}}$ by $H q = H p x$. Then $p x = q$ again, and the element is $1$. Both are false. If $p = p' x^{-1}$ as words, then $p' \in T$ by the prefix property, and $p x = p' \in T$, which is false. If $q = q' x$, then $q x^{-1} = q' \in T$, which is false. So no letter cancels at the two joins of $p \, x \, q^{-1}$, and the words $p$ and $q^{-1}$ are reduced. $\square$

**Lemma 4 (The middle letters survive).** Let $\gamma_{y_1}^{\varepsilon_1}, \dots, \gamma_{y_k}^{\varepsilon_k}$ with $k \ge 1$, $y_i \in Y$ and $\varepsilon_i = \pm 1$, such that no two neighbours are $\gamma_y^{\varepsilon}$ and $\gamma_y^{-\varepsilon}$ for the same $y$. Then the product of these elements is not $1$.

*Proof.* Write the $i$-th factor as $p_i \, x_i \, q_i^{-1}$. Let $w_i$ be the reduced word of $q_i^{-1} p_{i+1}$, for $i < k$. The product is the word
$$p_1 \, x_1 \, w_1 \, x_2 \, w_2 \cdots w_{k-1} \, x_k \, q_k^{-1}.$$
This word is reduced at each join. By Lemma 3, nothing cancels in $p_1 x_1$ and in $x_k q_k^{-1}$. Consider one pair of neighbours, with $q = q_i$, $x = x_i$, $p' = p_{i+1}$, $x' = x_{i+1}$ and $q' = q_{i+1}$. Let $s$ be the longest common prefix of $q$ and $p'$, with $q = s r$ and $p' = s r'$. Then $w_i = r^{-1} r'$, and this word is reduced, since $r$ and $r'$ do not start with the same letter. Three joins need a check.

The join of $x$ and $w_i$, when $w_i$ is not empty. If $r$ is not empty, the first letter of $w_i$ is $z^{-1}$, where $z$ is the last letter of $q$. By Lemma 3, $z \ne x$, so $x z^{-1}$ does not cancel. If $r$ is empty, the first letter of $w_i$ is the first letter $z'$ of $r'$, and $q z'$ is a prefix of $p'$, so $q z' \in T$. If $z' = x^{-1}$, then $q x^{-1} \in T$, which contradicts Lemma 3.

The join of $w_i$ and $x'$, when $w_i$ is not empty. If $r'$ is not empty, the last letter of $w_i$ is the last letter of $p'$, and by Lemma 3 it is not $x'^{-1}$. If $r'$ is empty, then $s = p'$, and the last letter of $w_i$ is $z^{-1}$, where $z$ is the first letter of $r$. The word $p' z$ is a prefix of $q$, so $p' z \in T$. If $x' = z$, then $p' x' \in T$, which contradicts Lemma 3.

The join of $x$ and $x'$, when $w_i$ is empty. Then $q = p'$, and $x x'$ cancels only if $x' = x^{-1}$. In that case $q' = \overline{p' x'} = \overline{q x^{-1}} = p$, so the second factor is $q \, x^{-1} \, p^{-1}$, the inverse of the first, and $y_{i+1} = y_i$ with $\varepsilon_{i+1} = -\varepsilon_i$. This is the excluded case.

So the whole word is reduced, and it contains the $k \ge 1$ letters $x_i$. By the normal form, the product is not $1$. $\square$

**Theorem (Nielsen and Schreier).** Each subgroup of a free group is free. More precisely, for a Schreier transversal $T$ of $H \le F(S)$, the nontrivial Schreier generators $\gamma(t, a)$ are distinct and form a free basis of $H$.

::: mathlib
`Subgroup.isFreeGroupOfIsFreeGroup` · `Mathlib.GroupTheory.FreeGroup.NielsenSchreier`

This is an instance: for `[IsFreeGroup G]` and each `H : Subgroup G`, it gives `IsFreeGroup ↥H`. The proof in Mathlib uses free groupoids and a spanning tree, and it does not name the basis. The groups live in one universe `Type u`.

<?decl Subgroup.isFreeGroupOfIsFreeGroup?>
:::

*Proof.* A free group is isomorphic to some $F(S)$, and an isomorphism carries subgroups and free bases, so let $G = F(S)$. Choose $T$ by Lemma 1. Let $\Phi : F(Y) \to H$ be the homomorphism with $\Phi(y) = \gamma_y$, from the universal property of Section 6. It is onto: by Lemma 2 the elements $\gamma(t, a)$ generate $H$, and the trivial ones do not change a product. It is injective: an element $z \ne 1$ of $F(Y)$ has a nonempty reduced word $y_1^{\varepsilon_1} \cdots y_k^{\varepsilon_k}$, in which no two neighbours are $y^{\varepsilon}$ and $y^{-\varepsilon}$. Then $\Phi(z) = \gamma_{y_1}^{\varepsilon_1} \cdots \gamma_{y_k}^{\varepsilon_k} \ne 1$, by Lemma 4. So $\Phi$ is an isomorphism. In particular $y \mapsto \gamma_y$ is injective on $Y$. $\square$

**Corollary (Schreier index formula).** Let $|S| = r$ be finite and let $[F(S) : H] = n$ be finite. Then $H$ is free with a basis of $n (r - 1) + 1$ elements.

*Proof.* There are $n r$ pairs $(t, a)$. It is sufficient to show that exactly $n - 1$ of them give $\gamma(t, a) = 1$. Now $\gamma(t, a) = 1$ exactly when $t a \in T$. This happens in two ways. Either the word $t a$ is reduced and lies in $T$; then it is an element $u = t a$ of $T$ whose last letter is $a$. Or $t$ ends with $a^{-1}$; then $u = t$ is an element of $T$ whose last letter is $a^{-1}$. Conversely, each $u \in T$ with $u \ne 1$ has a last letter, $a$ or $a^{-1}$, and comes from exactly one pair: $(u', a)$ with $u = u' a$ in the first case, or $(u, a)$ in the second case. So the trivial pairs correspond to the $n - 1$ elements $u \ne 1$ of $T$. $\square$

### Examples

**Example (A subgroup of index $2$).** Let $S = \{a, b\}$, and let $H$ be the kernel of the map $F(S) \to \mathbb{Z}/2$ with $a \mapsto 1$ and $b \mapsto 0$. The cosets are $H$ and $H a$, and $T = \{1, a\}$ is a Schreier transversal. The Schreier generators are $\gamma(1, a) = a \, \bar a^{-1} = 1$, $\gamma(1, b) = b$, $\gamma(a, a) = a^2$ and $\gamma(a, b) = a b a^{-1}$. So $H$ is free on $\{b, a^2, a b a^{-1}\}$. The formula gives $2 (2 - 1) + 1 = 3$.

**Example (A subgroup that is not finitely generated).** Let $H$ be the kernel of the map $F(a, b) \to \mathbb{Z}$ with $a \mapsto 1$ and $b \mapsto 0$. The cosets are $H a^n$ for $n \in \mathbb{Z}$, and $T = \{a^n : n \in \mathbb{Z}\}$ is a Schreier transversal: the prefixes of $a^n$ are the powers $a^m$ between $1$ and $a^n$. Then $\gamma(a^n, a) = a^n a a^{-n-1} = 1$ and $\gamma(a^n, b) = a^n b a^{-n}$. So $H$ is free on the infinite set $\{a^n b a^{-n} : n \in \mathbb{Z}\}$. A free group with an infinite basis $Y$ is not finitely generated: by the universal property it has infinitely many homomorphisms to $\mathbb{Z}/2$, one for each subset of $Y$, but a group generated by $k$ elements has at most $2^k$ of them. So a subgroup of a finitely generated group need not be finitely generated.

**Example (Subgroups of $\mathbb{Z}$).** Let $S = \{a\}$, so $F(S) \cong \mathbb{Z}$, and let $H = \langle a^n \rangle$ with $n \ge 1$. Then $T = \{1, a, \dots, a^{n-1}\}$. The generators $\gamma(a^i, a)$ with $i < n - 1$ are $1$, and $\gamma(a^{n-1}, a) = a^n$. So $H$ is free on $\{a^n\}$, which agrees with the formula $n \cdot 0 + 1 = 1$.

### The library around it

Section 3 of this chapter describes the library proof. The action of $G$ on $G/H$ gives the action groupoid, which is free by `IsFreeGroupoid.actionGroupoidIsFree`. A spanning tree of a connected free groupoid gives a free basis of its vertex group, by `IsFreeGroupoid.SpanningTree.endIsFree`. The spanning tree plays the part of the Schreier transversal: the path in the tree from the root to a coset is the representative of the coset, and the arrows outside the tree give the Schreier generators. The predicate `IsFreeGroup` and the structure `FreeGroupBasis` are in `Mathlib.GroupTheory.FreeGroup.IsFreeGroup`. The library does not state the index formula.

### Exercises

1. (A) Let $H$ be the kernel of the map $F(a, b) \to \mathbb{Z}/3$ with $a \mapsto 1$ and $b \mapsto 0$. Find a Schreier transversal and the free basis of $H$, and check the index formula.
2. (A) Show that $F(a, b)$ has no subgroup of index $2$ that is free of rank $2$.
3. (B) Show that two commuting elements of a free group lie in a cyclic subgroup. Use the theorem and the fact that $F(Y)$ is not commutative when $|Y| \ge 2$.
4. (B) Show that $F(a, b)$ contains a free subgroup of rank $m$ for each $m \ge 1$.
5. (C) Let $H$ be the commutator subgroup of $F(a, b)$, the kernel of the map to $\mathbb{Z}^2$. Show that $T = \{a^i b^j : i, j \in \mathbb{Z}\}$ is a Schreier transversal, and that $H$ is free on the elements $a^i b^j a b^{-j} a^{-i-1}$ with $j \ne 0$.

### Notes and history

Textbooks name the theorem after Nielsen and Schreier, and the transversals of Lemma 1 after Schreier. The proof by covering spaces is in textbooks of algebraic topology: a subgroup of the fundamental group of a graph is the fundamental group of a covering graph, and the fundamental group of a graph is free. The groupoid proof of Mathlib replaces the covering graph by the action groupoid.

### Reference

<?reference?>
