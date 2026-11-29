---
title: Partition regularity of finite sums and finite products
kind: theory
modules:
  - Mathlib.Combinatorics.Hindman
explains:
  E3: [Hindman.FS_partition_regular, Hindman.FP_partition_regular]
  E2: []
  E1: auto
families: []
requires: [V03.C03, V05.C01, V13.C02, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Partition regularity of finite sums and finite products

### Overview

The theorem of Hindman in Section 2 says that each finite colouring of a semigroup $M$ has a colour class that contains a set $FS(a)$ of finite sums. This section proves a stronger form. Start with a set $FS(a)$, and colour only its elements with finitely many colours. Then some colour class still contains a set $FS(b)$. In the language of Ramsey theory, the family of the sets that contain some $FS(a)$ is *partition regular*: if a member of the family is split into finitely many parts, one part is again a member.

The theorem of Hindman is the special case $FS(a) = M$, which happens for the positive integers with $a_n = 2^n$. The stronger form gives more: it applies inside a thin set such as the sums of distinct powers of $10$, and it can be applied again to the set $FS(b)$ that it returns.

The proof has the same shape as in Section 2. The new step is an idempotent ultrafilter that contains the given set $FS(a)$. It comes from the lemma of Ellis and Numakura, applied to a closed subsemigroup of the space $\beta M$ of ultrafilters instead of all of $\beta M$. The same proof works for products, and it gives the form for finite products in a semigroup written multiplicatively.

### Definitions

Let $(M, +)$ be a semigroup, and let $a = (a_0, a_1, \dots)$ be a sequence in $M$. The set $FS(a)$ of finite sums is defined in Section 2: its elements are the sums $a_{n_1} + \dots + a_{n_k}$ with $k \ge 1$ and $n_1 < \dots < n_k$. For $n \ge 0$ write $a_{\ge n}$ for the shifted sequence $(a_n, a_{n+1}, \dots)$. This is `Stream'.drop n a` in Mathlib.

For a semigroup $(M, \cdot)$ written multiplicatively, the set $FP(a)$ of finite products is the set of the products $a_{n_1} a_{n_2} \cdots a_{n_k}$ with $k \ge 1$ and $n_1 < \dots < n_k$. In Mathlib it is `Hindman.FP`, and `Hindman.FS` is its additive form.

A family $\mathcal{F}$ of subsets of $M$ is *partition regular* when for each $A \in \mathcal{F}$ and each cover $A \subseteq C_1 \cup \dots \cup C_r$ by finitely many sets, some $C_i$ is in $\mathcal{F}$. Without loss of generality the $C_i$ can be taken inside $A$, so this is a statement about the colourings of $A$.

For $B \subseteq M$ and $m \in M$ write $B - m = \{m' \in M : m + m' \in B\}$, as in Section 2. For ultrafilters $U$ and $V$ on $M$, a set $B$ lies in $U + V$ exactly when $\{m : B - m \in V\} \in U$.

### Theorems and proofs

Two facts about the sets $FS(a)$ come first.

**Lemma (Tails and sums).** Let $a$ be a sequence in $M$.

1. $FS(a_{\ge n}) \subseteq FS(a)$ for each $n$.
2. For each $m \in FS(a)$ there is an $n$ with $m + m' \in FS(a)$ for each $m' \in FS(a_{\ge n})$.

*Proof.* (1) A sum $a_{j_1} + \dots + a_{j_k}$ with $n \le j_1 < \dots < j_k$ is a sum with increasing indices of terms of $a$.

(2) Write $m = a_{n_1} + \dots + a_{n_k}$ with $n_1 < \dots < n_k$, and put $n = n_k + 1$. An element $m'$ of $FS(a_{\ge n})$ is a sum $a_{j_1} + \dots + a_{j_l}$ with $n_k < j_1 < \dots < j_l$. Then $m + m' = a_{n_1} + \dots + a_{n_k} + a_{j_1} + \dots + a_{j_l}$, by associativity, and its indices increase. So $m + m' \in FS(a)$. $\square$

In Mathlib, the two parts are `Hindman.FS_iter_tail_sub_FS` and `Hindman.FS.add`.

**Theorem (An idempotent ultrafilter that contains $FS(a)$).** Let $a$ be a sequence in a semigroup $M$. There is an ultrafilter $U$ on $M$ with $U + U = U$ and $FS(a) \in U$.

*Proof.* The space $\beta M$ of ultrafilters on $M$ is compact and Hausdorff, and for each $B \subseteq M$ the set $O(B) = \{U \in \beta M : B \in U\}$ is open and closed (Volume 13, Chapter 5). Put $E_n = O(FS(a_{\ge n}))$ and $S = \bigcap_{n \ge 0} E_n$.

*$S$ is closed and nonempty.* Each $E_n$ is closed, so $S$ is closed. The principal ultrafilter at $a_n$ lies in $E_n$, since $a_n \in FS(a_{\ge n})$, so $E_n \neq \emptyset$. By part (1) of the lemma, applied to $a_{\ge n}$, the sets $E_n$ decrease. A decreasing sequence of nonempty closed sets in a compact space has a nonempty intersection, so $S \neq \emptyset$.

*$S$ is a subsemigroup.* Let $U, V \in S$ and $n \ge 0$. The claim is $FS(a_{\ge n}) \in U + V$, that is, the set $D = \{m : FS(a_{\ge n}) - m \in V\}$ lies in $U$. Let $m \in FS(a_{\ge n})$. Part (2) of the lemma, applied to the sequence $a_{\ge n}$, gives a $k$ with $m + m' \in FS(a_{\ge n})$ for each $m' \in FS(a_{\ge n + k})$. So $FS(a_{\ge n + k}) \subseteq FS(a_{\ge n}) - m$. The left set lies in $V$, since $V \in E_{n + k}$, so $FS(a_{\ge n}) - m \in V$, and $m \in D$. Thus $FS(a_{\ge n}) \subseteq D$, and $D \in U$ since $U \in E_n$.

*An idempotent in $S$.* With the topology of $\beta M$, the set $S$ is a closed subset of a compact Hausdorff space, so it is compact and Hausdorff. For $V \in S$ the map $U \mapsto U + V$ is continuous on $\beta M$ (Section 2), so also on $S$, and it maps $S$ into $S$. So $S$ is a nonempty compact Hausdorff semigroup with continuous right translations. The lemma of Ellis and Numakura in Section 2 gives $U \in S$ with $U + U = U$. Since $U \in E_0$, $FS(a) \in U$. $\square$

In Mathlib this is `Hindman.exists_idempotent_ultrafilter_le_FS`. Its proof applies `exists_idempotent_in_compact_subsemigroup`, the form of the lemma of Ellis and Numakura for a compact subsemigroup.

**Theorem (Partition regularity of finite sums).** Let $a$ be a sequence in a semigroup $M$, and let $C_1, \dots, C_r$ be finitely many subsets of $M$ with $FS(a) \subseteq C_1 \cup \dots \cup C_r$. Then there are an $i$ and a sequence $b$ with $FS(b) \subseteq C_i$.

::: mathlib
`Hindman.FS_partition_regular` · `Mathlib.Combinatorics.Hindman`

For `a : Stream' M`, a set `s : Set (Set M)` with `s.Finite`, and the hypothesis `∀ m, FS a m → m ∈ ⋃₀ s`, the statement `∃ c ∈ s, ∃ b, ∀ m, FS b m → m ∈ c`. The semigroup is an `AddSemigroup`, and no commutativity is needed. The finite union is `⋃₀ s` for a finite family `s`, not a list $C_1, \dots, C_r$.

<?decl Hindman.FS_partition_regular?>
:::

*Proof.* The previous theorem gives an idempotent ultrafilter $U$ with $FS(a) \in U$. Then $C_1 \cup \dots \cup C_r \in U$, since it contains $FS(a)$. An ultrafilter that contains a finite union of sets contains one of the sets: otherwise it contains each complement $M \setminus C_j$, and so their intersection, which is disjoint from the union. So $C_i \in U$ for some $i$. The theorem on sums inside a large set of Section 2 applies to $U$ and $C_i$, and gives a sequence $b$ with $FS(b) \subseteq C_i$. $\square$

The proof gives more. The ultrafilter $U$ contains $C_i \cap FS(a)$, so the sequence $b$ can be chosen with $FS(b) \subseteq C_i \cap FS(a)$. Thus the theorem can be applied again to $FS(b)$ and a new colouring.

**Theorem (Partition regularity of finite products).** Let $a$ be a sequence in a semigroup $(M, \cdot)$, and let $C_1, \dots, C_r$ be finitely many subsets of $M$ with $FP(a) \subseteq C_1 \cup \dots \cup C_r$. Then there are an $i$ and a sequence $b$ with $FP(b) \subseteq C_i$.

::: mathlib
`Hindman.FP_partition_regular` · `Mathlib.Combinatorics.Hindman`

The same statement as `Hindman.FS_partition_regular` for a `Semigroup` and `Hindman.FP`. In the source file the multiplicative form is the primary one, and `to_additive` produces the additive form.

<?decl Hindman.FP_partition_regular?>
:::

*Proof.* Write the proofs of the lemma, of the theorem on the idempotent ultrafilter and of the theorem on finite sums with $\cdot$ in place of $+$. No step uses commutativity, and each step uses only associativity. The product of ultrafilters is `Ultrafilter.mul`, the multiplicative form of the sum of Section 2, and the theorem on products inside a large set is `Hindman.exists_FP_of_large`. Its proof is the proof of Section 2 with the sets $B / m = \{m' : m m' \in B\}$ in place of $B - m$. $\square$

### Examples

**Example (The theorem of Hindman as a special case).** Let $M$ be the positive integers with addition, and let $a_n = 2^n$. Each positive integer has a binary expansion, which writes it as a sum of distinct powers of $2$, so $FS(a) = M$. For a colouring $M = C_1 \cup \dots \cup C_r$, the theorem on finite sums gives a colour class that contains some $FS(b)$. This is the theorem of Hindman for the positive integers.

**Example (A colouring by the $2$-adic valuation).** Let $M$ and $a$ be as in the previous example. For $m \in M$ let $v(m)$ be the exponent of the largest power of $2$ that divides $m$. Colour $m$ red when $v(m)$ is even and blue when it is odd. The theorem promises a monochromatic set $FS(b)$, and one can find it by hand. Take $b_i = 4^i$. A sum $4^{i_1} + \dots + 4^{i_k}$ with $i_1 < \dots < i_k$ is $4^{i_1}$ times an odd number, since $4^{i_j - i_1}$ is even for $j > 1$. So its valuation is $2 i_1$, which is even, and $FS(b)$ is red. Also $FS(b) \subseteq FS(a)$, as the remark after the theorem allows.

**Example (Finite products of primes).** Let $M$ be the positive integers with multiplication, and let $a_n = p_n$ be the $n$-th prime. Then $FP(a)$ is the set of the squarefree integers greater than $1$. Colour such an integer by the parity of its number of prime factors. The theorem on finite products promises a monochromatic $FP(b)$. Take $b_i = p_{2i} p_{2i+1}$. A product of distinct $b_i$ has an even number of prime factors, all distinct, so $FP(b)$ lies in one colour class and in $FP(a)$.

**Counterexample (Repeated terms are not allowed).** The sums in $FS(a)$ use each index at most once. With repetitions the statement fails. Colour a positive integer $m$ by the parity of $\lfloor \log_2 m \rfloor$. Then $m$ and $m + m = 2m$ have different colours, since $\lfloor \log_2 (2m) \rfloor = \lfloor \log_2 m \rfloor + 1$. So no colour class contains a sequence together with all the sums of its terms with repetition, not even the sum $b_0 + b_0$.

### The library around it

The file `Mathlib.Combinatorics.Hindman` defines `Hindman.FP` as an inductive predicate on `Stream' M`, with the three rules of Section 2. The lemmas `Hindman.FS.singleton` and `Hindman.FS.add_two` give the sums of one and of two terms, and `Hindman.FS.finsetSum` gives the sum over a nonempty finset of indices in a commutative monoid. The finite union property of ultrafilters is `Ultrafilter.finite_sUnion_mem_iff`.

The theorem `Hindman.exists_FS_of_finite_cover` of Section 2 is the case of `Hindman.FS_partition_regular` where the cover is a cover of all of $M$. In the file, it is proved from the idempotent of all of $\beta M$, without the closed subsemigroup $S$.

### Exercises

1. (A) Let $a_n = 10^n$ in the positive integers. Describe $FS(a)$, and show that the colouring by the last nonzero digit is constant on $FS(a)$.
2. (A) Show that $FS(b) \subseteq FS(a)$ when $b$ is a subsequence of $a$. Is the converse true?
3. (B) Colour the positive integers by the number of $1$ digits in the binary expansion, modulo $3$. Find an explicit sequence $b$ with $FS(b)$ in one colour.
4. (B) Use the theorem on finite products to show: for each finite colouring of the positive integers there is a sequence $b$ of integers greater than $1$ such that all the products of distinct terms of $b$ have the same colour.
5. (B) Let $M = \mathbb{Z}$ and let $a_n = (-1)^n 2^n$. Show that $FS(a)$ contains positive and negative integers. Use the theorem on finite sums to show that for each colouring of $\mathbb{Z} \setminus \{0\}$ with two colours there is $b$ with $FS(b)$ in one colour.
6. (C) Prove the theorem on finite sums twice in a row to show: for a colouring of $FS(a)$ with $r$ colours and a second colouring with $s$ colours, there is $b$ with $FS(b)$ monochromatic for both colourings. Then deduce the same result from the theorem with one colouring by $rs$ colours.

### Notes and history

The theorem of this section is the strong form of the theorem of Hindman, and it is the form stated in the book of Hindman and Strauss, *Algebra in the Stone-Čech Compactification*. The proof with idempotent ultrafilters is the proof of Galvin and Glazer, which this book follows also in Section 2. The family of the sets that contain some $FS(a)$ is a standard example of a partition regular family in Ramsey theory.

### Reference

<?reference?>
