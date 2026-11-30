---
title: The steps of the regularity lemma
kind: theory
modules:
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
  - Mathlib.Combinatorics.SimpleGraph.Regularity.Increment
explains:
  E3: []
  E2: [SimpleGraph.nonuniformWitness, Finpartition.nonuniformWitnesses, SzemerediRegularity.stepBound, Finpartition.equitabilise, Finpartition.exists_equipartition_card_eq, SzemerediRegularity.chunk, SzemerediRegularity.edgeDensity_chunk_uniform, SzemerediRegularity.edgeDensity_chunk_not_uniform, SzemerediRegularity.increment, SzemerediRegularity.card_increment, SzemerediRegularity.energy_increment]
  E1: auto
lower:
  SimpleGraph.nonuniformWitness: "a choice of the subsets of SimpleGraph.not_isUniform_iff, a technical step of the proof of szemeredi_regularity"
  Finpartition.nonuniformWitnesses: "a technical step of the proof of szemeredi_regularity: the witnesses along which SzemerediRegularity.chunk cuts a part"
  SzemerediRegularity.stepBound: "a numerical function of the proof of szemeredi_regularity"
  Finpartition.equitabilise: "a tool of the proof of szemeredi_regularity"
  Finpartition.exists_equipartition_card_eq: "a corollary of Finpartition.equitabilise that gives the first partition of the induction in szemeredi_regularity"
  SzemerediRegularity.chunk: "a technical step of the proof of szemeredi_regularity: the refinement of one part that SzemerediRegularity.increment glues together"
  SzemerediRegularity.edgeDensity_chunk_uniform: "a technical step of the proof of SzemerediRegularity.energy_increment for the uniform pairs of parts"
  SzemerediRegularity.edgeDensity_chunk_not_uniform: "a technical step of the proof of SzemerediRegularity.energy_increment for the pairs of parts that are not uniform"
  SzemerediRegularity.increment: "the partition of one step of the proof of szemeredi_regularity, which Section 3 treats at E3"
  SzemerediRegularity.card_increment: "the API of the definition SzemerediRegularity.increment: it gives the number of its parts"
  SzemerediRegularity.energy_increment: "the main step of the proof of szemeredi_regularity, which the textbooks state only inside that proof"
families: []
requires: [V30.C01, V03.C03, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The steps of the regularity lemma

### Overview

Section 3 of this chapter states the regularity lemma of Szemerédi and outlines its proof. This section gives the steps of that proof in the form of Mathlib, with the constants of the library. The files of these steps call themselves internal to the proof.

The proof is an induction on a number called the energy of a partition. The energy is a mean square of edge densities, and it lies in $[0, 1]$. The induction step takes an equipartition $P$ of the vertices that is not $\varepsilon$-uniform and makes a finer equipartition, the increment, with an energy that is larger by at least $\varepsilon^5/4$. The energy cannot pass $1$, so after at most $4/\varepsilon^5$ steps the partition is uniform.

The step has four parts. First, the proof picks witnesses for each pair of parts that is not uniform. Second, it cuts each part $U$ along its witnesses. Third, it regroups the pieces into parts of almost equal size, the chunk of $U$. Fourth, the chunks of all parts form the increment, and two density estimates for chunks give the increase of the energy.

In this section, $G$ is a graph on a finite vertex set $V$ with $n$ vertices, and $d(X, Y)$ is the edge density of Section 3. A partition $P$ has $k$ parts. It is an equipartition when the sizes of two parts differ by at most $1$, so each part has $\lfloor n/k \rfloor$ or $\lfloor n/k \rfloor + 1$ elements.

### Definitions

**Definition (Witnesses of non-uniformity).** Let $\varepsilon > 0$ and let $(U, W)$ be a pair of finite sets of vertices that is not $\varepsilon$-uniform. A pair of witnesses is a pair $(X, Y)$ with $X \subseteq U$, $Y \subseteq W$, $|X| \ge \varepsilon |U|$, $|Y| \ge \varepsilon |W|$ and $|d(X, Y) - d(U, W)| \ge \varepsilon$. For a uniform pair, the witness of $U$ is $U$ itself.

The negation of the definition of a uniform pair gives such a pair $(X, Y)$. The proof needs one fixed choice for each pair of parts. The choice for $(U, W)$ and the choice for $(W, U)$ must fit together, so that $X$ is the witness of $U$ against $W$ and $Y$ is the witness of $W$ against $U$.

::: mathlib
`SimpleGraph.nonuniformWitness` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform`

`G.nonuniformWitness ε s t` is a subset of `s`, and `G.nonuniformWitness ε t s` is a subset of `t`. A well order on `Finset α` decides which of the two ordered pairs makes the choice, so the two witnesses come from one pair that `SimpleGraph.nonuniformWitnesses` gives. The properties are `SimpleGraph.nonuniformWitness_subset`, `SimpleGraph.le_card_nonuniformWitness` and `SimpleGraph.nonuniformWitness_spec`, which needs `s ≠ t`.

<?decl SimpleGraph.nonuniformWitness?>
:::

**Definition (The witnesses of a part).** Let $P$ be a partition and $U$ a part of $P$. The witnesses of $U$ are the sets $X_W$, one for each part $W \neq U$ such that $(U, W)$ is not $\varepsilon$-uniform, where $X_W \subseteq U$ is the witness of $U$ against $W$.

There are at most $k - 1$ witnesses of $U$. The proof cuts $U$ into the atoms of this family: two vertices of $U$ are in the same atom when they lie in the same witnesses. So $U$ has at most $2^{k-1}$ atoms.

::: mathlib
`Finpartition.nonuniformWitnesses` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform`

`P.nonuniformWitnesses G ε s` is the image of the parts `t ≠ s` with `¬G.IsUniform ε s t` under `G.nonuniformWitness ε s`. Its size is bounded by `Finpartition.card_nonuniformWitnesses_le`, and `Finpartition.nonuniformWitness_mem_nonuniformWitnesses` gives the membership. The atoms are `Finpartition.atomise`, with at most $2^{|F|}$ parts by `Finpartition.card_atomise_le`.

<?decl Finpartition.nonuniformWitnesses?>
:::

**Definition (Equitabilisation).** Let $s$ be a finite set with a partition $P$, and let $a, b, m$ be natural numbers with $a m + b(m + 1) = |s|$. An equitabilisation of $P$ is a partition $Q$ of $s$ with these properties: each part of $Q$ has $m$ or $m + 1$ elements, exactly $b$ parts have $m + 1$ elements, and each part $x$ of $P$ is the union of the parts of $Q$ inside $x$ and of at most $m$ other elements.

So $Q$ is an equipartition that almost refines $P$. When $m \neq 0$, $Q$ has exactly $a$ parts of size $m$ and $a + b$ parts in total.

::: mathlib
`Finpartition.equitabilise` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise`

`P.equitabilise h` takes the proof `h : a * m + b * (m + 1) = #s`, and it is a choice from the existence lemma `Finpartition.equitabilise_aux`. The properties are `Finpartition.card_eq_of_mem_parts_equitabilise`, `Finpartition.equitabilise_isEquipartition`, `Finpartition.card_filter_equitabilise_big`, `Finpartition.card_parts_equitabilise` (with `m ≠ 0`) and `Finpartition.card_parts_equitabilise_subset_le` for the at most $m$ other elements.

<?decl Finpartition.equitabilise?>
:::

**Definition (Step bound).** The step bound is the function $k \mapsto k \cdot 4^k$ on the natural numbers.

One step of the induction turns an equipartition with $k$ parts into one with $k \cdot 4^k$ parts. The final bound of the regularity lemma is an iterate of this function, so it is a tower of exponentials.

::: mathlib
`SzemerediRegularity.stepBound` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Bound`

`SzemerediRegularity.stepBound n` is `n * 4 ^ n`, and `SzemerediRegularity.coe_stepBound` casts it to a semiring. It is monotone (`SzemerediRegularity.stepBound_mono`) and at least the identity (`SzemerediRegularity.le_stepBound`). The same file defines the start size `SzemerediRegularity.initialBound` and the final bound `SzemerediRegularity.bound`.

<?decl SzemerediRegularity.stepBound?>
:::

**Definition (Chunk).** Let $P$ be an equipartition of $V$ with $k$ parts, and put $m = \lfloor n / (k 4^k) \rfloor$. Let $U$ be a part of $P$. The chunk of $U$ is the equitabilisation of the atoms of the witnesses of $U$ into $4^k$ parts of size $m$ or $m + 1$.

The sizes fit. Put $c = \lfloor n/k \rfloor - m 4^k$. Since $n < (m + 1) k 4^k$, the number $c$ is at most $4^k - 1$. A part $U$ has $m 4^k + c$ or $m 4^k + c + 1$ elements. In the first case $U$ is the sum of $4^k - c$ parts of size $m$ and $c$ parts of size $m + 1$. In the second case $c + 1 \le 4^k$ parts have size $m + 1$.

::: mathlib
`SzemerediRegularity.chunk` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk`

`SzemerediRegularity.chunk hP G ε hU` is a `Finpartition U`, for an equipartition `P` of `univ` and `hU : U ∈ P.parts`. The two cases of the size are the arithmetic lemmas `SzemerediRegularity.card_aux₁` and `SzemerediRegularity.card_aux₂`, and `SzemerediRegularity.card_chunk` gives the $4^k$ parts when $m \neq 0$. The parts of the chunk inside a witness form `SzemerediRegularity.star`.

<?decl SzemerediRegularity.chunk?>
:::

**Definition (Increment).** Let $P$ be an equipartition of $V$. The increment of $P$ is the partition of $V$ whose parts are the parts of the chunks of all parts of $P$.

The increment refines $P$, and it is again an equipartition: all its parts have $m$ or $m + 1$ elements. This is the partition of the next step of the induction.

::: mathlib
`SzemerediRegularity.increment` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Increment`

`SzemerediRegularity.increment hP G ε` is the bind of `P` with the chunks, by `Finpartition.bind`. The lemma `SzemerediRegularity.increment_isEquipartition` states that it is an equipartition.

<?decl SzemerediRegularity.increment?>
:::

### Theorems and proofs

In this part, the energy of a partition $P$ with $k$ parts is
$$E(P) = \frac{1}{k^2} \sum_{U \neq W} d(U, W)^2,$$
where the sum is over the ordered pairs of distinct parts. It lies in $[0, 1]$, by `Finpartition.energy_nonneg` and `Finpartition.energy_le_one`. Mathlib calls it `Finpartition.energy`.

**Lemma.** Let $s$ be a finite set with a partition $P$, and let $a m + b(m + 1) = |s|$. Then an equitabilisation of $P$ exists.

*Proof idea.* Use strong induction on $|s|$. If $s$ is empty, the empty partition works. Otherwise choose the size $c = m + 1$ if $b > 0$, and $c = m$ if $b = 0$. If a part $x$ of $P$ has more than $m$ elements, cut from $x$ a subset $y$ with $c$ elements. If no part has more than $m$ elements, let $y$ be any subset of $s$ with $c$ elements. Apply the induction to $s \setminus y$, with the partition that $P$ gives on it and with $b - 1$ or $a - 1$ in place of $b$ or $a$, and add $y$ as a new part. In the second case each part of $P$ has at most $m$ elements, so the condition on the other elements holds for it in any case. $\square$

**Proposition.** Let $s$ be a finite set and $1 \le N \le |s|$. Then $s$ has an equipartition with exactly $N$ parts.

*Proof.* Divide with remainder: $|s| = qN + r$ with $0 \le r < N$. Then $q \ge 1$, because $N \le |s|$. The numbers satisfy $(N - r) q + r (q + 1) = |s|$. Apply the lemma with $m = q$, $a = N - r$ and $b = r$ to any partition of $s$. The result is an equipartition with $a + b = N$ parts, since $m \neq 0$. $\square$

::: mathlib
`Finpartition.exists_equipartition_card_eq` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise`

`Finpartition.exists_equipartition_card_eq s hn hs` gives `∃ P : Finpartition s, P.IsEquipartition ∧ #P.parts = n` from `n ≠ 0` and `n ≤ #s`. The proof of `szemeredi_regularity` uses it to make the first partition, with `SzemerediRegularity.initialBound` parts.

<?decl Finpartition.exists_equipartition_card_eq?>
:::

From now on, $P$ is an equipartition of $V$ with $k$ parts, and $m = \lfloor n/(k 4^k) \rfloor$. The two conditions
$$k \cdot 16^k \le n \qquad \text{and} \qquad 100 \le 4^k \varepsilon^5$$
appear in all the lemmas below. The first gives $m \ge 4^k \ge 1$, and the two together give $m \ge 100/\varepsilon^5$. So the parts of the chunks are large.

**Proposition.** Let $k \cdot 16^k \le n$, and let $P$ be not $\varepsilon$-uniform. Then the increment of $P$ has exactly $k \cdot 4^k$ parts.

*Proof.* Since $m \ge 1$, each chunk has exactly $4^k$ parts, by the count of parts of an equitabilisation. The increment has the parts of the $k$ chunks, and the chunks of different parts are disjoint. So it has $k \cdot 4^k$ parts. The hypothesis that $P$ is not uniform gives a pair of parts, so $k \ge 1$. $\square$

::: mathlib
`SzemerediRegularity.card_increment` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Increment`

The statement is `#(increment hP G ε).parts = stepBound #P.parts`, from `#P.parts * 16 ^ #P.parts ≤ card α` and `¬P.IsUniform G ε`.

<?decl SzemerediRegularity.card_increment?>
:::

**Lemma.** Let $k \cdot 16^k \le n$ and $100 \le 4^k \varepsilon^5$. Let $U$ and $W$ be parts of $P$. Then
$$d(U, W)^2 - \frac{\varepsilon^5}{25} \le \frac{1}{16^k} \sum_{A, B} d(A, B)^2,$$
where $A$ runs over the parts of the chunk of $U$ and $B$ over the parts of the chunk of $W$.

*Proof idea.* There are $16^k$ pairs $(A, B)$. By the inequality of Cauchy and Schwarz, the mean of the $d(A, B)^2$ is at least the square of the mean of the $d(A, B)$. The chunks are partitions of $U$ and $W$, so the numbers of edges $e(A, B)$ add up to $e(U, W)$. Each part has $m$ or $m + 1$ elements, and $U$ and $W$ have about $4^k m$ elements. A comparison of the denominators gives that the mean of the $d(A, B)$ is at least $(1 - 2/m)\, d(U, W)$. Its square is at least $d(U, W)^2 - 4/m$, since $d(U, W) \le 1$. Finally $4/m \le \varepsilon^5/25$, because $m \ge 100/\varepsilon^5$. $\square$

::: mathlib
`SzemerediRegularity.edgeDensity_chunk_uniform` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk`

The sum is over `(chunk hP G ε hU).parts.product (chunk hP G ε hV).parts`, and the densities are cast to `ℝ`. The lemma holds for all pairs of parts, also for $U = W$. Its name refers to its use for the uniform pairs.

<?decl SzemerediRegularity.edgeDensity_chunk_uniform?>
:::

**Lemma.** Let $k \cdot 16^k \le n$, $100 \le 4^k \varepsilon^5$ and $\varepsilon \le 1$. Let $U \neq W$ be parts of $P$ such that $(U, W)$ is not $\varepsilon$-uniform. Then
$$d(U, W)^2 - \frac{\varepsilon^5}{25} + \frac{\varepsilon^4}{3} \le \frac{1}{16^k} \sum_{A, B} d(A, B)^2.$$

*Proof idea.* Let $(X, Y)$ be the witnesses of the pair. The set $X$ is a union of atoms of $U$, and the chunk cuts each atom into its parts and at most $m$ other elements. There are at most $2^{k-1}$ atoms, so the parts of the chunk inside $X$ cover $X$ up to at most $2^{k-1} m$ elements. This is small against $|X| \ge \varepsilon |U|$, which is about $\varepsilon 4^k m$. The same holds for $Y$. So the pairs $(A, B)$ with $A \subseteq X$ and $B \subseteq Y$ are a fraction of about $\varepsilon^2$ of all pairs, and the mean of their densities is close to $d(X, Y)$, at distance about $\varepsilon$ from $d(U, W)$. The form of the inequality of Cauchy and Schwarz with a defect term then gives the extra $\varepsilon^2 \cdot \varepsilon^2 = \varepsilon^4$, up to the factor $1/3$ that absorbs the errors. $\square$

::: mathlib
`SzemerediRegularity.edgeDensity_chunk_not_uniform` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk`

The hypotheses are `hUVne : U ≠ V` and `hUV : ¬G.IsUniform ε U V`, with `ε ≤ 1`. The proof works with the stars `SzemerediRegularity.star`, the parts of a chunk inside a witness.

<?decl SzemerediRegularity.edgeDensity_chunk_not_uniform?>
:::

**Proposition (Energy increment).** Let $P$ be an equipartition with $k \ge 7$ parts, with $k \cdot 16^k \le n$ and $100 \le 4^k \varepsilon^5$, and let $0 \le \varepsilon \le 1$. If $P$ is not $\varepsilon$-uniform, then the increment $P'$ of $P$ satisfies
$$E(P) + \frac{\varepsilon^5}{4} \le E(P').$$

*Proof.* By the proposition on the number of parts, $P'$ has $K = k \cdot 4^k$ parts. In the sum that defines $E(P')$, keep only the pairs $(A, B)$ with $A$ in the chunk of $U$ and $B$ in the chunk of $W$ for parts $U \neq W$ of $P$. The other terms are nonnegative. Since $K^2 = k^2 \cdot 16^k$, this gives
$$E(P') \ge \frac{1}{k^2} \sum_{U \neq W} \frac{1}{16^k} \sum_{A, B} d(A, B)^2.$$
Let $N$ be the number of ordered pairs $(U, W)$ of distinct parts that are not $\varepsilon$-uniform. Apply the first lemma to the uniform pairs and the second lemma to the other pairs:
$$E(P') \ge \frac{1}{k^2} \Big( \sum_{U \neq W} d(U, W)^2 - k(k - 1) \frac{\varepsilon^5}{25} + N \frac{\varepsilon^4}{3} \Big).$$
The partition $P$ is not $\varepsilon$-uniform, so $N > \varepsilon k (k - 1)$. Hence
$$E(P') \ge E(P) + \frac{k - 1}{k} \Big( \frac{\varepsilon^5}{3} - \frac{\varepsilon^5}{25} \Big) = E(P) + \frac{k - 1}{k} \cdot \frac{22}{75} \varepsilon^5.$$
Since $k \ge 7$, the factor is at least $\frac{6}{7} \cdot \frac{22}{75} = \frac{132}{525}$, and $\frac{132}{525} > \frac{1}{4}$ because $4 \cdot 132 = 528 > 525$. $\square$

::: mathlib
`SzemerediRegularity.energy_increment` · `Mathlib.Combinatorics.SimpleGraph.Regularity.Increment`

The statement is `↑(P.energy G) + ε ^ 5 / 4 ≤ (increment hP G ε).energy G`, with the hypotheses `7 ≤ #P.parts`, `100 ≤ 4 ^ #P.parts * ε ^ 5`, `#P.parts * 16 ^ #P.parts ≤ card α`, `¬P.IsUniform G ε`, `0 ≤ ε` and `ε ≤ 1`. The energy is rational and the bound is real, so the left side has a cast.

<?decl SzemerediRegularity.energy_increment?>
:::

The proof of `szemeredi_regularity` iterates this step. It starts from an equipartition with `SzemerediRegularity.initialBound` parts, which is at least $7$ and large enough for $100 \le 4^k \varepsilon^5$. The number of parts only grows, so the two conditions on $k$ stay true. Each step adds $\varepsilon^5/4$ to the energy, and the energy is at most $1$. So after at most $4/\varepsilon^5$ steps the partition is uniform, or the condition $k \cdot 16^k \le n$ fails. In the second case the partition into single vertices is uniform, and it has few parts because $n$ is small.

### Examples

**Example (An equitabilisation).** Let $s = \{1, \dots, 10\}$ and $P = \{\{1, \dots, 5\}, \{6, \dots, 10\}\}$. Take $m = 3$, $a = 2$ and $b = 1$, so $a m + b(m + 1) = 6 + 4 = 10$. The partition $Q = \{\{1, 2, 3, 4\}, \{6, 7, 8\}, \{5, 9, 10\}\}$ is an equitabilisation of $P$. It has one part of size $4$ and two parts of size $3$. The part $\{1, \dots, 5\}$ of $P$ is $\{1, 2, 3, 4\}$ and one other element. The part $\{6, \dots, 10\}$ is $\{6, 7, 8\}$ and two other elements. Both numbers are at most $m = 3$. No equipartition of $s$ into parts of size $3$ and $4$ refines $P$ exactly, since $5$ is not a sum of $3$s and $4$s.

**Example (An equipartition with a given number of parts).** Let $|s| = 10$ and $N = 4$. Then $10 = 2 \cdot 4 + 2$, so $q = 2$ and $r = 2$. The proposition gives $a = 2$ parts of size $2$ and $b = 2$ parts of size $3$, and indeed $2 \cdot 2 + 2 \cdot 3 = 10$. For $N = 11$ the proposition does not apply, and $s$ has no partition into $11$ non-empty parts.

**Example (Witnesses).** Let $U = \{1, 2, 3, 4\}$ and $W = \{5, 6, 7, 8\}$, with the four edges between $\{1, 2\}$ and $\{5, 6\}$ and no other edges between $U$ and $W$. Then $d(U, W) = 4/16 = 1/4$. Let $\varepsilon = 1/2$. The sets $X = \{1, 2\}$ and $Y = \{5, 6\}$ have $|X| = 2 = \varepsilon |U|$ and $|Y| = \varepsilon |W|$, and $d(X, Y) = 1$. Since $|1 - 1/4| = 3/4 \ge 1/2$, the pair is not $1/2$-uniform, and $(X, Y)$ is a pair of witnesses. The atoms of $U$ for the family $\{X\}$ are $\{1, 2\}$ and $\{3, 4\}$. The densities between atoms are $1, 0, 0, 0$, with mean square $1/4$, while $d(U, W)^2 = 1/16$. The cut along the witnesses raises the mean square density, which is the idea of the energy increment.

### The library around it

The definition of a uniform pair, the uniform partitions and the set `Finpartition.nonUniforms` of the pairs of parts that are not uniform are in Section 3. The energy and its bounds are in `Mathlib.Combinatorics.SimpleGraph.Regularity.Energy`. The general operations on partitions, `Finpartition.atomise` and `Finpartition.bind`, are in `Mathlib.Order.Partition.Finpartition`, and the equipartitions are `Finpartition.IsEquipartition`.

### Exercises

1. (A) Find an equitabilisation of $P = \{\{1, 2, 3, 4, 5, 6, 7\}, \{8\}\}$ with $m = 2$, $a = 1$ and $b = 2$. Check the condition on the other elements for both parts of $P$.
2. (A) Show that $c = \lfloor n/k \rfloor - m 4^k$ satisfies $c \le 4^k - 1$, where $m = \lfloor n/(k 4^k) \rfloor$.
3. (A) Show that $k \cdot 16^k \le n$ gives $m \ge 4^k$, and that with $100 \le 4^k \varepsilon^5$ it gives $m \ge 100/\varepsilon^5$.
4. (B) Show that the energy of a partition lies in $[0, 1]$, and that it is $1 - 1/k$ for the complete graph and any partition into $k$ parts.
5. (B) In the example with witnesses, compute the energy of $P = \{U, W\}$ and of the partition $\{\{1, 2\}, \{3, 4\}, \{5, 6\}, \{7, 8\}\}$ for the graph with only the four edges given.
6. (C) Prove the first lemma on chunks in the case where all parts of both chunks have exactly $m$ elements. Show that then the mean of the $d(A, B)$ is exactly $d(U, W)$.

### Notes and history

The regularity lemma carries the name of Szemerédi. The proof by the energy increment is the standard one, and the textbooks give it in the form of the outline in Section 3. The constants $\varepsilon^5/4$, $k \ge 7$ and $k \cdot 16^k \le n$ are the choices of the formal proof of Dillies and Mehta, which the module docstrings cite.

### Reference

<?reference?>
