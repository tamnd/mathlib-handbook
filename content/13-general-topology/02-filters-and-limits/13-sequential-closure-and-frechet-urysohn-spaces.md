---
title: Sequential closure and Fréchet-Urysohn spaces
kind: theory
modules:
  - Mathlib.Topology.Sequences
  - Mathlib.Topology.Defs.Sequences
explains:
  E2: [seqClosure_subset_closure, IsClosed.isSeqClosed, IsSeqClosed.seqClosure_eq, seqClosure_eq_closure, FrechetUrysohnSpace.to_sequentialSpace, FrechetUrysohnSpace.of_seq_tendsto_imp_tendsto]
  E1: auto
lower:
  seqClosure_subset_closure: "the easy inclusion between the sequential closure and the closure; the class FrechetUrysohnSpace asks for the other inclusion"
  IsClosed.isSeqClosed: "part 1 of the theorem on sequential spaces of Section 3, the direction of isSeqClosed_iff_isClosed that holds in each space"
  IsSeqClosed.seqClosure_eq: "a restatement of the definition IsSeqClosed with the operator seqClosure, one direction of isSeqClosed_iff"
  seqClosure_eq_closure: "the definition of FrechetUrysohnSpace combined with seqClosure_subset_closure"
  FrechetUrysohnSpace.to_sequentialSpace: "part 2 of the theorem on sequential spaces of Section 3, stated as an instance"
  FrechetUrysohnSpace.of_seq_tendsto_imp_tendsto: "the converse of tendsto_nhds_iff_seq_tendsto, a criterion to build an instance of FrechetUrysohnSpace"
families: []
requires: [V04, V13.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Sequential closure and Fréchet-Urysohn spaces

### Overview

In a metric space, sequences describe the topology. A point is in the closure of a set if and only if it is a limit of a sequence in the set, and a map is continuous if and only if it keeps the limits of sequences. Section 3 of this chapter shows that these facts can fail in a general space. It defines the Fréchet-Urysohn spaces and the sequential spaces, in which sequences are enough, and it proves that each first countable space is a Fréchet-Urysohn space.

This section treats the operator behind these classes: the sequential closure. The sequential closure of a set $A$ is the set of the limits of the sequences in $A$. It lies between $A$ and the closure $\overline{A}$. A set is sequentially closed if it is equal to its sequential closure. A space is a Fréchet-Urysohn space if the sequential closure of each set is its closure.

The results fit together as follows. The first two propositions compare the sequential closure with the closure, in each space. The third proposition says that the sequential closure computes the closure in a Fréchet-Urysohn space, and the fourth one deduces that such a space is sequential. The last theorem gives a test for the Fréchet-Urysohn property by maps: the space is Fréchet-Urysohn if sequential continuity at a point implies continuity at the point. This is the converse of the sequential criterion for limits of Section 3.

### Definitions

**Definition (Sequential closure).** Let $X$ be a topological space and $A \subseteq X$. The sequential closure of $A$ is the set
$$\mathrm{scl}(A) = \{x \in X : \text{there is a sequence } (a_n) \text{ in } A \text{ with } a_n \to x\}.$$

Each point $a \in A$ is in $\mathrm{scl}(A)$, as the limit of the constant sequence. So $A \subseteq \mathrm{scl}(A)$. The set $A$ is sequentially closed in the sense of Section 3 if and only if $\mathrm{scl}(A) \subseteq A$. The operator $\mathrm{scl}$ need not be idempotent: in some sequential spaces, $\mathrm{scl}(\mathrm{scl}(A))$ is larger than $\mathrm{scl}(A)$. So $\mathrm{scl}$ is in general not the closure operator of a topology.

::: mathlib
`seqClosure` · `Mathlib.Topology.Defs.Sequences`

`seqClosure s` is the set of the points `a` for which some `x : ℕ → X` has `x n ∈ s` for each `n` and `Tendsto x atTop (𝓝 a)`. The inclusion $A \subseteq \mathrm{scl}(A)$ is `subset_seqClosure`.

<?decl seqClosure?>
:::

The class `FrechetUrysohnSpace` of Section 3 has one field, `FrechetUrysohnSpace.closure_subset_seqClosure`: the closure of each set is contained in its sequential closure. The class `SequentialSpace` has the field `SequentialSpace.isClosed_of_seq`: each sequentially closed set is closed.

### Theorems and proofs

#### The sequential closure and the closure

**Proposition.** Let $A \subseteq X$. Then $\mathrm{scl}(A) \subseteq \overline{A}$.

*Proof.* Let $a_n \in A$ with $a_n \to x$, and let $N$ be a neighbourhood of $x$. Then $a_n \in N$ for all large $n$, so $N$ meets $A$. Each neighbourhood of $x$ meets $A$, so $x \in \overline{A}$. $\square$

::: mathlib
`seqClosure_subset_closure` · `Mathlib.Topology.Sequences`

The proposition in each topological space. The proof applies `mem_closure_of_tendsto` to the sequence.

<?decl seqClosure_subset_closure?>
:::

**Proposition.** Each closed set $C \subseteq X$ is sequentially closed.

*Proof.* By the last proposition, $\mathrm{scl}(C) \subseteq \overline{C} = C$. $\square$

This is part 1 of the theorem on sequential spaces in Section 3, with a second proof.

::: mathlib
`IsClosed.isSeqClosed` · `Mathlib.Topology.Sequences`

From `IsClosed s`, the rule gives `IsSeqClosed s`. With `IsSeqClosed.isClosed` in a sequential space, it gives `isSeqClosed_iff_isClosed`.

<?decl IsClosed.isSeqClosed?>
:::

**Proposition.** Let $A \subseteq X$ be sequentially closed. Then $\mathrm{scl}(A) = A$. Conversely, a set equal to its sequential closure is sequentially closed.

*Proof.* The inclusion $A \subseteq \mathrm{scl}(A)$ holds for each set, by constant sequences. The inclusion $\mathrm{scl}(A) \subseteq A$ is the statement that $A$ is sequentially closed: each limit of a sequence in $A$ is in $A$. $\square$

::: mathlib
`IsSeqClosed.seqClosure_eq` · `Mathlib.Topology.Sequences`

From `IsSeqClosed s`, the rule gives `seqClosure s = s`. The converse is `isSeqClosed_of_seqClosure_eq`, and the equivalence is `isSeqClosed_iff`.

<?decl IsSeqClosed.seqClosure_eq?>
:::

#### Fréchet-Urysohn spaces

**Proposition.** Let $X$ be a Fréchet-Urysohn space. Then $\mathrm{scl}(A) = \overline{A}$ for each $A \subseteq X$. So a point is in $\overline{A}$ if and only if it is a limit of a sequence in $A$.

*Proof.* The definition of a Fréchet-Urysohn space gives $\overline{A} \subseteq \mathrm{scl}(A)$. The first proposition gives $\mathrm{scl}(A) \subseteq \overline{A}$. $\square$

::: mathlib
`seqClosure_eq_closure` · `Mathlib.Topology.Sequences`

The equality `seqClosure s = closure s` with `[FrechetUrysohnSpace X]`. The pointwise form is `mem_closure_iff_seq_limit`, which Section 3 uses for first countable spaces.

<?decl seqClosure_eq_closure?>
:::

**Proposition.** Each Fréchet-Urysohn space is a sequential space.

*Proof.* Let $A$ be sequentially closed. The last proposition and the one before it give $\overline{A} = \mathrm{scl}(A) = A$. So $A$ is closed. $\square$

::: mathlib
`FrechetUrysohnSpace.to_sequentialSpace` · `Mathlib.Topology.Sequences`

An instance. So each lemma for sequential spaces, such as `continuous_iff_seqContinuous`, applies to each Fréchet-Urysohn space, and to each first countable space through the instance `FirstCountableTopology.frechetUrysohnSpace`.

<?decl FrechetUrysohnSpace.to_sequentialSpace?>
:::

#### A test by maps

Section 3 states the sequential criterion for limits: in a Fréchet-Urysohn space $X$, a map $f : X \to Y$ tends to $b$ at $a$ if and only if $f(u_n) \to b$ for each sequence $u_n \to a$. The next theorem gives the converse. It needs maps to one small space only.

The Sierpiński space is the set $\{0, 1\}$ with the open sets $\emptyset$, $\{1\}$ and $\{0, 1\}$. The set $\{1\}$ is open, so it is the least neighbourhood of $1$. Thus a map $g$ to the Sierpiński space tends to $1$ along a filter $F$ if and only if $g = 1$ eventually along $F$.

**Proposition.** Let $X$ be a topological space. Assume that each map $g$ from $X$ to the Sierpiński space that is sequentially continuous at a point $a$ is continuous at $a$. Then $X$ is a Fréchet-Urysohn space.

*Proof.* Let $A \subseteq X$ and $x \in \overline{A}$. If $x \in A$, the constant sequence shows $x \in \mathrm{scl}(A)$. Let $x \notin A$. Let $g = 1$ on $X \setminus A$ and $g = 0$ on $A$. Then $g(x) = 1$. The map $g$ is not continuous at $x$: else $X \setminus A = g^{-1}(\{1\})$ is a neighbourhood of $x$, and this contradicts $x \in \overline{A}$. By the hypothesis, $g$ is not sequentially continuous at $x$. So there is a sequence $u_n \to x$ such that $g(u_n)$ does not tend to $1$. That is, $g(u_n) = 1$ is false for infinitely many $n$, so $u_n \in A$ for infinitely many $n$. These indices give a subsequence $(u_{\varphi(k)})$ in $A$. It tends to $x$, as a subsequence of $(u_n)$. So $x \in \mathrm{scl}(A)$. $\square$

::: mathlib
`FrechetUrysohnSpace.of_seq_tendsto_imp_tendsto` · `Mathlib.Topology.Sequences`

The Sierpiński space is `Prop` with the instance `sierpinskiSpace`, in which `{True}` is open (`isOpen_singleton_true`). The hypothesis quantifies over all `f : X → Prop`, and `tendsto_nhds_true` gives the rule for limits at `True`. The proof extracts the subsequence with `Filter.extraction_of_frequently_atTop`. The instance `FirstCountableTopology.frechetUrysohnSpace` is proved with this criterion and `Filter.tendsto_iff_seq_tendsto`.

<?decl FrechetUrysohnSpace.of_seq_tendsto_imp_tendsto?>
:::

The theorem and the sequential criterion of Section 3 together give a characterisation: a space is Fréchet-Urysohn if and only if, at each point, sequential continuity implies continuity, for maps to each space.

### Examples

**Example (A set of reciprocals).** Let $A = \{1/n : n \ge 1\} \subseteq \mathbb{R}$. The sequence $1/n$ tends to $0$, so $0 \in \mathrm{scl}(A)$. Let $(a_k)$ be a sequence in $A$ with a limit $x \ne 0$. Only finitely many points of $A$ lie in $(x/2, \infty)$ for $x > 0$, and none lies in $(-\infty, x/2)$ for $x < 0$. So $a_k$ eventually takes values in a finite set, and the limit is a point of this set. Thus $\mathrm{scl}(A) = A \cup \{0\}$, which is also $\overline{A}$, as the proposition on Fréchet-Urysohn spaces predicts for the metric space $\mathbb{R}$.

**Example (The rationals).** Each real number $x$ is the limit of its decimal truncations $\lfloor 10^n x \rfloor / 10^n$, which are rational. So $\mathrm{scl}(\mathbb{Q}) = \mathbb{R}$. The space $\mathbb{Q}$ itself is first countable, so it is a Fréchet-Urysohn space and a sequential space by the propositions above.

**Counterexample (The cocountable topology).** Let $X = \mathbb{R}$ with the cocountable topology of Section 3: the open sets are $\emptyset$ and the sets with a countable complement. Let $u_n \to x$. The set $U = (X \setminus \{u_n : n \in \mathbb{N}\}) \cup \{x\}$ has a countable complement, so it is an open neighbourhood of $x$. Thus $u_n \in U$ for large $n$, that is, $u_n = x$ for large $n$. So each convergent sequence is eventually constant, and $\mathrm{scl}(A) = A$ for each $A$. Now let $A = (0, \infty)$. The only closed set that contains $A$ is $X$, since the other closed sets are countable. So $\overline{A} = X \ne A = \mathrm{scl}(A)$. The space is not Fréchet-Urysohn.

In this space the test by maps fails too. The map $g$ of the proof, with $g = 1$ on $(-\infty, 0]$ and $g = 0$ on $(0, \infty)$, is sequentially continuous at $0$, since each sequence that tends to $0$ is eventually equal to $0$. It is not continuous at $0$, since $(-\infty, 0]$ is not open.

### The library around it

The definitions of `seqClosure`, `IsSeqClosed`, `SeqContinuous`, `FrechetUrysohnSpace` and `SequentialSpace` are in `Mathlib.Topology.Defs.Sequences`. The theory is in `Mathlib.Topology.Sequences`. Besides the results of this section, the module proves that the Fréchet-Urysohn property passes to subspaces: `Topology.IsInducing.frechetUrysohnSpace` for an inducing map, and the instance `Subtype.instFrechetUrysohnSpace`. For countably generated filters in place of neighbourhood filters, the sequential criterion is `Filter.tendsto_iff_seq_tendsto` of Section 6. Sequential compactness is in the same module, and Chapter 5 compares it with compactness.

Common errors:

1. `seqClosure s` is not closed in general, and `seqClosure (seqClosure s)` can be larger than `seqClosure s`. Use `closure` for a closed set.
2. The instances go from `FirstCountableTopology` to `FrechetUrysohnSpace` to `SequentialSpace`. A lemma that needs `[SequentialSpace X]` applies to a metric space without further work.

### Exercises

1. (A) Show that $\mathrm{scl}(A \cup B) = \mathrm{scl}(A) \cup \mathrm{scl}(B)$ in each space. Hint: a sequence in $A \cup B$ has infinitely many terms in $A$ or in $B$.
2. (A) Show that $\mathrm{scl}(\emptyset) = \emptyset$ and that $A \subseteq B$ implies $\mathrm{scl}(A) \subseteq \mathrm{scl}(B)$.
3. (B) Let $f : X \to Y$ be continuous. Show that $f(\mathrm{scl}(A)) \subseteq \mathrm{scl}(f(A))$.
4. (B) Show that a subspace of a Fréchet-Urysohn space is a Fréchet-Urysohn space.
5. (B) Show that a space is sequential if and only if each sequentially open set is open, where a set $U$ is sequentially open if each sequence that tends to a point of $U$ is eventually in $U$.
6. (C) Show that a space $X$ is Fréchet-Urysohn if and only if each subspace of $X$ is a sequential space.

### Notes and history

The Fréchet-Urysohn spaces carry the names of Fréchet and Urysohn, who studied limits of sequences in abstract spaces. The sequential spaces are the spaces whose topology is determined by the convergent sequences, and the textbook of Engelking treats both classes. In a sequential space, the closure of a set is obtained by repeating the sequential closure, along the countable ordinals. The Arens space is the standard example of a sequential space that is not Fréchet-Urysohn: there the sequential closure must be applied twice.

### Reference

<?reference?>
