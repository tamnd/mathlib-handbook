---
title: Models of each infinite cardinality
kind: theory
modules:
  - Mathlib.ModelTheory.Satisfiability
  - Mathlib.ModelTheory.DirectLimit
  - Mathlib.ModelTheory.PartialEquiv
  - Mathlib.ModelTheory.Types
explains:
  E3: [FirstOrder.Language.exists_elementaryEmbedding_card_eq]
  E2: [FirstOrder.Language.DirectLimit.lift, FirstOrder.Language.DirectLimit.equiv_lift, FirstOrder.Language.FGEquiv, FirstOrder.Language.embedding_from_cg, FirstOrder.Language.Theory.CompleteType.nonempty_iff, FirstOrder.Language.Theory.realizedTypes]
  E1: auto
lower:
  FirstOrder.Language.DirectLimit.lift: "the universal property of FirstOrder.Language.DirectLimit"
  FirstOrder.Language.DirectLimit.equiv_lift: "a consequence of FirstOrder.Language.DirectLimit.lift for equivalent directed systems"
  FirstOrder.Language.FGEquiv: "the subtype of FirstOrder.Language.PartialEquiv with finitely generated domain"
  FirstOrder.Language.embedding_from_cg: "the forth half of FirstOrder.Language.equiv_between_cg"
  FirstOrder.Language.Theory.CompleteType.nonempty_iff: "a first property of FirstOrder.Language.Theory.CompleteType"
  FirstOrder.Language.Theory.realizedTypes: "the set of FirstOrder.Language.Theory.typeOf values of the tuples of a model"
families: []
requires: [V32.C01, V03.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Models of each infinite cardinality

### Overview

Section 2 proved two theorems that change the size of a structure. The downward theorem of Löwenheim and Skolem finds a small elementary substructure inside a large structure. The upward theorem finds a large elementary extension of a structure. This section puts the two directions into one statement: an infinite structure $M$ is linked by an elementary embedding to a structure of each infinite cardinality $\kappa$ that is at least the cardinality of the language. The embedding goes from the new structure into $M$ when $\kappa \le \#M$, and from $M$ into the new structure when $\kappa > \#M$.

The theorem has three hypotheses: $M$ is infinite, $\kappa$ is infinite, and $\kappa \ge \#L$. The section shows by counterexamples that none of them can be dropped. It then draws the main consequences. A theory with an infinite model has a model of each cardinality $\kappa \ge \max(\aleph_0, \#L)$. No first-order theory with an infinite model fixes its model up to isomorphism. The examples give a countable field that satisfies all first-order sentences of the real field, and a model of the theory of the natural numbers with an element above all standard numbers. The section ends with two facts about the constructions of Section 2: the maps out of a direct limit, the forth half of the back-and-forth method, and the existence of complete types.

### Definitions

The section uses the notions of Section 2 and recalls two of them. Here $\#L$ is the cardinality of the language, the number of all function and relation symbols together. Mathlib calls it `L.card`.

**Definition (Elementary embedding, recalled).** A map $g : N \to M$ of $L$-structures is elementary if $M \models \varphi(g(\bar a)) \iff N \models \varphi(\bar a)$ for each formula $\varphi(\bar x)$ and each tuple $\bar a$ of $N$. Write $g : N \preceq M$, or $N \preceq M$ when such a map exists.

An elementary embedding preserves all sentences, since a sentence is a formula with no free variables. So $N \preceq M$ implies $N \equiv M$. The converse fails, as the counterexample of Section 2 with $\{1, 2, 3, \dots\} \subseteq \mathbb{N}$ shows.

**Definition (Theory determines its model).** A theory $T$ determines its model up to isomorphism if $T$ is satisfiable and any two models of $T$ are equivalent as $L$-structures. For a finite structure $M$ in a finite language, $\mathrm{Th}(M)$ determines its model: the exercises of this section prove this. The last corollary below shows that no theory with an infinite model has this property.

**Definition (Finitely generated partial equivalences).** A partial equivalence $M \rightharpoonup N$, in the sense of Section 2, is finitely generated if its domain is a finitely generated substructure of $M$. Mathlib writes `L.FGEquiv M N` for the type of these maps.

**Definition (Realized types).** Let $M$ be a nonempty model of $T$. The types of $T$ in the variables $\alpha$ realized in $M$ are the types $\mathrm{tp}(v)$ of the tuples $v : \alpha \to M$, in the sense of Section 2. Mathlib writes `T.realizedTypes M α`.

### Theorems and proofs

The proof of the main theorem is a case split. The two cases are the two theorems of Section 2. The comparison of two cardinals uses the fact that any two cardinals are comparable. This is a well known fact of set theory, outside the subject of this volume, and it rests on the axiom of choice.

**Lemma (Downward step).** Let $M$ be an $L$-structure and let $\kappa$ be a cardinal with $\aleph_0 \le \kappa$, $\#L \le \kappa$ and $\kappa \le \#M$. Then there is an $L$-structure $N$ with $\#N = \kappa$ and an elementary embedding $N \preceq M$.

*Proof.* Apply the downward Löwenheim-Skolem theorem of Section 2 to the set $s = \varnothing$. Its four hypotheses hold: $\aleph_0 \le \kappa$, $\#s = 0 \le \kappa$, $\#L \le \kappa$ and $\kappa \le \#M$. The theorem gives an elementary substructure $S \preceq M$ with $\#S = \kappa$. Let $N$ be $S$ with its induced structure. By the definition of an elementary substructure, the inclusion $N \to M$ is an elementary embedding. $\square$

The lemma does not need the hypothesis that $M$ is infinite, because $\aleph_0 \le \kappa \le \#M$ already makes $M$ infinite.

**Lemma (Upward step).** Let $M$ be an infinite $L$-structure and let $\kappa$ be a cardinal with $\#L \le \kappa$ and $\#M \le \kappa$. Then there is an $L$-structure $N$ with $\#N = \kappa$ and an elementary embedding $M \preceq N$.

*Proof.* This is the upward Löwenheim-Skolem theorem of Section 2, with the same hypotheses. Its proof takes a large model of the elementary diagram of $M$, by the theorem on large models of Section 1, and cuts it down to the cardinality $\kappa$ with the downward theorem in the language $L[[M]]$. $\square$

**Theorem (Löwenheim and Skolem).** Let $M$ be an infinite $L$-structure, and let $\kappa$ be a cardinal with $\aleph_0 \le \kappa$ and $\#L \le \kappa$. Then there is an $L$-structure $N$ with $\#N = \kappa$ such that $N \preceq M$ or $M \preceq N$.

::: mathlib
`FirstOrder.Language.exists_elementaryEmbedding_card_eq` · `Mathlib.ModelTheory.Satisfiability`

The conclusion is `∃ N : Bundled L.Structure, (Nonempty (N ↪ₑ[L] M) ∨ Nonempty (M ↪ₑ[L] N)) ∧ #N = κ`, so `N` is a bundled structure and the embedding is given as a `Nonempty` proposition. The hypotheses are `[Infinite M]`, `ℵ₀ ≤ κ` and `lift.{w} L.card ≤ Cardinal.lift.{max u v} κ`. The cardinal $\kappa$ lives in a universe `w` that can differ from the universe `w'` of `M`, so the comparison with $\#M$ in the proof is made after `Cardinal.lift`.

<?decl FirstOrder.Language.exists_elementaryEmbedding_card_eq?>
:::

*Proof.* Any two cardinals are comparable, so $\kappa \le \#M$ or $\#M < \kappa$.

Case $\kappa \le \#M$. The hypotheses $\aleph_0 \le \kappa$, $\#L \le \kappa$ and $\kappa \le \#M$ are those of the downward step. It gives $N$ with $\#N = \kappa$ and $N \preceq M$.

Case $\#M < \kappa$. Then $\#M \le \kappa$. Also $\#L \le \kappa$, and $M$ is infinite. These are the hypotheses of the upward step. It gives $N$ with $\#N = \kappa$ and $M \preceq N$.

In both cases $N$ has the required properties. $\square$

Each hypothesis has a role in the proof. The hypothesis $\aleph_0 \le \kappa$ makes the closure of a set under the Skolem functions small enough in the downward step. The hypothesis $\#L \le \kappa$ bounds the number of Skolem functions in the downward step and the size of the language $L[[M]]$ in the upward step. The hypothesis that $M$ is infinite is needed for the theorem on large models in the upward step. The counterexamples below show that the conclusion fails without each of them.

**Corollary (Elementarily equivalent structures of each size).** Let $M$ be an infinite $L$-structure and let $\kappa \ge \max(\aleph_0, \#L)$. Then there is $N \equiv M$ with $\#N = \kappa$.

*Proof.* The theorem gives $N$ with $\#N = \kappa$ and an elementary embedding between $N$ and $M$ in one of the two directions. An elementary embedding preserves each sentence in both directions, so $\mathrm{Th}(N) = \mathrm{Th}(M)$ in both cases. $\square$

**Corollary (Models of a theory of each size).** Let $T$ be an $L$-theory with an infinite model, and let $\kappa \ge \max(\aleph_0, \#L)$. Then $T$ has a model of cardinality $\kappa$.

*Proof.* Let $M$ be an infinite model of $T$. The first corollary gives $N \equiv M$ with $\#N = \kappa$. Each sentence of $T$ is true in $M$, so it is true in $N$. Hence $N \models T$. $\square$

**Corollary (No theory with an infinite model determines its model).** Let $M$ be an infinite $L$-structure. Then there is an $L$-structure $N$ with $N \equiv M$ that is not equivalent to $M$ as a structure.

*Proof.* Let $\lambda = \max(\aleph_0, \#L, \#M)$ and $\kappa = 2^\lambda$. By the theorem of Cantor, a well known theorem of set theory, $\lambda < 2^\lambda$, so $\kappa > \#M$ and $\kappa \ge \max(\aleph_0, \#L)$. The first corollary gives $N \equiv M$ with $\#N = \kappa$. An equivalence of structures is a bijection, so it would give $\#N = \#M$. This is false, so $N$ and $M$ are not equivalent. $\square$

The last three results concern the constructions of Section 2, where direct limits, partial equivalences and extension pairs are defined.

**Proposition (Maps out of a direct limit).** Let $(G_i, f_{ij})$ be a directed system of embeddings, as in Section 2, and let $g_i : G_i \hookrightarrow P$ be embeddings with $g_j \circ f_{ij} = g_i$ for $i \le j$. Then there is a unique embedding $g : \varinjlim G_i \hookrightarrow P$ with $g([i, x]) = g_i(x)$. If $e_i : G_i \cong G'_i$ are equivalences with $e_j \circ f_{ij} = f'_{ij} \circ e_i$, then $\varinjlim G_i \cong \varinjlim G'_i$.

*Proof.* If $(i, x) \sim (j, y)$, then $f_{ik}(x) = f_{jk}(y)$ for some $k$, so $g_i(x) = g_k(f_{ik}(x)) = g_j(y)$, and $g$ is well defined. It is injective and preserves the symbols, because each $g_k$ does on a common $G_k$. For the second claim, apply the first to the embeddings $G_i \cong G'_i \hookrightarrow \varinjlim G'_i$. The result is surjective, since each element of $\varinjlim G'_i$ comes from some $G'_i$. $\square$

**Proposition (Forth half).** Let $M$ be countably generated and $(M, N)$ an extension pair. Then each finitely generated partial equivalence $p$ extends to an embedding $M \hookrightarrow N$.

*Proof.* Let $(m_k)$ enumerate a countable generating set of $M$. Use only the forth steps of the back-and-forth theorem of Section 2. They give a chain $p = p_0 \le p_1 \le \cdots$ of finitely generated partial equivalences with $m_k$ in the domain of $p_{k+1}$. The union of the chain is a partial equivalence. Its domain is a substructure that contains each $m_k$, so it is $M$, and the union is an embedding $M \hookrightarrow N$. $\square$

**Proposition (Existence of types).** Let $T$ be a theory and $\alpha$ a type. There is a complete type of $T$ in the variables $\alpha$ if and only if $T$ is satisfiable. Each nonempty model $M$ of $T$ realizes at least one type.

*Proof.* A complete type $p$ is a satisfiable theory that contains $T$, so a model of $p$ gives a model of $T$. Conversely, let $M$ be a nonempty model of $T$ and choose $v : \alpha \to M$. The type $\mathrm{tp}(v)$ contains $T$, since $M \models T$. It is satisfiable, with $M$ and $v$ as a model. It is maximal, since $M \models \varphi(v)$ or $M \models \neg\varphi(v)$ for each formula $\varphi$. $\square$

### Examples

**Example (A countable model of the theory of the real field).** Let $L$ be the language of rings, with the symbols $+$, $\cdot$, $-$, $0$ and $1$. It is finite, so $\#L \le \aleph_0$. The field $\mathbb{R}$ is infinite, and $\aleph_0 \le 2^{\aleph_0} = \#\mathbb{R}$. Take $\kappa = \aleph_0$. Then $\kappa \le \#\mathbb{R}$, and the proof of the theorem is in the downward case. It gives a countable ring $N$ with an elementary embedding $N \preceq \mathbb{R}$. The axioms of fields are sentences true in $\mathbb{R}$, so $N$ is a field. The sentence $\forall x\, \exists y\, (y \cdot y = x \vee y \cdot y = -x)$ is true in $\mathbb{R}$, so in $N$ each element or its negative is a square. For each odd $n$, the sentence that each monic polynomial of degree $n$ has a root is true in $\mathbb{R}$, so it is true in $N$. But $N$ is countable, so $N$ is not equivalent to $\mathbb{R}$ as a structure.

**Example (Dense orders of each cardinality).** Let $L$ be the language of orders and $M = (\mathbb{Q}, <)$. The language is finite and $\mathbb{Q}$ is countably infinite. For $\kappa = \aleph_0$, the theorem is satisfied by $N = \mathbb{Q}$ itself. For $\kappa = 2^{\aleph_0}$, the first example of Section 2 shows that $(\mathbb{Q}, <) \preceq (\mathbb{R}, <)$, so $N = \mathbb{R}$ is a witness in the upward direction. For each $\kappa \ge \aleph_0$, the theorem gives some $N$ with $\#N = \kappa$ and $N \equiv \mathbb{Q}$. The axioms of a dense linear order without endpoints are sentences true in $\mathbb{Q}$. So there is a dense linear order without endpoints of each infinite cardinality.

**Example (A nonstandard model of arithmetic).** Let $L$ have the function symbols $+$, $\cdot$ and the constants $0, 1$, and let $M = (\mathbb{N}, +, \cdot, 0, 1)$. Write $x \le y$ for the formula $\exists z\, (x + z = y)$, and $\underline{n}$ for the term $1 + \cdots + 1$ with $n$ summands. Take $\kappa = 2^{\aleph_0}$. Then $\kappa > \aleph_0 = \#\mathbb{N}$, so the theorem gives $g : \mathbb{N} \preceq N$ with $\#N = 2^{\aleph_0}$. The map $g$ is not surjective, since its image is countable. Let $a \in N$ be outside the image. For each $n$, the sentence $\forall x\, (x \le \underline{n} \Rightarrow x = \underline{0} \vee \cdots \vee x = \underline{n})$ is true in $\mathbb{N}$, so it is true in $N$. The value of $\underline{k}$ in $N$ is $g(k)$, because $g$ is an embedding. So $a \le g(n)$ is false. The sentence $\forall x\, \forall y\, (x \le y \vee y \le x)$ is true in $\mathbb{N}$, so it is true in $N$, and $g(n) \le a$ holds for each $n$. The element $a$ lies above all standard numbers.

**Counterexample (A finite structure).** Let $L$ be the empty language and $M = \{0, 1, 2\}$. The sentence $\exists x\, \exists y\, \exists z\, (x \ne y \wedge x \ne z \wedge y \ne z \wedge \forall w\, (w = x \vee w = y \vee w = z))$ says that there are exactly three elements. It is true in $M$. Each $N$ with $N \preceq M$ or $M \preceq N$ satisfies it, so $\#N = 3$. No $N$ of cardinality $\aleph_0$ exists. So the theorem needs the hypothesis that $M$ is infinite.

**Counterexample (A finite cardinal).** Let $M$ be infinite and $\kappa = 5$. For each $n$, the sentence $\mathrm{cardGe}\ n$, which says that there are at least $n$ elements, is true in $M$. A structure $N$ with $N \equiv M$ satisfies all these sentences, so $N$ is infinite and $\#N \ne 5$. So the theorem needs $\aleph_0 \le \kappa$.

**Counterexample (A large language).** Let $L$ have one constant symbol $c_r$ for each $r \in \mathbb{R}$ and nothing else, so $\#L = 2^{\aleph_0}$. Let $M = \mathbb{R}$ with $c_r^M = r$. Take $\kappa = \aleph_0$, which is less than $\#L$. For $r \ne s$, the sentence $c_r \ne c_s$ is true in $M$. A structure $N \equiv M$ satisfies all these sentences, so $r \mapsto c_r^N$ is injective and $\#N \ge 2^{\aleph_0} > \aleph_0$. No countable $N$ exists. So the theorem needs $\#L \le \kappa$.

### The library around it

The two steps of the proof are separate theorems in `Satisfiability`. The downward step is `exists_elementaryEmbedding_card_eq_of_le`. It does not assume `Infinite M`. It applies `exists_elementarySubstructure_card_eq` from `Skolem` to the empty set, moves the substructure into the universe of `κ` along `equivShrink`, and composes with `ElementarySubstructure.subtype`. The upward step is `exists_elementaryEmbedding_card_eq_of_ge`. Its proof follows Section 2: it takes a large model of `elementaryDiagram L M` and cuts it down. The main theorem then splits on `le_or_gt` of the lifted cardinals, as in the text.

The corollaries are `exists_elementarilyEquivalent_card_eq`, which uses `ElementaryEmbedding.elementarilyEquivalent` in each case, and `Theory.exists_model_card_eq` for a theory with an infinite model. Section 1 lists both names. The Łoś-Vaught test `Cardinal.Categorical.isComplete` of Section 2 rests on the first corollary.

For the facts on the constructions of Section 2:

- `FirstOrder.Language.DirectLimit.lift`: the embedding out of the limit, with `DirectLimit.lift_of` for its value on a component and `DirectLimit.lift_unique` for uniqueness.
- `FirstOrder.Language.DirectLimit.equiv_lift`: the equivalence of two limits built from equivalences of the components that commute with the maps of the systems.
- `FirstOrder.Language.FGEquiv`: the subtype of `PartialEquiv` whose domain is finitely generated.
- `FirstOrder.Language.embedding_from_cg`: the forth half, for `Structure.CG L M`, `g : L.FGEquiv M N` and `L.IsExtensionPair M N`.
- `FirstOrder.Language.Theory.CompleteType.nonempty_iff`: the first claim of the proposition on types, `Nonempty (T.CompleteType α) ↔ T.IsSatisfiable`.
- `FirstOrder.Language.Theory.realizedTypes`: the set of the types `T.typeOf v` of the tuples of `M`, under `[Nonempty M]` and `[M ⊨ T]`.

Common errors of a learner: The first error is to expect an elementary extension of $M$ of each cardinality; for $\kappa < \#M$ the embedding goes from $N$ into $M$, and the disjunction in the statement records the two directions. The second error is to drop the lifts: `L.card`, `#M` and `κ` can live in three different universes, and a statement such as `L.card ≤ κ` does not type check. The third error is to read `#N = κ` with `N` as a type; `N` is a `CategoryTheory.Bundled L.Structure`, and `#N` is the cardinality of its carrier.

### Exercises

1. (A) Show that the theory of fields of characteristic $0$ has a model of each infinite cardinality. Hint: $\mathbb{Q}$ is an infinite model, and the language of rings is finite.
2. (A) Let $G$ be an infinite group. Show that for each $\kappa \ge \aleph_0$ there is a group $H$ with $\#H = \kappa$ that satisfies the same sentences as $G$ in the language of groups. Hint: the first corollary.
3. (A) Let $M$ be a finite structure in a finite language. Show that each $N \equiv M$ is equivalent to $M$ as a structure. Hint: write one sentence that describes the elements of $M$ and the values of all symbols on them.
4. (B) Show that there is a countable ordered field that satisfies all first-order sentences of $(\mathbb{R}, +, \cdot, -, 0, 1, <)$, and that it is not Dedekind complete. Hint: the first example, and a complete ordered field is equivalent to $\mathbb{R}$.
5. (B) Let $(M, <)$ be an infinite linear order. Show that there is a linear order of cardinality $2^{\#M}$ that satisfies the same sentences as $M$. Hint: the theorem of Cantor gives $2^{\#M} > \#M$.
6. (C) Let $G$ be a group with elements of arbitrarily large finite order. Show that for each $\kappa \ge \aleph_0$ there is a group $H \equiv G$ with $\#H = \kappa$ and an element of infinite order. Hint: first use compactness with a new constant $c$ and the sentences $c^n \ne 1$, then apply the theorem to the model that compactness gives.

### Notes and history

The textbooks call the result the theorem of Löwenheim and Skolem, and they often call the upward form the theorem of Löwenheim, Skolem and Tarski. A famous consequence is the paradox of Skolem: if the axioms of set theory have a model, then they have a countable model, although they prove that uncountable sets exist. There is no contradiction, because the statement that a set is uncountable is evaluated inside the model, and the model can lack the bijections that exist outside it. The last corollary is the reason why model theory studies theories that are $\kappa$-categorical for one cardinal $\kappa$, and not theories that determine their model up to isomorphism.

The Mathlib file `Satisfiability` (under `Mathlib.ModelTheory`) is by Aaron Anderson, read from its header.

### Reference

<?reference?>
