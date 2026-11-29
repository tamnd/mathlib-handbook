---
title: Relations as sets of pairs and pairwise statements
kind: theory
modules:
  - Mathlib.Basic.Rel
  - Mathlib.Logic.Pairwise
  - Mathlib.Logic.Relation
explains:
  E3: [Pairwise]
  E2: [SetRel.inv, SetRel.dom, SetRel.cod, SetRel.id, SetRel.comp, SetRel.image, SetRel.preimage, SetRel.core, SetRel.restrictDomain, Function.graph, Set.Pairwise, Relation.SymmGen]
  E1: auto
lower:
  SetRel.inv: "an operation of the type SetRel: the inverse relation, the preimage of the relation under Prod.swap"
  SetRel.dom: "the API of the type SetRel: the set of first coordinates, equal to the codomain of SetRel.inv by SetRel.dom_inv"
  SetRel.cod: "the API of the type SetRel: the set of second coordinates, equal to the image of the whole type by SetRel.image_univ_right"
  SetRel.id: "a construction of the type SetRel: the diagonal, the unit of SetRel.comp by SetRel.comp_id and SetRel.id_comp"
  SetRel.comp: "an operation of the type SetRel: the composite of two relations, associative by SetRel.comp_assoc"
  SetRel.image: "the API of the type SetRel: the image of a set, the left adjoint of SetRel.core by SetRel.image_core_gc"
  SetRel.preimage: "the API of the type SetRel: the image of a set under SetRel.inv, by SetRel.image_inv"
  SetRel.core: "the API of the type SetRel: the right adjoint of SetRel.image by SetRel.image_core_gc"
  SetRel.restrictDomain: "a construction of the type SetRel: the restriction of a relation to the subtype of a set"
  Function.graph: "the bridge from functions to SetRel: an injective map by Function.graph_injective that sends composition to SetRel.comp"
  Set.Pairwise: "the form of Pairwise for the elements of a set in place of all elements of a type"
  Relation.SymmGen: "a closure operation on relations: the symmetric closure, with the same equivalence closure by Relation.eqvGen_symmGen"
families: []
requires: [V01.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Relations as sets of pairs and pairwise statements

### Overview

Section 3 defines a relation as a function $r : \alpha \to \beta \to \mathrm{Prop}$, and it names the other form, the type `SetRel α β` of sets of pairs. This section gives the operations of the second form. A relation $R \subseteq \alpha \times \beta$ is a set, so unions, intersections and inclusion apply to it directly, and Mathlib adds the inverse, the domain, the codomain, the identity, the composite, the image, the preimage and the core of a relation. The graph of a function connects the two worlds: composition of functions becomes the composite of relations.

The section then treats two common statements about a relation on one type. The first is the *pairwise* statement: a relation holds between any two distinct elements. Pairwise disjoint sets, pairwise coprime integers and pairwise distinct values are the usual cases. The second is the *symmetric closure* of a relation, which relates $a$ and $b$ when $a$ is related to $b$ or $b$ is related to $a$.

### Definitions

In this section, $R$ and $S$ are relations in the sense of sets of pairs, and $a \mathrel{R} b$ means $(a, b) \in R$. Mathlib writes `a ~[R] b` for this, with a scoped notation.

**Definition (Operations on relations).** Let $R \subseteq \alpha \times \beta$ and $S \subseteq \beta \times \gamma$.

1. The *inverse* $R^{-1} \subseteq \beta \times \alpha$ is the set of pairs $(b, a)$ with $a \mathrel{R} b$.
2. The *domain* $\mathrm{dom}\ R \subseteq \alpha$ is the set of $a$ with $a \mathrel{R} b$ for some $b$.
3. The *codomain* $\mathrm{cod}\ R \subseteq \beta$ is the set of $b$ with $a \mathrel{R} b$ for some $a$.
4. The *identity* $\mathrm{id}_\alpha \subseteq \alpha \times \alpha$ is the diagonal, the set of pairs $(a, a)$.
5. The *composite* $R \cdot S \subseteq \alpha \times \gamma$ is the set of pairs $(a, c)$ such that $a \mathrel{R} b$ and $b \mathrel{S} c$ for some $b$.

The domain and codomain are the two projections of the set $R$. The composite applies $R$ first and $S$ second, the reverse of the order of $\circ$ for functions. Mathlib writes `R ○ S` for the composite, with a symbol that differs from $\circ$.

**Definition (Image, preimage and core).** Let $R \subseteq \alpha \times \beta$, $s \subseteq \alpha$ and $t \subseteq \beta$.

1. The *image* $R(s) \subseteq \beta$ is the set of $b$ with $a \mathrel{R} b$ for some $a \in s$.
2. The *preimage* $R^{-1}(t) \subseteq \alpha$ is the set of $a$ with $a \mathrel{R} b$ for some $b \in t$.
3. The *core* $\mathrm{core}_R(t) \subseteq \alpha$ is the set of $a$ such that every $b$ with $a \mathrel{R} b$ lies in $t$.

For a function, the preimage and the core are the same set, because each point has exactly one image. For a general relation they differ: a point $a$ that is related to no $b$ is in $\mathrm{core}_R(t)$ for every $t$, and it is in no preimage.

**Definition (Restriction of the domain).** For $R \subseteq \alpha \times \beta$ and $s \subseteq \alpha$, the *restriction* $R|_s$ is the relation from the subtype $s$ to $\beta$ that relates $a$ to $b$ when $a \mathrel{R} b$. It lets a proof treat a relation on a set as a relation on a type, as `Set.domRestrict` does for a function.

**Definition (Graph of a function).** The *graph* of $f : \alpha \to \beta$ is the relation $\mathrm{graph}(f) \subseteq \alpha \times \beta$ of the pairs $(a, b)$ with $f(a) = b$. It is the form of a function inside the type of relations.

**Definition (Pairwise relation).** Let $r$ be a relation on $\alpha$. The relation $r$ holds *pairwise* on $\alpha$ when $r(i, j)$ for all $i, j : \alpha$ with $i \neq j$.

The motivation is a statement about a family. Let $f : \iota \to \alpha$ be a family indexed by $\iota$, and let $r$ be a relation on $\alpha$. The family is *pairwise disjoint*, *pairwise coprime* or *pairwise distinct* when the relation "disjoint", "coprime" or "not equal" holds between $f(i)$ and $f(j)$ for all $i \neq j$. This is the pairwise statement for the pulled back relation $(i, j) \mapsto r(f(i), f(j))$ on $\iota$. The hypothesis $i \neq j$ is essential: a nonempty set is not disjoint from itself, and an integer other than $1$ and $-1$ is not coprime to itself.

The first properties follow from the definition at once. A pairwise statement is monotone in the relation. On a type with at most one element it is always true, because no pair $i \neq j$ exists. A function $f$ is injective exactly when its values are pairwise distinct.

::: mathlib
`Pairwise` · `Mathlib.Logic.Pairwise`

The definition is `Pairwise r := ∀ ⦃i j⦄, i ≠ j → r i j`, with strict implicit arguments, so `h hij : r i j` for `h : Pairwise r` and `hij : i ≠ j`. A family appears through `Function.onFun`: the statement that `f : ι → Set α` is pairwise disjoint is `Pairwise (Disjoint on f)`, where `r on f` is notation for `Function.onFun r f`. The lemma `Pairwise.mono` weakens the relation, and `Pairwise.eq` gives `a = b` from `¬r a b`.

<?decl Pairwise?>
:::

**Definition (Pairwise on a set).** For $s \subseteq \alpha$, the relation $r$ holds *pairwise on* $s$ when $r(x, y)$ for all $x, y \in s$ with $x \neq y$. This is the pairwise statement for the elements of a set, with no need to pass to the subtype.

**Definition (Symmetric closure).** The *symmetric closure* of a relation $r$ on $\alpha$ relates $a$ to $b$ when $r(a, b) \lor r(b, a)$. It is the smallest symmetric relation that contains $r$, and for an order it is the relation "comparable".

### Theorems and proofs

**Proposition (Rules of the composite).** For relations $R \subseteq \alpha \times \beta$, $S \subseteq \beta \times \gamma$ and $T \subseteq \gamma \times \delta$:

1. $(R \cdot S) \cdot T = R \cdot (S \cdot T)$;
2. $R \cdot \mathrm{id}_\beta = R$ and $\mathrm{id}_\alpha \cdot R = R$;
3. $(R \cdot S)^{-1} = S^{-1} \cdot R^{-1}$ and $(R^{-1})^{-1} = R$.

*Proof.* For 1, both sides contain $(a, d)$ exactly when some $b$ and $c$ satisfy $a \mathrel{R} b$, $b \mathrel{S} c$ and $c \mathrel{T} d$. For 2, $a \mathrel{R} b'$ and $b' = b$ for some $b'$ is the same as $a \mathrel{R} b$, and the other side is the same. For 3, $(c, a) \in (R \cdot S)^{-1}$ means $a \mathrel{R} b$ and $b \mathrel{S} c$ for some $b$, that is, $c \mathrel{S^{-1}} b$ and $b \mathrel{R^{-1}} a$. The last equality holds because the swap of the swap of a pair is the pair. $\square$

**Proposition (Image of a composite).** For $s \subseteq \alpha$ and $u \subseteq \gamma$: $(R \cdot S)(s) = S(R(s))$, $(R \cdot S)^{-1}(u) = R^{-1}(S^{-1}(u))$ and $\mathrm{core}_{R \cdot S}(u) = \mathrm{core}_R(\mathrm{core}_S(u))$. Also $R^{-1}(t)$ is the image of $t$ under the inverse $R^{-1}$.

*Proof.* A point $c$ is in $(R \cdot S)(s)$ when $a \mathrel{R} b$ and $b \mathrel{S} c$ for some $a \in s$ and some $b$. This says that $b \in R(s)$ and $b \mathrel{S} c$, that is, $c \in S(R(s))$. The preimage is the image under the inverse, so the second formula follows from the first and the rule $(R \cdot S)^{-1} = S^{-1} \cdot R^{-1}$. For the core, $a$ is in the left side when $a \mathrel{R} b$ and $b \mathrel{S} c$ imply $c \in u$ for all $b$ and $c$. For each fixed $b$ with $a \mathrel{R} b$, this says $b \in \mathrm{core}_S(u)$. $\square$

**Theorem (Image and core are adjoint).** For $R \subseteq \alpha \times \beta$, $s \subseteq \alpha$ and $t \subseteq \beta$:
$$R(s) \subseteq t \iff s \subseteq \mathrm{core}_R(t).$$

*Proof.* Assume $R(s) \subseteq t$, and let $a \in s$. If $a \mathrel{R} b$, then $b \in R(s)$, so $b \in t$. Thus $a \in \mathrm{core}_R(t)$. Conversely, assume $s \subseteq \mathrm{core}_R(t)$, and let $b \in R(s)$. Then $a \mathrel{R} b$ for some $a \in s$. Since $a \in \mathrm{core}_R(t)$, the point $b$ lies in $t$. $\square$

This adjunction is a *Galois connection*, so the image preserves unions and the core preserves intersections. For a function, the core is the preimage, and the theorem becomes the rule $f(s) \subseteq t \iff s \subseteq f^{-1}(t)$ of Chapter 2.

**Theorem (Graphs).** Let $f : \beta \to \gamma$ and $g : \alpha \to \beta$.

1. $\mathrm{graph}(f \circ g) = \mathrm{graph}(g) \cdot \mathrm{graph}(f)$, and $\mathrm{graph}(\mathrm{id}) = \mathrm{id}_\alpha$.
2. If $\mathrm{graph}(g) = \mathrm{graph}(g')$, then $g = g'$.
3. For $s \subseteq \alpha$ and $t \subseteq \beta$, the image of $s$ under $\mathrm{graph}(g)$ is $g(s)$, and the preimage and the core of $t$ under $\mathrm{graph}(g)$ are both $g^{-1}(t)$.

*Proof.* For 1, the pair $(a, c)$ is in the composite when $g(a) = b$ and $f(b) = c$ for some $b$, that is, when $f(g(a)) = c$. The pair $(a, a')$ is in the graph of the identity exactly when $a = a'$. For 2, the pair $(a, g(a))$ is in $\mathrm{graph}(g) = \mathrm{graph}(g')$, so $g'(a) = g(a)$ for every $a$. For 3, the image condition reads $g(a) = b$ for some $a \in s$, and the preimage condition reads $g(a) = b$ for some $b \in t$, that is, $g(a) \in t$. The core condition reads $g(a) = b \Rightarrow b \in t$ for all $b$, and the case $b = g(a)$ gives $g(a) \in t$ again. $\square$

Part 1 explains the order of the composite: the graph of $f \circ g$ is first the graph of $g$, then the graph of $f$.

**Theorem (Graphs among relations).** A relation $R \subseteq \alpha \times \beta$ is the graph of a unique function if and only if each $a : \alpha$ is related to exactly one $b : \beta$.

*Proof.* If $R = \mathrm{graph}(f)$, then $a$ is related to $f(a)$ and to no other point, and $f$ is unique by part 2 of the previous theorem. Conversely, assume that each $a$ is related to exactly one $b$. The axiom of choice gives a function $f$ with $a \mathrel{R} f(a)$ for every $a$. Then $(a, b) \in R$ implies $b = f(a)$ by uniqueness, and $f(a) = b$ implies $(a, b) \in R$. So $\mathrm{graph}(f) = R$, and $f$ is unique by part 2 again. $\square$

This is the set theory definition of a function, read backwards.

**Proposition (Pairwise statements).** Let $r$ and $p$ be relations on $\alpha$, and assume that $r$ holds pairwise on $\alpha$.

1. If $r(i, j) \Rightarrow p(i, j)$ for all $i$ and $j$, then $p$ holds pairwise.
2. If $\lnot r(a, b)$, then $a = b$.
3. For every set $s \subseteq \alpha$, $r$ holds pairwise on $s$.
4. For every injective $f : \beta \to \alpha$, the relation $(i, j) \mapsto r(f(i), f(j))$ holds pairwise on $\beta$.

Also, every relation holds pairwise on a type with at most one element, and $f : \iota \to \alpha$ is injective if and only if $f(i) \neq f(j)$ for all $i \neq j$.

*Proof.* For 1, let $i \neq j$; then $r(i, j)$, so $p(i, j)$. Part 2 is the contrapositive of the definition: $a \neq b$ would give $r(a, b)$. For 3, two distinct elements of $s$ are two distinct elements of $\alpha$. For 4, $i \neq j$ gives $f(i) \neq f(j)$ by injectivity, so $r(f(i), f(j))$. On a type with at most one element, the hypothesis $i \neq j$ never holds. The last statement is the contrapositive form of injectivity: $f(i) = f(j) \Rightarrow i = j$ is the same as $i \neq j \Rightarrow f(i) \neq f(j)$. $\square$

**Proposition (Symmetric closure).** Let $r$ be a relation on $\alpha$, and write $r^{s}$ for its symmetric closure. Then:

1. $r^{s}$ is symmetric and contains $r$, and every symmetric relation that contains $r$ contains $r^{s}$;
2. the equivalence closure of $r^{s}$ is the equivalence closure of $r$.

*Proof.* For 1, the condition $r(a, b) \lor r(b, a)$ is symmetric in $a$ and $b$, and $r(a, b)$ implies it. If $q$ is symmetric and contains $r$, then $r(a, b)$ gives $q(a, b)$, and $r(b, a)$ gives $q(b, a)$ and then $q(a, b)$. For 2, write $E(q)$ for the equivalence closure of $q$, the smallest equivalence relation that contains $q$. Since $r \subseteq r^{s}$, $E(r) \subseteq E(r^{s})$. The relation $E(r)$ is symmetric and contains $r$, so it contains $r^{s}$ by part 1. Then $E(r)$ is an equivalence relation that contains $r^{s}$, so $E(r^{s}) \subseteq E(r)$. $\square$

The reflexive and transitive closure of $r^{s}$ is also equal to the equivalence closure of $r$. *Proof idea.* A chain of steps of $r^{s}$ read backwards is again a chain of steps of $r^{s}$, so the reflexive and transitive closure of $r^{s}$ is symmetric. It is then an equivalence relation that contains $r$, and it lies inside the equivalence closure of $r$ by part 2. So $a$ and $b$ are equivalent when a finite chain of steps of $r$, each in either direction, connects them.

### Examples

**Example (Divisibility as a set of pairs).** On $\mathbb{N}$, let $R$ be the set of pairs $(a, b)$ with $a \mid b$. Then $R \cdot R = R$: a composite step $a \mid b$, $b \mid c$ gives $a \mid c$, and $a \mid a$ gives the reverse inclusion. The inverse $R^{-1}$ is the relation "is a multiple of". The image $R(\{2\})$ is the set of even numbers, and the preimage $R^{-1}(\{12\})$ is the set $\{1, 2, 3, 4, 6, 12\}$ of the divisors of $12$.

**Example (Preimage and core differ).** Let $\alpha = \{1, 2, 3\}$, $\beta = \{x, y\}$ and $R = \{(1, x), (1, y), (2, x)\}$. Then $\mathrm{dom}\ R = \{1, 2\}$ and $\mathrm{cod}\ R = \{x, y\}$. For $t = \{x\}$, the preimage $R^{-1}(t)$ is $\{1, 2\}$, and the core $\mathrm{core}_R(t)$ is $\{2, 3\}$. The point $1$ is in the preimage but not in the core, because it is also related to $y$. The point $3$ is in the core but not in the preimage, because it is related to nothing. So $R$ is not a graph: $1$ has two outputs and $3$ has none.

**Example (Intervals of length one).** For $n \in \mathbb{Z}$, let $I_n = [n, n + 1) \subseteq \mathbb{R}$. The family $(I_n)$ is pairwise disjoint: if $x \in I_m \cap I_n$, then $m$ and $n$ are both the greatest integer at most $x$, so $m = n$. This is `Set.pairwise_disjoint_Ico_intCast`. The family of the closed intervals $[n, n + 1]$ is not pairwise disjoint, because $[0, 1]$ and $[1, 2]$ both contain $1$.

**Example (Pairwise coprime).** The numbers $2, 3, 5$ are pairwise coprime: $\gcd(2, 3) = \gcd(2, 5) = \gcd(3, 5) = 1$. The numbers $2, 3, 4$ are not, because $\gcd(2, 4) = 2$. The condition $i \neq j$ matters: $\gcd(2, 2) = 2$, so the relation "coprime" does not hold for the pair $(2, 2)$.

**Example (Comparability).** On $\mathbb{N}$, the symmetric closure of $<$ is $\neq$, because $a < b \lor b < a$ holds exactly when $a \neq b$. The symmetric closure of $\leq$ relates any two numbers, because the order is total. The relation $<$ does not hold pairwise on a type with two distinct elements $a$ and $b$, because it would give both $a < b$ and $b < a$.

### The library around it

The operations of the definitions are these declarations of `Mathlib.Basic.Rel`, `Mathlib.Logic.Pairwise` and `Mathlib.Logic.Relation`.

- `SetRel.inv`: the inverse, the preimage of `R` under the swap of coordinates, with `SetRel.mem_inv`, `SetRel.inv_inv` and `SetRel.inv_comp`.
- `SetRel.dom`: the domain, with `SetRel.mem_dom`, `SetRel.preimage_univ_right` and `SetRel.dom_inv`, which states $\mathrm{dom}(R^{-1}) = \mathrm{cod}\ R$.
- `SetRel.cod`: the codomain, with `SetRel.mem_cod`, `SetRel.cod_inv` and `SetRel.image_univ_right`, which states $R(\alpha) = \mathrm{cod}\ R$.
- `SetRel.id`: the diagonal, with `SetRel.mem_id`, `SetRel.comp_id`, `SetRel.id_comp` and `SetRel.inv_id`.
- `SetRel.comp`: the composite `R ○ S`, with `SetRel.mem_comp` and `SetRel.comp_assoc`; `SetRel.isTrans_iff_comp_subset_self` states that $R$ is transitive exactly when $R \cdot R \subseteq R$.
- `SetRel.image`: the image of a set, with `SetRel.mem_image`, `SetRel.image_comp`, `SetRel.image_union`, `SetRel.image_mono` and `SetRel.image_subset_iff`, the adjunction of the theorem.
- `SetRel.preimage`: the preimage of a set, with `SetRel.mem_preimage`, `SetRel.preimage_comp`, `SetRel.image_inv` and `SetRel.preimage_eq_image` for a symmetric relation.
- `SetRel.core`: the core of a set, with `SetRel.mem_core`, `SetRel.core_comp`, `SetRel.core_inter` and `SetRel.image_core_gc`, the adjunction as a `GaloisConnection`.
- `SetRel.restrictDomain`: the restriction of a relation to the subtype of a set $s$, a term of `SetRel s β`.
- `Function.graph`: the graph of a function, with `Function.mem_graph`, `Function.graph_comp`, `Function.graph_id`, `Function.graph_injective` and `SetRel.exists_graph_eq_iff`; `Set.image_eq`, `Set.preimage_eq` and `Set.preimage_eq_core` give part 3 of the theorem on graphs, and `Equiv.graph_inv` states that the graph of the inverse of an equivalence is the inverse of its graph.
- `Set.Pairwise`: the pairwise statement on a set, with `Pairwise.set_pairwise`, `Set.pairwise_univ`, `Set.Pairwise.mono` for a smaller set, `Set.Pairwise.imp` for a weaker relation, `Set.pairwise_insert_of_symm` for a set with one more element and `Set.injOn_iff_pairwise_ne` for injectivity on a set.
- `Relation.SymmGen`: the symmetric closure, with `Relation.SymmGen.of_rel`, `Relation.SymmGen.symm`, `Relation.symmGen_comm`, `Relation.symmGen_of_total`, `Relation.symmGen_le_eqvGen`, `Relation.eqvGen_symmGen` and `Relation.reflTransGen_symmGen`.

The module `Mathlib.Data.Set.Pairwise.Basic` has more lemmas, for example `Set.pairwise_pair` for a set of two elements and `Std.Symm.pairwise_on` for a family indexed by a linear order. The bundled form of pairwise disjointness for a family of sets is `Set.PairwiseDisjoint`. Relations as sets of pairs, with the classes `SetRel.IsRefl` and `SetRel.IsSymm`, are the language of the uniform spaces of Volume 13.

### Exercises

1. (A) Let $R = \{(1, 2), (2, 3)\}$ on $\{1, 2, 3\}$. Compute $R \cdot R$, $R^{-1}$, $\mathrm{dom}\ R$ and $\mathrm{cod}\ R$.
2. (A) Prove that $\mathrm{id}_\alpha^{-1} = \mathrm{id}_\alpha$ and that $\mathrm{core}_{\mathrm{id}}(t) = t$.
3. (B) Prove that $R(s_1 \cup s_2) = R(s_1) \cup R(s_2)$ and $\mathrm{core}_R(t_1 \cap t_2) = \mathrm{core}_R(t_1) \cap \mathrm{core}_R(t_2)$. Derive both from the adjunction of image and core.
4. (B) Find a relation $R$ and sets $s_1, s_2$ with $R(s_1 \cap s_2) \neq R(s_1) \cap R(s_2)$.
5. (B) Prove that a relation $R$ on $\alpha$ is transitive if and only if $R \cdot R \subseteq R$, and that it is symmetric if and only if $R^{-1} = R$.
6. (A) Let $e : \alpha \simeq \beta$. Prove that the graph of the inverse of $e$ is the inverse of the graph of $e$.
7. (A) Decide whether the sets $\{1, 2\}$, $\{3\}$, $\{2, 4\}$ are pairwise disjoint, and whether the numbers $4, 9, 25$ are pairwise coprime.
8. (B) Let $r$ hold pairwise on $\beta$ for the relation $(i, j) \mapsto r(f(i), f(j))$, and let $f : \beta \to \alpha$ be surjective. Prove that $r$ holds pairwise on $\alpha$.
9. (C) Let $r$ be a relation on $\alpha$. Prove directly, by induction on the steps, that the reflexive and transitive closure of the symmetric closure of $r$ is symmetric.

### Notes and history

The order of the composite in this section is the diagrammatic order of category theory, and the category of sets and relations is the usual first example of a category whose morphisms are not functions. The pairwise statement is a definition of convenience. It packs the hypothesis $i \neq j$ once, so that the many lemmas on disjoint and coprime families can share one form.

### Reference

<?reference?>
