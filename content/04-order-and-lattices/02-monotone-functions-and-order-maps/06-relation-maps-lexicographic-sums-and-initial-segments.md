---
title: Relation maps, lexicographic sums and initial segments
kind: theory
modules:
  - Mathlib.Order.RelIso.Basic
  - Mathlib.Order.Hom.Basic
  - Mathlib.Order.Hom.Lex
  - Mathlib.Order.InitialSeg
explains:
  E3: [InitialSeg]
  E2: [RelHom, RelHom.toOrderHom, RelIso.sumLexCongr, RelIso.prodLexCongr, OrderIso.sumLexIioIci, OrderIso.sumLexIicIoi, Prod.Lex.prodUnique, Prod.Lex.uniqueProd]
  E1: auto
lower:
  RelHom: "the relation form of OrderHom, used mainly through RelEmbedding and RelIso"
  RelHom.toOrderHom: "a one line passage from RelHom for the strict order to OrderHom"
  RelIso.sumLexCongr: "a routine compatibility of RelIso with the lexicographic sum"
  RelIso.prodLexCongr: "a routine compatibility of RelIso with the lexicographic product"
  OrderIso.sumLexIioIci: "a cut of a linear order at a point, an example of OrderIso"
  OrderIso.sumLexIicIoi: "the form of OrderIso.sumLexIioIci with the point in the left part"
  Prod.Lex.prodUnique: "the unit law of the lexicographic product on the right, an example of OrderIso"
  Prod.Lex.uniqueProd: "the unit law of the lexicographic product on the left, an example of OrderIso"
families: []
requires: [V04.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Relation maps, lexicographic sums and initial segments

### Overview

Section 2 defined the order maps for the relation $\le$ and named their general forms, the relation embeddings and the relation isomorphisms. This section first completes this family with the relation homomorphisms. Then it applies the relation maps to the lexicographic sum $\alpha \oplus_\ell \beta$ and the lexicographic product $\alpha \times_\ell \beta$ of Chapter 1, Section 12. An isomorphism of the parts gives an isomorphism of the lexicographic sums and products, a linear order is the lexicographic sum of its two parts at a cut, and a factor with one element can be removed from a lexicographic product.

The last part defines the initial segments. An initial segment is a relation embedding whose range is closed downwards. The main theorem says that between two well-orders there is at most one initial segment. This rigidity is the reason why the order types of well-orders, the ordinals, are well behaved. Section 3 gives the rest of the library on initial segments and principal segments.

### Definitions

In this section $r$ is a relation on a type $\alpha$, $s$ is a relation on $\beta$, and $t$ is a relation on $\gamma$.

**Definition (Relation homomorphism).** A *relation homomorphism* from $r$ to $s$ is a function $f : \alpha \to \beta$ such that $r(a, b)$ implies $s(f(a), f(b))$ for all $a, b \in \alpha$.

A relation homomorphism only keeps the relation. A relation embedding of Section 2 also reflects it and is injective. For $r = {\le}$ and $s = {\le}$, a relation homomorphism is a monotone map. For $r = {<}$ and $s = {<}$, it is a strictly monotone map.

::: mathlib
`RelHom` · `Mathlib.Order.RelIso.Basic`

The structure `RelHom r s`, with the notation `r →r s`, has the fields `toFun` and `map_rel'`, and `RelHom.map_rel` restates the field. The identity is `RelHom.id r` and the composite is `RelHom.comp`. The order homomorphisms correspond to the relation homomorphisms for `≤` by `OrderHom.equivRelHom`.

<?decl RelHom?>
:::

The lexicographic sum and product exist for any two relations. On $\alpha \oplus \beta$, the *lexicographic sum* $r \oplus_\ell s$ relates $a$ to $a'$ when $r(a, a')$, relates $b$ to $b'$ when $s(b, b')$, relates each element of $\alpha$ to each element of $\beta$, and relates no element of $\beta$ to an element of $\alpha$. On $\alpha \times \beta$, the *lexicographic product* $r \times_\ell s$ relates $(a, b)$ to $(a', b')$ when $r(a, a')$, or when $a = a'$ and $s(b, b')$. For orders these are the relations $<$ of $\alpha \oplus_\ell \beta$ and of $\alpha \times_\ell \beta$ in Chapter 1, Section 12. For $\le$ the lexicographic product reads $(a, b) \le (a', b')$ if $a < a'$, or $a = a'$ and $b \le b'$.

**Definition (Initial segment).** An *initial segment* from $r$ to $s$ is a relation embedding $f$ from $r$ to $s$ such that for all $a \in \alpha$ and $b \in \beta$,
$$s(b, f(a)) \implies b = f(c) \text{ for some } c \in \alpha.$$
For orders, an initial segment from $\alpha$ to $\beta$ is an initial segment for the strict orders $<$ of $\alpha$ and of $\beta$.

::: mathlib
`InitialSeg` · `Mathlib.Order.InitialSeg`

The structure `InitialSeg r s`, with the notation `r ≼i s`, extends the relation embeddings `r ↪r s` with the field `mem_range_of_rel'`, which `InitialSeg.mem_range_of_rel` restates. For orders, `α ≤i β` is the notation for `InitialSeg` with the two relations `<`. The lemma `InitialSeg.eq` is the uniqueness theorem below.

<?decl InitialSeg?>
:::

An embedding keeps the shape of $\alpha$ inside $\beta$. An initial segment also puts this copy at the bottom of $\beta$, with no element of $\beta$ below it or inside its gaps. The first properties are these.

1. The identity of $\alpha$ is an initial segment from $r$ to $r$, and each relation isomorphism is an initial segment.
2. If $f$ is an initial segment from $r$ to $s$ and $g$ is one from $s$ to $t$, then $g \circ f$ is an initial segment from $r$ to $t$.
3. For orders, the range of an initial segment $f$ from $\alpha$ to $\beta$ is a lower set of $\beta$ when $\beta$ is a partial order.
4. The inclusion $a \mapsto a$ of $\alpha$ into $\alpha \oplus \beta$ is an initial segment from $r$ to $r \oplus_\ell s$.

For 1, a relation isomorphism is surjective, so each $b$ is in its range. For 2, the composite of two relation embeddings is a relation embedding, by the proof of the composition theorem of Section 2. If $t(x, g(f(a)))$, then $x = g(y)$ for some $y$, since $g$ is an initial segment. Then $t(g(y), g(f(a)))$ gives $s(y, f(a))$, so $y = f(c)$ for some $c$, and $x = g(f(c))$. For 3, let $b \le f(a)$. Then $b = f(a)$ or $b < f(a)$, and in both cases $b$ is in the range. For 4, the inclusion is injective, and $r \oplus_\ell s$ relates two elements of $\alpha$ exactly when $r$ does. If $(r \oplus_\ell s)(x, a)$ for an element $a$ of $\alpha$, then $x$ is not in $\beta$, because no element of $\beta$ is related to an element of $\alpha$. So $x$ is in the range.

### Theorems and proofs

**Proposition (Strictly monotone maps are monotone).** Let $\alpha$ be a partial order and $\beta$ a preorder. A relation homomorphism $f$ from $<$ on $\alpha$ to $<$ on $\beta$ is monotone.

*Proof.* Let $a \le b$ in $\alpha$. In a partial order, $a < b$ or $a = b$. In the first case $f(a) < f(b)$, so $f(a) \le f(b)$. In the second case $f(a) = f(b)$. $\square$

::: mathlib
`RelHom.toOrderHom` · `Mathlib.Order.Hom.Basic`

The map `RelHom.toOrderHom` sends `f : (· < ·) →r (· < ·)` to an element of `α →o β`, and `RelHom.toOrderHom_coe` says that the function does not change.

<?decl RelHom.toOrderHom?>
:::

**Proposition (Isomorphic parts give isomorphic sums and products).** Let $e_1$ be a relation isomorphism from $r_1$ on $\alpha_1$ to $s_1$ on $\beta_1$, and $e_2$ one from $r_2$ on $\alpha_2$ to $s_2$ on $\beta_2$. Then $e_1 \oplus e_2$, which applies $e_1$ on $\alpha_1$ and $e_2$ on $\alpha_2$, is a relation isomorphism from $r_1 \oplus_\ell r_2$ to $s_1 \oplus_\ell s_2$. The map $e_1 \times e_2$, $(a, b) \mapsto (e_1(a), e_2(b))$, is a relation isomorphism from $r_1 \times_\ell r_2$ to $s_1 \times_\ell s_2$.

*Proof.* Both maps are bijections, with inverses $e_1^{-1} \oplus e_2^{-1}$ and $e_1^{-1} \times e_2^{-1}$. For the sum, check the four cases of the definition. Two elements of $\alpha_1$ are related by $r_1$ if and only if their images are related by $s_1$, and the same holds in $\alpha_2$. An element of $\alpha_1$ and an element of $\alpha_2$ stay in the left and the right part, so the relation between them holds in one direction and fails in the other, before and after the map. For the product, $r_1(a, a')$ is equivalent to $s_1(e_1(a), e_1(a'))$. Since $e_1$ is injective, $a = a'$ is equivalent to $e_1(a) = e_1(a')$, and $r_2(b, b')$ is equivalent to $s_2(e_2(b), e_2(b'))$. So the two clauses of $r_1 \times_\ell r_2$ correspond to the two clauses of $s_1 \times_\ell s_2$. $\square$

::: mathlib
`RelIso.sumLexCongr` · `Mathlib.Order.RelIso.Basic`

For `e₁ : r₁ ≃r s₁` and `e₂ : r₂ ≃r s₂`, `RelIso.sumLexCongr e₁ e₂` is the isomorphism of the lexicographic sums of the relations. Its bijection is `Equiv.sumCongr`. The form for products is `RelIso.prodLexCongr`, with the bijection `Equiv.prodCongr`.

<?decl RelIso.sumLexCongr?>
:::

**Proposition (A linear order is the sum of its parts at a cut).** Let $\alpha$ be a linear order and $x \in \alpha$. The map that sends each element of $(-\infty, x)$ and each element of $[x, \infty)$ to itself is an order isomorphism
$$(-\infty, x) \oplus_\ell [x, \infty) \simeq_o \alpha.$$
The same holds for $(-\infty, x] \oplus_\ell (x, \infty)$.

*Proof.* Each $y \in \alpha$ satisfies exactly one of $y < x$ and $x \le y$, so the map is a bijection. Two elements of the same part compare in the part as they compare in $\alpha$. Let $a < x$ and $x \le b$. In the lexicographic sum $a$ is below $b$, and in $\alpha$, $a < x \le b$ gives $a \le b$. In the lexicographic sum $b$ is not below $a$, and in $\alpha$, $b \le a$ would give $x \le a < x$. So the map keeps and reflects $\le$. The second form is the same proof with the cases $y \le x$ and $x < y$. $\square$

::: mathlib
`OrderIso.sumLexIioIci` · `Mathlib.Order.Hom.Lex`

The term `OrderIso.sumLexIioIci x` has type `↑(Set.Iio x) ⊕ₗ ↑(Set.Ici x) ≃o α`. The lemmas `OrderIso.sumLexIioIci_symm_apply_of_lt` and `OrderIso.sumLexIioIci_symm_apply_of_ge` compute the inverse in the two cases.

<?decl OrderIso.sumLexIioIci?>
:::

**Proposition (A factor with one element).** Let $\alpha$ be a partial order and $\beta$ an order with one element. Then $(a, b) \mapsto a$ is an order isomorphism $\alpha \times_\ell \beta \simeq_o \alpha$. If $\alpha$ is a preorder with one element and $\beta$ is any order, then $(a, b) \mapsto b$ is an order isomorphism $\alpha \times_\ell \beta \simeq_o \beta$.

*Proof.* Both maps are bijections, because the other factor has one element. In the first case, $b = b'$ and $b \le b'$ always hold. So $(a, b) \le (a', b')$ means $a < a'$ or $a = a'$, which is $a \le a'$ in a partial order. In the second case, $a = a'$ always holds and $a < a'$ never holds, because $<$ is irreflexive. So $(a, b) \le (a', b')$ means $b \le b'$. $\square$

::: mathlib
`Prod.Lex.prodUnique` · `Mathlib.Order.Hom.Lex`

The term `Prod.Lex.prodUnique α β : Lex (α × β) ≃o α` needs `[PartialOrder α]`, `[Preorder β]` and `[Unique β]`, and `Prod.Lex.prodUnique_apply` gives `(ofLex x).1`. The partial order on $\alpha$ is the hypothesis of the proof.

<?decl Prod.Lex.prodUnique?>
:::

**Theorem (Uniqueness of initial segments).** Let $s$ be a well-order on $\beta$, and let $f$ and $g$ be initial segments from $r$ to $s$. Then $f(a) = g(a)$ for each $a \in \alpha$.

*Proof.* First, $r$ is well-founded. Indeed, a nonempty set $A \subseteq \alpha$ has an image $f(A)$ with an $s$-minimal element $f(a)$, and then $a$ is $r$-minimal in $A$, since $r(c, a)$ would give $s(f(c), f(a))$. So the induction principle for well-founded relations of Chapter 1, Section 3 applies to $r$. Let $a \in \alpha$ and assume that $f(c) = g(c)$ for each $c$ with $r(c, a)$. Let $b \in \beta$ with $s(b, f(a))$. Since $f$ is an initial segment, $b = f(c)$ for some $c$. Since $f$ reflects the relation, $s(f(c), f(a))$ gives $r(c, a)$. So $b = f(c) = g(c)$, and $r(c, a)$ gives $s(g(c), g(a))$, that is $s(b, g(a))$. By the same argument with $f$ and $g$ exchanged, $s(b, g(a))$ gives $s(b, f(a))$. So $f(a)$ and $g(a)$ have the same predecessors for $s$. If $s(f(a), g(a))$, then $f(a)$ is a predecessor of $g(a)$, hence of $f(a)$, and $s(f(a), f(a))$ contradicts the irreflexivity of $s$. In the same way $s(g(a), f(a))$ is impossible. A well-order is trichotomous, so $f(a) = g(a)$. $\square$

**Corollary (Rigidity of well-orders).** Let $s$ be a well-order on $\beta$. The only initial segment from $s$ to $s$ is the identity. In particular the only order isomorphism of a well-ordered set onto itself is the identity.

*Proof.* The identity is an initial segment. By the theorem, each initial segment from $s$ to $s$ agrees with it at each point. An order isomorphism is an initial segment by property 1. $\square$

### Examples

**Example (Initial segments of the natural numbers).** Let $n \in \mathbb{N}$. The inclusion of $\{0, 1, \ldots, n - 1\}$ into $\mathbb{N}$ is an initial segment: if $m < k$ with $k < n$, then $m < n$, so $m$ is in the range. The map $k \mapsto 2k$ from $\mathbb{N}$ to $\mathbb{N}$ is an order embedding but not an initial segment: $1 < 2$, where $2$ is the image of $1$, and $1$ is not in the range. By the uniqueness theorem, the inclusion is the only initial segment from $\{0, \ldots, n - 1\}$ to $\mathbb{N}$, and the identity is the only one from $\mathbb{N}$ to $\mathbb{N}$.

**Example (Two copies of the natural numbers).** Let $\beta = \mathbb{N} \oplus_\ell \mathbb{N}$, the order of two copies of $\mathbb{N}$, one after the other. By property 4, the inclusion of $\mathbb{N}$ as the left part is an initial segment. The inclusion as the right part is an order embedding, but it is not an initial segment: the element $0$ of the left part is below the image of $0$, and it is not in the range. So an order embedding into a well-order need not be an initial segment, even when its range is cofinal.

**Counterexample (The integers).** On $\mathbb{Z}$, the map $n \mapsto n + 1$ is an order isomorphism, so it is an initial segment from $\mathbb{Z}$ to $\mathbb{Z}$, and it is not the identity. The uniqueness theorem does not apply, because $<$ on $\mathbb{Z}$ is not well-founded: the set $\mathbb{Z}$ has no least element.

**Example (Cutting the rationals).** For $\alpha = \mathbb{Q}$ and $x = 0$, the cut gives $\mathbb{Q} \simeq_o (-\infty, 0) \oplus_\ell [0, \infty)$, with the parts of the negative and of the nonnegative rationals. The other cut gives $\mathbb{Q} \simeq_o (-\infty, 0] \oplus_\ell (0, \infty)$. The first left part has no greatest element and the second one has one, so the two decompositions are different, but both sums are isomorphic to $\mathbb{Q}$.

### The library around it

- `RelIso.prodLexCongr`: the relation isomorphism of the lexicographic products of two pairs of isomorphic relations, from the proposition on sums and products.
- `OrderIso.sumLexIicIoi`: the isomorphism `↑(Set.Iic x) ⊕ₗ ↑(Set.Ioi x) ≃o α`, the second form of the cut.
- `Prod.Lex.uniqueProd`: the isomorphism `Lex (α × β) ≃o β` for an `α` with one element, the second form of the proposition on a factor with one element.

The module `Mathlib.Order.Hom.Lex` also has `Prod.Lex.prodLexAssoc`, the associativity of the lexicographic product, and `Prod.Lex.sumLexProdLexDistrib`, the distributivity of a lexicographic product over a lexicographic sum. The module `Mathlib.Order.RelIso.Basic` has `RelHom.injective_of_increasing`: a relation homomorphism from a trichotomous relation to an irreflexive one is injective. The proof that $r$ is well-founded in the uniqueness theorem is `RelHomClass.wellFounded`. For initial segments, `InitialSeg.leAdd` is property 4, `InitialSeg.refl` and `InitialSeg.trans` are properties 1 and 2, `InitialSeg.isLowerSet_range` is property 3, and the instance `InitialSeg.instSubsingletonOfIsWellOrder` is the uniqueness theorem as a statement about the type `InitialSeg r s`. Section 3 continues with the principal segments and the comparison of two well-orders.

### Exercises

1. (A) Show that a relation homomorphism from $\le$ to $\le$ is the same as a monotone map, and find a monotone map $\mathbb{N} \to \mathbb{N}$ that is not a relation homomorphism from $<$ to $<$.
2. (A) Write $\{0, 1, 2, 3, 4\}$ as a lexicographic sum at the cut $x = 2$ in the two ways of the proposition on cuts.
3. (B) Show that the proposition on a factor with one element fails for a preorder $\alpha$ that is not a partial order. *Hint:* take $\alpha = \{a, a'\}$ with $a \le a'$ and $a' \le a$.
4. (B) Show that each initial segment from $\mathbb{N}$ to a well-order $\beta$ has as range either all of $\beta$ or the set of the elements below some $t \in \beta$.
5. (B) Let $f$ be an initial segment from $r$ to $s$, where $s$ is a well-order. Show that $f(a)$ is the least element $b$ of $\beta$ with $s(f(c), b)$ for each $c$ with $r(c, a)$.
6. (C) Let $\alpha$ and $\beta$ be well-orders with initial segments from $\alpha$ to $\beta$ and from $\beta$ to $\alpha$. Show that $\alpha$ and $\beta$ are order isomorphic. *Hint:* the two composites are initial segments of a well-order into itself.

### Notes and history

The uniqueness theorem is the first step of the comparison theory of well-orders. With the comparison theorem of Section 3, it shows that the order types of well-orders are linearly ordered by the existence of an initial segment. This is the order of the ordinals. The lexicographic sum and product of well-orders are well-orders, and they give the sum and the product of ordinals.

### Reference

<?reference?>
