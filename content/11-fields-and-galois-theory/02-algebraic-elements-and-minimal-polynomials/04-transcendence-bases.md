---
title: Transcendence bases
kind: theory
modules:
  - Mathlib.RingTheory.AlgebraicIndependent.Defs
  - Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
explains:
  E3: [AlgebraicIndependent, IsTranscendenceBasis.lift_cardinalMk_eq]
  E2: [AlgebraicIndependent.aevalEquiv, AlgebraicIndependent.repr, IsTranscendenceBasis.lift_cardinalMk_eq_trdeg]
  E1: auto
lower:
  AlgebraicIndependent.aevalEquiv: "the API of the definition AlgebraicIndependent: the evaluation map as an isomorphism onto its image"
  AlgebraicIndependent.repr: "the inverse of AlgebraicIndependent.aevalEquiv, the API of the definition AlgebraicIndependent"
  IsTranscendenceBasis.lift_cardinalMk_eq_trdeg: "the form of IsTranscendenceBasis.lift_cardinalMk_eq with Algebra.trdeg in place of a second basis"
families: []
requires: [V11.C01, V06.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Transcendence bases

### Overview

Section 1 divides the elements of an extension $L/K$ into algebraic and transcendental elements. An algebraic extension has no transcendental elements. A general extension has a part that is free of relations and a part that is algebraic over it. This section makes this precise and proves the theorem that Section 1 states without proof: each extension has a transcendence basis, and any two transcendence bases have the same cardinality.

The theory is parallel to the theory of bases of a vector space. Linear independence becomes algebraic independence: no nonzero polynomial relation holds between the elements. A spanning set becomes a set $S$ such that $L$ is algebraic over $K(S)$. A basis becomes a transcendence basis. The proofs also follow the linear case. The lemma of Zorn gives the existence, and an exchange argument gives the equality of the cardinalities. The common cardinality is the transcendence degree $\mathrm{trdeg}_K L$.

The key tool is one lemma: an element $t$ can be added to an algebraically independent set $S$ exactly when $t$ is transcendental over $K(S)$. With it, the maximal algebraically independent sets are the transcendence bases. The exchange lemma and the proof for infinite bases then use only this lemma and the transitivity of algebraic extensions, `Algebra.IsAlgebraic.trans` of Section 1.

Chapter 3 uses the theorem to classify the algebraically closed fields. Chapter 9 continues the theory with the transcendence degree of a tower and with the fields of rational functions.

### Definitions

In this section $K$ is a field and $L$ is an extension of $K$. For a set $S \subseteq L$, the field $K(S)$ is the subfield of $L$ that $S$ generates over $K$, and $K[S]$ is the subring that $S$ generates over $K$. For a family $x = (x_i)_{i \in I}$ of elements of $L$, the evaluation map is the $K$-algebra map

$$\operatorname{ev}_x : K[X_i : i \in I] \to L, \quad X_i \mapsto x_i.$$

Its image is $K[x_i : i \in I]$.

**Definition (Algebraic independence).** The family $(x_i)_{i \in I}$ is algebraically independent over $K$ if the evaluation map $\operatorname{ev}_x$ is injective. A set $S \subseteq L$ is algebraically independent if the family of its elements, indexed by $S$ itself, is algebraically independent. A family or a set that is not algebraically independent is algebraically dependent.

So $(x_i)$ is algebraically independent exactly when $f(x) = 0$ implies $f = 0$ for each polynomial $f$ in the variables $X_i$. Each polynomial uses only finitely many variables. So a family is algebraically independent if and only if each finite subfamily is algebraically independent. A family with one element $x$ is algebraically independent if and only if $x$ is transcendental over $K$. An algebraically independent family is injective: if $x_i = x_j$ for $i \neq j$, then $X_i - X_j$ is in the kernel. An algebraically independent family is also linearly independent over $K$, because the linear polynomials are polynomials.

::: mathlib
`AlgebraicIndependent` · `Mathlib.RingTheory.AlgebraicIndependent.Defs`

`AlgebraicIndependent R x` takes a commutative ring `R`, a commutative `R`-algebra `A` and a family `x : ι → A`. It says that `MvPolynomial.aeval x : MvPolynomial ι R →ₐ[R] A` is injective. The theorem `algebraicIndependent_iff` restates it with polynomials: each `p` with `MvPolynomial.aeval x p = 0` is $0$. For a set `s`, the form `AlgebraicIndepOn R id s` states the independence of the elements of `s`. The definition does not need a field. For a field $K$ it is the definition above.

<?decl AlgebraicIndependent?>
:::

If $x$ is algebraically independent, then $\operatorname{ev}_x$ is an isomorphism of $K[X_i : i \in I]$ onto its image $K[x_i : i \in I]$. So the subring $K[x_i]$ is a polynomial ring in the elements $x_i$, and the subfield $K(x_i)$ is a field of rational functions in them. The two maps below give the isomorphism and its inverse. They transport each fact about polynomial rings to the subalgebra that an algebraically independent family generates.

**Definition (The polynomial isomorphism).** Let $x$ be algebraically independent over $K$. The isomorphism $K[X_i : i \in I] \to K[x_i : i \in I]$ is $\operatorname{ev}_x$ with its image as the target. Its inverse is the representation map $K[x_i : i \in I] \to K[X_i : i \in I]$. It sends an element $a$ to the unique polynomial $f$ with $f(x) = a$.

The representation map is the analogue of the coordinate map of a basis: it writes an element of $K[x_i]$ as a polynomial in the $x_i$, and the polynomial is unique.

- `AlgebraicIndependent.aevalEquiv`: for `hx : AlgebraicIndependent R x`, it is the isomorphism of `R`-algebras `MvPolynomial ι R ≃ₐ[R] Algebra.adjoin R (Set.range x)` given by `MvPolynomial.aeval x`.
- `AlgebraicIndependent.repr`: for `hx : AlgebraicIndependent R x`, it is the `R`-algebra map `Algebra.adjoin R (Set.range x) →ₐ[R] MvPolynomial ι R` that inverts `hx.aevalEquiv`, and `AlgebraicIndependent.aeval_repr` says that `MvPolynomial.aeval x (hx.repr p) = p`.

**Definition (Transcendence basis).** A transcendence basis of $L/K$ is an algebraically independent set $B \subseteq L$ such that $L$ is algebraic over $K(B)$. The transcendence degree $\mathrm{trdeg}_K L$ is the cardinality of a transcendence basis.

The theorem of equal cardinalities below shows that the transcendence degree does not depend on the choice of $B$. Section 1 gives this definition with the Mathlib name `IsTranscendenceBasis`. Mathlib defines a transcendence basis as a maximal algebraically independent family. The proposition on maximal sets below shows that the two definitions agree over a field. Mathlib defines `Algebra.trdeg R A` as the supremum of the cardinalities of the algebraically independent sets of `A`.

### Theorems and proofs

All the proofs of this part rest on one lemma. It says when an algebraically independent set can grow by one element.

**Lemma (Extension by one element).** Let $S \subseteq L$ be algebraically independent over $K$ and let $t \in L$ with $t \notin S$. Then $S \cup \{t\}$ is algebraically independent if and only if $t$ is transcendental over $K(S)$.

*Proof.* Suppose that $t$ is algebraic over $K(S)$. Then $g(t) = 0$ for a nonzero polynomial $g \in K(S)[T]$. Each coefficient of $g$ is a quotient of two elements of $K[S]$. Multiply $g$ by the product of the denominators. The result is a nonzero polynomial $\sum_j a_j T^j$ with $a_j \in K[S]$ that $t$ satisfies. Each $a_j$ is $f_j(S)$ for a polynomial $f_j$ in the variables $X_s$, $s \in S$. Then $f = \sum_j f_j T^j$ is a nonzero polynomial in the variables $X_s$ and $T$, and $f$ vanishes at $(S, t)$. So $S \cup \{t\}$ is algebraically dependent. Conversely, suppose that $f$ is a nonzero polynomial in the variables $X_s$ and $T$ with $f(S, t) = 0$. Write $f = \sum_j f_j T^j$ with $f_j$ in the variables $X_s$. Some $f_j$ is nonzero, and then $f_j(S) \neq 0$ because $S$ is algebraically independent. So $\sum_j f_j(S) T^j$ is a nonzero polynomial over $K(S)$ with root $t$, and $t$ is algebraic over $K(S)$. $\square$

**Proposition (Maximal sets).** Let $B \subseteq L$ be algebraically independent over $K$. Then $B$ is a transcendence basis if and only if no algebraically independent set $B' \supseteq B$ is different from $B$.

*Proof.* Suppose that $L$ is algebraic over $K(B)$, and let $t \in L \setminus B$. Then $t$ is algebraic over $K(B)$, so $B \cup \{t\}$ is algebraically dependent by the lemma. Each set that contains $B$ and is different from $B$ contains such a set $B \cup \{t\}$, so it is dependent. Conversely, suppose that $B$ is maximal, and let $t \in L \setminus B$. The set $B \cup \{t\}$ is dependent, so $t$ is algebraic over $K(B)$ by the lemma. The elements of $B$ are in $K(B)$. So $L$ is algebraic over $K(B)$. $\square$

In Mathlib the proposition is the theorem `AlgebraicIndependent.isTranscendenceBasis_iff`. Over a ring, Mathlib uses the maximality as the definition, and `IsTranscendenceBasis.isAlgebraic` gives the other property.

**Theorem (Existence).** Let $S \subseteq L$ be algebraically independent over $K$. Then $L/K$ has a transcendence basis $B$ with $S \subseteq B$. In particular, $L/K$ has a transcendence basis.

*Proof.* Let $\mathcal{P}$ be the set of the algebraically independent sets that contain $S$, ordered by inclusion. It contains $S$, so it is not empty. Let $\mathcal{C}$ be a chain in $\mathcal{P}$ and let $U$ be the union of $\mathcal{C}$. A nonzero polynomial relation between elements of $U$ uses finitely many elements $u_1, \dots, u_n$. Each $u_k$ is in a member of $\mathcal{C}$, and $\mathcal{C}$ is a chain, so one member contains all of them. That member is independent, so the relation is not possible. So $U$ is in $\mathcal{P}$, and it is an upper bound of $\mathcal{C}$. The lemma of Zorn gives a maximal element $B$ of $\mathcal{P}$. Each algebraically independent set that contains $B$ also contains $S$, so it is in $\mathcal{P}$ and it is equal to $B$. So $B$ is a transcendence basis by the proposition. For the last claim, take for $S$ the empty set. The empty set is algebraically independent, because the evaluation map of the empty family is the inclusion $K \to L$. $\square$

In Mathlib, `exists_isTranscendenceBasis_superset` is the first claim and `exists_isTranscendenceBasis` is the second. Over a ring $R$, the empty family is algebraically independent only if `algebraMap R A` is injective, by `algebraicIndependent_empty_iff`. So `exists_isTranscendenceBasis R A` has the hypothesis `FaithfulSMul R A`.

The exchange lemma is the analogue of the exchange lemma of Steinitz for vector spaces. It compares a finite independent set with a finite set over which $L$ is algebraic.

**Lemma (Exchange).** Let $T \subseteq L$ be a finite set that is algebraically independent over $K$. Let $S \subseteq L$ be a finite set such that $L$ is algebraic over $K(S)$. Then $|T| \leq |S|$.

*Proof.* The proof is by induction on the number $|T \setminus S|$. If $T \subseteq S$, then $|T| \leq |S|$. Otherwise choose $t \in T \setminus S$. The element $t$ is algebraic over $K(S)$, so the set $S \cup \{t\}$ is algebraically dependent. If $S$ is dependent, this is clear, and if $S$ is independent, it is the lemma on extension by one element. The set $(T \cap S) \cup \{t\}$ is a subset of $T$, so it is independent. Choose a subset $D \subseteq S \setminus T$ with the least number of elements such that $(T \cap S) \cup \{t\} \cup D$ is dependent. The set $D = S \setminus T$ is a candidate, so $D$ exists, and $D$ is not empty. Choose $s \in D$ and let $E = (T \cap S) \cup \{t\} \cup (D \setminus \{s\})$. By the choice of $D$, the set $E$ is independent and $E \cup \{s\}$ is dependent, so $s$ is algebraic over $K(E)$ by the lemma. Let $S' = (S \setminus \{s\}) \cup \{t\}$. Then $E \subseteq S'$, so $s$ is algebraic over $K(S')$. So $K(S \cup \{t\}) = K(S')(s)$ is algebraic over $K(S')$. The field $L$ is algebraic over $K(S)$, so also over $K(S \cup \{t\})$. By transitivity, $L$ is algebraic over $K(S')$. The set $S'$ has $|S|$ elements. It contains $t \in T$ and it does not contain $s \notin T$, so $|T \setminus S'| = |T \setminus S| - 1$. The induction hypothesis for $S'$ gives $|T| \leq |S'| = |S|$. $\square$

**Theorem (Equal cardinality of transcendence bases).** Let $B$ and $B'$ be transcendence bases of $L/K$. Then $|B| = |B'|$.

*Proof.* First suppose that $B$ is finite. Each finite subset of $B'$ is algebraically independent, and $L$ is algebraic over $K(B)$. So each finite subset of $B'$ has at most $|B|$ elements by the exchange lemma. So $B'$ is finite and $|B'| \leq |B|$. The exchange lemma with the roles of $B$ and $B'$ exchanged gives $|B| \leq |B'|$. In the same way, if $B'$ is finite, then $B$ is finite and $|B| = |B'|$.

Now suppose that $B$ and $B'$ are both infinite. Let $b' \in B'$. The element $b'$ is algebraic over $K(B)$, so it is a root of a nonzero polynomial with finitely many coefficients in $K(B)$. Each coefficient is a quotient of two polynomials in finitely many elements of $B$. So there is a finite set $F_{b'} \subseteq B$ such that $b'$ is algebraic over $K(F_{b'})$. Let $B_0 = \bigcup_{b' \in B'} F_{b'}$. Each $b' \in B'$ is algebraic over $K(B_0)$. So $K(B_0)(B')$ is algebraic over $K(B_0)$, by Section 1. The field $L$ is algebraic over $K(B')$, so also over $K(B_0)(B')$. By transitivity, $L$ is algebraic over $K(B_0)$. Suppose that $b \in B \setminus B_0$. Then $b$ is algebraic over $K(B_0)$, so $B_0 \cup \{b\}$ is algebraically dependent by the lemma on extension by one element. But $B_0 \cup \{b\}$ is a subset of $B$, a contradiction. So $B = B_0$. The set $B_0$ is a union of $|B'|$ finite sets, so $|B| \leq |B'| \cdot \aleph_0 = |B'|$, because $B'$ is infinite. The same argument with $B$ and $B'$ exchanged gives $|B'| \leq |B|$. So $|B| = |B'|$ by the theorem of Cantor, Schröder and Bernstein. $\square$

::: mathlib
`IsTranscendenceBasis.lift_cardinalMk_eq` · `Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis`

The theorem takes two transcendence bases `x : ι → A` and `y : ι' → A` over `R`, with `Nontrivial R` and `NoZeroDivisors A`. It states `Cardinal.lift.{u'} #ι = Cardinal.lift.{u} #ι'`. The index types `ι` and `ι'` can be in different universes, and `Cardinal.lift` moves the two cardinals into one universe. When the two index types are in the same universe, `IsTranscendenceBasis.cardinalMk_eq` gives `#ι = #ι'`. The theorem holds for a domain `A` over a ring `R`, not only for fields. The Mathlib docstring says that it can fail when `A` is not a domain. The Mathlib proof does not use the exchange lemma above. It compares each transcendence basis with `Algebra.trdeg R A`.

<?decl IsTranscendenceBasis.lift_cardinalMk_eq?>
:::

**Corollary (The transcendence degree).** Each transcendence basis of $L/K$ has cardinality $\mathrm{trdeg}_K L$, the supremum of the cardinalities of the algebraically independent subsets of $L$.

*Proof.* Let $B$ be a transcendence basis and let $T$ be an algebraically independent set. The existence theorem gives a transcendence basis $B' \supseteq T$. Then $|T| \leq |B'| = |B|$ by the theorem. So $|B|$ is an upper bound of the cardinalities, and $B$ itself has this cardinality. $\square$

### Examples

**Example (Variables).** Let $L = K(X_1, \dots, X_n)$ be the field of rational functions in $n$ variables. The evaluation map at $(X_1, \dots, X_n)$ is the inclusion $K[X_1, \dots, X_n] \to L$, so it is injective. So the family $(X_1, \dots, X_n)$ is algebraically independent. The field $L$ is $K(X_1, \dots, X_n)$ itself, so the family is a transcendence basis and $\mathrm{trdeg}_K L = n$. In Mathlib, `MvPolynomial.algebraicIndependent_X` gives the independence, `IsTranscendenceBasis.mvPolynomial` gives the basis of the polynomial ring, and `MvPolynomial.trdeg_of_isDomain` gives the degree.

**Example (A dependent pair).** In $K(X)$, the elements $X$ and $X^2$ are linearly independent over $K$. They are algebraically dependent, because the nonzero polynomial $Y_1^2 - Y_2$ vanishes at $(X, X^2)$. So linear independence does not imply algebraic independence. In fact any two elements of $K(X)$ are algebraically dependent, because $\mathrm{trdeg}_K K(X) = 1$ by the theorem and the corollary.

**Example (Two bases of one field).** In $K(X)$, the set $\{X\}$ is a transcendence basis. The set $\{X^2\}$ is also a transcendence basis. The element $X^2$ is transcendental over $K$, because a relation $f(X^2) = 0$ is a relation for $X$. The element $X$ is a root of $T^2 - X^2$ over $K(X^2)$, so $K(X)$ is algebraic over $K(X^2)$. Both bases have one element, as the theorem requires. The field $K(X^2)$ is a proper subfield of $K(X)$. So a transcendence basis $B$ does not determine $L$ as $K(B)$, in contrast to a basis of a vector space. Mathlib states the degree of the polynomial ring as `Polynomial.trdeg_of_isDomain`.

**Example (Algebraic extensions).** If $L/K$ is algebraic, then the empty set is a transcendence basis, because $K(\text{empty set}) = K$. So $\mathrm{trdeg}_K L = 0$. Conversely, if $\mathrm{trdeg}_K L = 0$, then the empty set is a transcendence basis, and $L$ is algebraic over $K$. Mathlib states this as `trdeg_eq_zero_iff`.

**Example (The complex numbers).** Let $B$ be a transcendence basis of $\mathbb{C}/\mathbb{Q}$. Each element of $\mathbb{Q}(B)$ is a quotient of two polynomials with rational coefficients in finitely many elements of $B$. So $|\mathbb{Q}(B)| \leq \max(|B|, \aleph_0)$. The field $\mathbb{C}$ is algebraic over $\mathbb{Q}(B)$, so $|\mathbb{C}| \leq \max(|\mathbb{Q}(B)|, \aleph_0)$ by `Algebra.IsAlgebraic.cardinalMk_le_max` of Section 1. The field $\mathbb{C}$ is not countable, so $B$ is infinite and $|B| = |\mathbb{C}|$. So $\mathrm{trdeg}_{\mathbb{Q}} \mathbb{C} = |\mathbb{C}|$. Chapter 3 uses this computation to classify the algebraically closed fields.

### The library around it

The isomorphism of an algebraically independent family with a polynomial ring has its own API. `AlgebraicIndependent.algebraMap_aevalEquiv` says that the isomorphism `hx.aevalEquiv` followed by the inclusion into `A` is `MvPolynomial.aeval x`. `AlgebraicIndependent.aeval_repr` says that `hx.repr` is a right inverse of the evaluation, and `AlgebraicIndependent.repr_ker` says that its kernel is $0$.

The first properties of the definition are `AlgebraicIndependent.injective` (with `Nontrivial R`), `AlgebraicIndependent.linearIndependent` and `AlgebraicIndependent.transcendental`, which says that each member of the family is transcendental. `algebraicIndependent_singleton_iff` gives the converse for one element. `algebraicIndependent_iff_injective_aeval` is the definition as a theorem.

For transcendence bases, `exists_isTranscendenceBasis_superset` extends an independent set, and `exists_isTranscendenceBasis_subset` finds a basis inside a set over which `A` is algebraic, as in Exercise 5. Over a field, `IsTranscendenceBasis.isAlgebraic_field` says that `E` is algebraic over the intermediate field `IntermediateField.adjoin F (Set.range x)`.

- `IsTranscendenceBasis.lift_cardinalMk_eq_trdeg`: for a transcendence basis `x : ι → A` of a domain `A` over a nontrivial ring `R`, it states `Cardinal.lift.{w} #ι = Cardinal.lift.{u} (Algebra.trdeg R A)`.

Chapter 9 continues with the API: `IsTranscendenceBasis.lift_cardinalMk_eq_max_lift` computes the cardinality of a domain from a transcendence basis, as in the last example.

### Exercises

1. (A) Find a nonzero polynomial $f$ in two variables over $K$ with $f(X^2, X^3) = 0$ in $K(X)$.
2. (A) Prove the remarks after the definition: an algebraically independent family is injective and linearly independent over $K$, and a family with one element $x$ is algebraically independent if and only if $x$ is transcendental.
3. (B) Suppose that $\mathrm{trdeg}_K L = n$ is finite. Show that each algebraically independent set with $n$ elements is a transcendence basis. Show that each set $S$ with $n$ elements such that $L$ is algebraic over $K(S)$ is a transcendence basis.
4. (B) Show that $\{X + Y, XY\}$ is a transcendence basis of $K(X, Y)/K$. Use the polynomial $T^2 - (X + Y) T + XY$ and Exercise 3.
5. (B) Let $S \subseteq L$ be a set such that $L$ is algebraic over $K(S)$. Show that $S$ contains a transcendence basis of $L/K$. Apply the lemma of Zorn to the algebraically independent subsets of $S$.
6. (C) Let $K \subseteq L \subseteq M$ be fields. Let $B$ be a transcendence basis of $L/K$ and $C$ a transcendence basis of $M/L$. Show that $B \cup C$ is a transcendence basis of $M/K$, and deduce $\mathrm{trdeg}_K M = \mathrm{trdeg}_K L + \mathrm{trdeg}_L M$.
7. (C) Let $L$ be an infinite extension field of $K$. Show that $|L| = \max(|K|, \mathrm{trdeg}_K L, \aleph_0)$. Use the method of the example on the complex numbers.

### Notes and history

Algebraic dependence and linear dependence satisfy the same exchange property. Both are examples of a matroid, and the proofs of this section are the proofs for bases of vector spaces with the lemma on extension by one element in place of its linear form. The theory is in Lang, Algebra, Chapter VIII, Section 1, and in the Stacks project, Tag 030D. Over a ring that is not a domain, two transcendence bases can have different cardinalities, so the Mathlib theorem has the hypothesis `NoZeroDivisors A`.

### Reference

<?reference?>
