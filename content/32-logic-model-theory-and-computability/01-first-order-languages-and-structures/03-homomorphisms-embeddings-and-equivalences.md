---
title: Homomorphisms, embeddings and equivalences
kind: theory
modules:
  - Mathlib.ModelTheory.Basic
  - Mathlib.ModelTheory.Substructures
  - Mathlib.ModelTheory.Bundled
explains:
  E3: [FirstOrder.Language.Hom, FirstOrder.Language.Embedding, FirstOrder.Language.Equiv]
  E2: [FirstOrder.Language.Hom.domRestrict, FirstOrder.Language.Hom.codRestrict, FirstOrder.Language.Embedding.domRestrict, FirstOrder.Language.Embedding.codRestrict, FirstOrder.Language.Substructure.inclusion, FirstOrder.Language.Substructure.map, FirstOrder.Language.Substructure.comap, FirstOrder.Language.Hom.range, FirstOrder.Language.equivSetoid]
  E1: auto
lower:
  FirstOrder.Language.Hom.domRestrict: "the composite of a FirstOrder.Language.Hom with the inclusion of a substructure"
  FirstOrder.Language.Hom.codRestrict: "a FirstOrder.Language.Hom with a smaller codomain that contains its range"
  FirstOrder.Language.Embedding.domRestrict: "the form of FirstOrder.Language.Hom.domRestrict for a FirstOrder.Language.Embedding"
  FirstOrder.Language.Embedding.codRestrict: "the form of FirstOrder.Language.Hom.codRestrict for a FirstOrder.Language.Embedding"
  FirstOrder.Language.Substructure.inclusion: "the inclusion of nested substructures, built with FirstOrder.Language.Embedding.codRestrict"
  FirstOrder.Language.Substructure.map: "the image of a substructure under a FirstOrder.Language.Hom, a support construction"
  FirstOrder.Language.Substructure.comap: "the preimage of a substructure under a FirstOrder.Language.Hom, adjoint to FirstOrder.Language.Substructure.map"
  FirstOrder.Language.Hom.range: "the image of the top substructure under FirstOrder.Language.Substructure.map"
  FirstOrder.Language.equivSetoid: "an instance that packages the composition and inverse of FirstOrder.Language.Equiv"
families: []
requires: [V01.C02, V01.C03, V04.C04, V04.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Homomorphisms, embeddings and equivalences

### Overview

Section 2 defined structures and their substructures. This section studies the maps between structures. Three kinds of maps occur in model theory. A homomorphism preserves the functions and the relations. An embedding is an injective homomorphism that also reflects the relations, so it identifies its domain with a substructure of its codomain. An equivalence is a bijective embedding, and it is the notion of isomorphism for structures.

The three kinds of maps are closed under composition, and each contains the identity maps. The inverse of an equivalence is an equivalence, so "there is an equivalence $M \to N$" is an equivalence relation on structures. In a language without relation symbols, such as the language of groups or of rings, each injective homomorphism is an embedding. In a language with relation symbols this fails, and the examples show why.

The section then connects maps with substructures. A homomorphism sends a substructure to a substructure, and its preimage of a substructure is a substructure. A map can be restricted to a substructure of its domain, and its codomain can be cut down to a substructure that contains its range. An embedding is an equivalence onto its range. The theorems of Section 2 about formulas use these maps, and Chapter 2 uses them for elementary maps and for the back-and-forth method.

### Definitions

Fix a language $L$ and two $L$-structures $M$ and $N$. For a function $h : M \to N$ and a tuple $x : \mathrm{Fin}\, n \to M$, the tuple $h \circ x$ applies $h$ to each entry.

**Definition (Homomorphism).** A homomorphism $h : M \to N$ is a function such that $$h(f^M(x)) = f^N(h \circ x) \quad \text{and} \quad R^M(x) \Rightarrow R^N(h \circ x)$$ for each $n$, each function symbol $f \in F_n$, each relation symbol $R \in R_n$ and each tuple $x : \mathrm{Fin}\, n \to M$.

::: mathlib
`FirstOrder.Language.Hom` · `Mathlib.ModelTheory.Basic`

The structure `L.Hom M N`, with the notation `M →[L] N`, has the fields `toFun`, `map_fun'` and `map_rel'`, and the lemmas `Hom.map_fun` and `Hom.map_rel` state the two conditions. A homomorphism coerces to a function, and `Hom.comp` and `Hom.id` give composition and identities.

<?decl FirstOrder.Language.Hom?>
:::

A homomorphism carries the structure of $M$ forward. It preserves each atomic formula, because it commutes with the values of terms (the first lemma of Section 2). It need not reflect a relation, and it need not be injective.

**Definition (Embedding).** An embedding $g : M \to N$ is an injective function such that $$g(f^M(x)) = f^N(g \circ x) \quad \text{and} \quad R^M(x) \Leftrightarrow R^N(g \circ x)$$ for each function symbol $f$, each relation symbol $R$ and each tuple $x$ of the right arity.

::: mathlib
`FirstOrder.Language.Embedding` · `Mathlib.ModelTheory.Basic`

The structure `L.Embedding M N`, with the notation `M ↪[L] N`, extends the type `M ↪ N` of injective functions with the fields `map_fun'` and `map_rel'`. Here `map_rel'` is the equivalence `RelMap r (g ∘ x) ↔ RelMap r x`. `Embedding.toHom` forgets the injectivity and the reflection, and `Embedding.comp` and `Embedding.refl` give composition and identities.

<?decl FirstOrder.Language.Embedding?>
:::

An embedding makes $M$ a copy of a part of $N$. Each embedding is a homomorphism, since the implication $R^M(x) \Rightarrow R^N(g \circ x)$ is half of the equivalence. The inclusion of a substructure $S \subseteq M$ is an embedding, by the definition of the induced structure on $S$. An embedding preserves and reflects each quantifier-free formula, by the proposition on embeddings in Section 2.

**Definition (Equivalence).** An equivalence $e : M \to N$ is a bijective function that satisfies the conditions of an embedding. Two structures are equivalent if there is an equivalence between them.

::: mathlib
`FirstOrder.Language.Equiv` · `Mathlib.ModelTheory.Basic`

The structure `L.Equiv M N`, with the notation `M ≃[L] N`, extends the type `M ≃ N` of bijections with the same two fields as an embedding. `Equiv.symm`, `Equiv.comp` and `Equiv.refl` give inverses, composites and identities, and `Equiv.toEmbedding` and `Equiv.toHom` forget structure.

<?decl FirstOrder.Language.Equiv?>
:::

An equivalence is the isomorphism of structures. Mathlib uses the word equivalence, as for the type `M ≃ N` of bijections. An equivalence preserves each formula and each sentence, by the theorem of Section 2, so equivalent structures are elementarily equivalent. The converse fails, as Chapter 2 shows with the Löwenheim-Skolem theorems.

**Definition (Image, preimage and range).** Let $h : M \to N$ be a homomorphism. For a substructure $S$ of $M$, the image $h(S)$ is the substructure of $N$ with the set $\{ h(a) : a \in S \}$. For a substructure $T$ of $N$, the preimage $h^{-1}(T)$ is the substructure of $M$ with the set $\{ a : h(a) \in T \}$. The range of $h$ is the image $h(M)$ of the top substructure.

The proposition below shows that these sets are substructures. Mathlib writes `Substructure.map h S`, `Substructure.comap h T` and `Hom.range h`.

**Definition (Restrictions and inclusions).** Let $h : M \to N$ be a homomorphism, $S$ a substructure of $M$ and $T$ a substructure of $N$. The domain restriction $h|_S : S \to N$ is the composite of $h$ with the inclusion $S \to M$. If $h(a) \in T$ for each $a \in M$, the codomain restriction $h^T : M \to T$ sends $a$ to $h(a)$, seen as an element of $T$. If $S \le T$ are substructures of $M$, the inclusion $S \to T$ sends $a \in S$ to $a$, seen as an element of $T$.

These maps move a map between a structure and its parts. Mathlib writes `Hom.domRestrict`, `Hom.codRestrict` and `Substructure.inclusion`, and `Embedding.domRestrict` and `Embedding.codRestrict` for embeddings.

### Theorems and proofs

**Proposition (Composition and inverses).** Let $h : M \to N$ and $k : N \to P$ be homomorphisms. Then $k \circ h$ is a homomorphism. If $h$ and $k$ are embeddings, then $k \circ h$ is an embedding. If $h$ and $k$ are equivalences, then $k \circ h$ is an equivalence. The identity of $M$ is an equivalence. If $e : M \to N$ is an equivalence, then the inverse function $e^{-1}$ is an equivalence $N \to M$.

*Proof.* For a function symbol $f$ and a tuple $x$, $k(h(f^M(x))) = k(f^N(h \circ x)) = f^P(k \circ h \circ x)$. For a relation symbol $R$, $R^M(x)$ gives $R^N(h \circ x)$ and then $R^P(k \circ h \circ x)$. So $k \circ h$ is a homomorphism. If both maps are embeddings, then $k \circ h$ is injective, and the two equivalences $R^M(x) \Leftrightarrow R^N(h \circ x) \Leftrightarrow R^P(k \circ h \circ x)$ chain together. If both maps are bijective, so is $k \circ h$. The identity satisfies all conditions trivially. For the inverse, let $y : \mathrm{Fin}\, n \to N$ and put $x = e^{-1} \circ y$, so that $y = e \circ x$. Then $e(f^M(x)) = f^N(y)$, and $e^{-1}$ applied to both sides gives $f^M(e^{-1} \circ y) = e^{-1}(f^N(y))$. Also $R^N(y) \Leftrightarrow R^N(e \circ x) \Leftrightarrow R^M(x) = R^M(e^{-1} \circ y)$. The inverse is bijective, so it is an equivalence. $\square$

**Corollary (Equivalence of structures).** The relation "$M$ and $N$ are equivalent" is reflexive, symmetric and transitive on the $L$-structures.

*Proof.* The identity gives reflexivity, the inverse gives symmetry and the composite gives transitivity, by the proposition. $\square$

**Proposition (Injective homomorphisms in algebraic languages).** Suppose that $L$ has no relation symbols. Then each injective homomorphism $h : M \to N$ is an embedding, and each bijective homomorphism is an equivalence.

*Proof.* An embedding needs injectivity, the condition on functions and the condition on relations. The map $h$ is injective and satisfies the condition on functions. There are no relation symbols, so the condition on relations has no instances. A bijective homomorphism is then a bijective embedding. $\square$

**Proposition (Images and preimages).** Let $h : M \to N$ be a homomorphism. For each substructure $S$ of $M$, the set $h(S)$ is closed under the functions of $N$. For each substructure $T$ of $N$, the set $h^{-1}(T)$ is closed under the functions of $M$. Also $h(S) \le T$ if and only if $S \le h^{-1}(T)$.

*Proof.* Let $f \in F_n$ and let $y : \mathrm{Fin}\, n \to h(S)$. Choose $x_i \in S$ with $h(x_i) = y_i$ for each $i$. Then $f^M(x) \in S$, and $f^N(y) = f^N(h \circ x) = h(f^M(x)) \in h(S)$. Next let $x : \mathrm{Fin}\, n \to h^{-1}(T)$. Then $h \circ x$ is a tuple in $T$, so $h(f^M(x)) = f^N(h \circ x) \in T$, and $f^M(x) \in h^{-1}(T)$. The last claim holds for sets: $h(S) \subseteq T$ says that $h(a) \in T$ for each $a \in S$, and this is $S \subseteq h^{-1}(T)$. $\square$

The last claim says that image and preimage form a Galois connection on the lattices of substructures. So the image preserves joins and the preimage preserves meets.

**Proposition (Restrictions).** Let $h : M \to N$ be a homomorphism. Then $h|_S$ is a homomorphism for each substructure $S$ of $M$. If $h(M) \subseteq T$ for a substructure $T$ of $N$, then $h^T$ is a homomorphism, and its composite with the inclusion $T \to N$ is $h$. If $h$ is an embedding, then $h|_S$ and $h^T$ are embeddings. For substructures $S \le T$ of $M$, the inclusion $S \to T$ is an embedding, and its composite with the inclusion $T \to M$ is the inclusion $S \to M$.

*Proof.* The inclusion $\iota_S : S \to M$ is an embedding, so $h|_S = h \circ \iota_S$ is a homomorphism, and an embedding if $h$ is one, by the proposition on composition. For $h^T$, the operations of $T$ are those of $N$ restricted to $T$, and the relations of $T$ are those of $N$ restricted to $T$. So the conditions for $h^T$ at a tuple $x$ are the conditions for $h$ at $x$. The composite $\iota_T \circ h^T$ sends $a$ to $h(a)$, so it is $h$. If $h$ is injective, so is $h^T$. The inclusion $S \to T$ is the codomain restriction of the embedding $\iota_S$ to $T$, so it is an embedding, and the equation $\iota_T \circ (S \to T) = \iota_S$ holds at each element. $\square$

**Proposition (An embedding is an equivalence onto its range).** Let $g : M \to N$ be an embedding. Then the codomain restriction of $g$ to its range is an equivalence $M \to g(M)$.

*Proof.* The range $g(M)$ is a substructure that contains each $g(a)$, so the restriction $g^{g(M)}$ is defined. It is an embedding by the proposition on restrictions. Each element of $g(M)$ is $g(a)$ for some $a$, so it is surjective. A surjective embedding is a bijective embedding. $\square$

### Examples

**Example (Ring homomorphisms).** In the language of rings, with the symbols $+$, $\cdot$, $-$, $0$ and $1$, a homomorphism of rings is the same as a homomorphism of structures. Take $h : \mathbb{Z} \to \mathbb{Z}/5\mathbb{Z}$, $h(a) = [a]$. Then $h(a + b) = [a] + [b]$, $h(a \cdot b) = [a] \cdot [b]$, $h(-a) = -[a]$, $h(0) = [0]$ and $h(1) = [1]$, so $h$ is a homomorphism. It is not injective, since $h(0) = h(5)$, so it is not an embedding. The inclusion $\mathbb{Z} \to \mathbb{Q}$ is injective, and the language has no relation symbols, so it is an embedding by the proposition on algebraic languages.

**Example (Monotone maps).** In the language of orders, with one binary relation symbol interpreted as $\le$, a homomorphism is a monotone map. The floor function $\lfloor \cdot \rfloor : \mathbb{R} \to \mathbb{Z}$ is a homomorphism, because $x \le y$ implies $\lfloor x \rfloor \le \lfloor y \rfloor$. It is not injective. The map $n \mapsto 2n$ from $(\mathbb{N}, \le)$ to $(\mathbb{N}, \le)$ is an embedding, because it is injective and $2m \le 2n$ holds if and only if $m \le n$. It is not surjective, since $1$ is not in its range. So it is not an equivalence, and its range, the set of even numbers, is an equivalent copy of $(\mathbb{N}, \le)$.

**Counterexample (An injective homomorphism that is not an embedding).** Use the language with one binary relation symbol $R$. Let $M$ be the positive integers with $R^M(a, b) :\Leftrightarrow a \mid b$, and let $N$ be the positive integers with $R^N(a, b) :\Leftrightarrow a \le b$. The identity map is a homomorphism $M \to N$, since $a \mid b$ implies $a \le b$ for positive integers. It is bijective. It is not an embedding, since $R^N(2, 3)$ holds and $R^M(2, 3)$ does not. So the hypothesis of the proposition on algebraic languages is necessary.

**Example (The exponential function).** Use the language with one binary function symbol and one constant symbol. Let $M = (\mathbb{R}, +, 0)$ and $N = (\mathbb{R}_{>0}, \cdot, 1)$. The map $\exp : M \to N$ is bijective, with inverse $\log$. It satisfies $\exp(x + y) = \exp(x) \cdot \exp(y)$ and $\exp(0) = 1$. There are no relation symbols, so $\exp$ is an equivalence by the proposition on algebraic languages. By the proposition on composition, $\log$ is an equivalence $N \to M$.

**Example (Automorphisms of two orders).** The map $s(n) = n + 1$ is an equivalence of $(\mathbb{Z}, <)$ with itself, since it is bijective and $m < n$ holds if and only if $m + 1 < n + 1$. In contrast, the only equivalence $e$ of $(\mathbb{N}, <)$ with itself is the identity. The element $0$ is the only element with no element below it, and an equivalence preserves this property, so $e(0) = 0$. If $e(k) = k$ for all $k < n$, then $e$ maps the set $\{0, \ldots, n - 1\}$ onto itself. The element $n$ is the least element above this set, so $e(n) = n$.

**Example (Image and preimage).** Use the language of additive groups, with the symbols $+$, $-$ and $0$, and let $h : \mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ be the reduction map. Let $T = \{[0], [2], [4]\}$, a subgroup and so a substructure. Its preimage $h^{-1}(T)$ is the set $2\mathbb{Z}$ of even integers. The image of $4\mathbb{Z}$ is $\{[0], [4], [2]\}$, because $h(8) = [2]$, so $h(4\mathbb{Z}) = T$. This agrees with the Galois connection: $h(4\mathbb{Z}) \le T$ and $4\mathbb{Z} \le 2\mathbb{Z} = h^{-1}(T)$. The image of $3\mathbb{Z}$ is $\{[0], [3]\}$, which is not below $T$, and $3\mathbb{Z}$ is not below $2\mathbb{Z}$. The range of $h$ is all of $\mathbb{Z}/6\mathbb{Z}$.

### The library around it

- `FirstOrder.Language.Hom.domRestrict`: `h.domRestrict S : S →[L] N` is `h.comp S.subtype.toHom`, and `Hom.domRestrict_toFun` computes it.
- `FirstOrder.Language.Hom.codRestrict`: `Hom.codRestrict T h hT : M →[L] T` takes a proof `hT` that each value of `h` lies in `T`, and `Hom.subtype_comp_codRestrict` states that its composite with the inclusion is `h`.
- `FirstOrder.Language.Embedding.domRestrict`: the restriction of an embedding is `g.comp S.subtype`, and `Embedding.domRestrict_apply` computes it.
- `FirstOrder.Language.Embedding.codRestrict`: the codomain restriction of an embedding, with `Embedding.codRestrict_apply` and `Embedding.subtype_comp_codRestrict`.
- `FirstOrder.Language.Substructure.inclusion`: for `h : S ≤ T` it gives `S ↪[L] T`, with `Substructure.subtype_comp_inclusion` and `Substructure.inclusion_self`.
- `FirstOrder.Language.Substructure.map`: the image of a substructure, with `Substructure.mem_map`, `Substructure.map_map` and the Galois connection `Substructure.gc_map_comap`.
- `FirstOrder.Language.Substructure.comap`: the preimage of a substructure, with `Substructure.mem_comap`, `Substructure.comap_comap` and `Substructure.map_le_iff_le_comap`.
- `FirstOrder.Language.Hom.range`: the range as a substructure, with `Hom.mem_range`, `Hom.range_eq_map` and `Hom.range_comp`; `Embedding.equivRange` is the last proposition.
- `FirstOrder.Language.equivSetoid`: the instance of `Setoid` on bundled structures that relates `M` and `N` when `M ≃[L] N` is nonempty, which is the corollary above.

Other parts of the interface: `Embedding.ofInjective` turns an injective homomorphism into an embedding when the language is algebraic, which is the proposition on algebraic languages. `Embedding.substructureEquivMap` gives the equivalence of a substructure with its image under an embedding. `Equiv.symm_comp_self` and `Equiv.self_comp_symm` state that `e.symm` is an inverse of `e`. The classes `HomClass` and `StrongHomClass` let one lemma apply to homomorphisms, embeddings and equivalences, and `StrongHomClass.toEquiv` makes an equivalence from a bijection in such a class.

Common errors of a learner: The first error is to apply `Embedding.ofInjective` in a language with relation symbols; the instance `L.IsAlgebraic` is then not available, and the counterexample shows that the claim is false. The second error is to forget the proof argument of `Hom.codRestrict`; the codomain restriction needs a proof that each value lies in the substructure. The third error is to confuse `Substructure.map` with the image of a set; `map h S` is a substructure, and its coercion to a set is the image `h '' S`.

### Exercises

1. (A) Show that a homomorphism of groups, in the language with the symbols $\cdot$, ${}^{-1}$ and $1$, is a homomorphism of structures, and that the converse holds. Hint: a group homomorphism preserves $1$ and inverses.
2. (B) Use the language of orders, and let $h : M \to N$ be a homomorphism between two linear orders. Show that $h$ is an embedding if and only if it is injective. Show by an example that this fails for partial orders. Hint: in a linear order, $a \not\le b$ implies $b < a$.
3. (B) Let $g : M \to N$ be an embedding and let $\varphi$ be an existential sentence true in $M$. Show that $\varphi$ is true in $N$. Find an embedding $M \to N$ and a universal sentence true in $M$ and false in $N$. Hint: use a structure with one element and the sentence $\forall x\, \forall y\, (x = y)$.
4. (B) Show that $(\mathbb{Z}, +, 0)$ and $(\mathbb{Q}, +, 0)$ are not equivalent. Hint: an equivalence preserves the sentence $\forall x\, \exists y\, (y + y = x)$.
5. (A) Let $e : M \to N$ be an equivalence. Show that $e$ maps the substructures of $M$ bijectively onto the substructures of $N$, and that $e^{-1}(e(S)) = S$. Hint: use the proposition on images and preimages for $e$ and $e^{-1}$.
6. (B) Find all equivalences of the ring $\mathbb{Z}$ with itself, in the language of rings, and all equivalences of the ring $\mathbb{Q}$ with itself. Hint: an equivalence fixes $1$, and so fixes each closed term.
7. (A) Let $h : M \to N$ be a homomorphism and let $S$ be a substructure of $M$. Show that the range of $h|_S$ is the image $h(S)$. Hint: compare `Hom.range_eq_map`.
8. (C) Let $L$ be algebraic and let $h : M \to N$ be a homomorphism. Show that the relation $a \sim b :\Leftrightarrow h(a) = h(b)$ makes $M$ a prestructure, in the sense of Section 2, and that $h$ induces an embedding of $M / {\sim}$ into $N$ with range $h(M)$. Hint: this is the first isomorphism theorem for structures.

### Notes and history

The three kinds of maps generalize the homomorphisms, the monomorphisms and the isomorphisms of algebra. In a language with relation symbols, the class of injective homomorphisms is larger than the class of embeddings, and model theory uses embeddings, because they preserve and reflect each quantifier-free formula. Some texts call an equivalence an isomorphism and an embedding a strong embedding.

The Mathlib files are by these authors, read from their headers: `Basic` (under `Mathlib.ModelTheory`) by Aaron Anderson, Jesse Michael Han and Floris van Doorn; `Substructures` by Aaron Anderson and Gabin Kolly; `Bundled` by Aaron Anderson.

### Reference

<?reference?>
