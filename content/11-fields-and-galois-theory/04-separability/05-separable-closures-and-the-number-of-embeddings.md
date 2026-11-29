---
title: Separable closures and the number of embeddings
kind: theory
modules:
  - Mathlib.FieldTheory.IsSepClosed
  - Mathlib.FieldTheory.CardinalEmb
explains:
  E3: []
  E2: [SeparableClosure, separableClosure.isSepClosure, separableClosure.isGalois, IsSepClosed.lift, IsSepClosure.equiv, IsSepClosure.isAlgClosure_of_perfectField, IsSepClosure.of_isAlgClosure_of_perfectField, Field.Emb.cardinal_eq_two_pow_rank, Field.Emb.cardinal_eq_two_pow_sepDegree]
  E1: auto
lower:
  SeparableClosure: "A chosen model, an abbreviation for a relative separable closure, with a definition and a box here"
  separableClosure.isSepClosure: "An instance with a proof of a few lines, which makes the chosen model a separable closure"
  separableClosure.isGalois: "An instance with a proof of a few lines about normal extensions"
  IsSepClosed.lift: "A choice of one embedding, with a proof idea that follows the algebraic closure of Chapter 3"
  IsSepClosure.equiv: "A choice of one isomorphism, a direct corollary of the lift with a short proof"
  IsSepClosure.isAlgClosure_of_perfectField: "An instance for perfect fields, one half of a short proposition"
  IsSepClosure.of_isAlgClosure_of_perfectField: "An instance for perfect fields, the other half of a short proposition"
  Field.Emb.cardinal_eq_two_pow_rank: "A cardinal count whose formal proof is a long transfinite recursion, given here as a proof idea"
  Field.Emb.cardinal_eq_two_pow_sepDegree: "A short reduction to the separable case, with a proof of a few lines"
families: []
requires: [V11.C03, V06.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Separable closures and the number of embeddings

### Overview

Chapter 3 proves that each field $K$ has an algebraic closure, unique up to an isomorphism over $K$. Galois theory works with separable extensions, and the separable analogue of an algebraic closure is a separable closure: a separable extension of $K$ over which each separable polynomial splits. This section proves that separable closures exist, that each separable algebraic extension of $K$ embeds into one, and that two of them are isomorphic over $K$. Over a perfect field the separable closure and the algebraic closure are the same. A separable closure is a Galois extension of $K$, and an example below relates its Galois group to the absolute Galois group of Chapter 5.

The second topic is the number of embeddings. Section 2 counts the $K$-embeddings of a finite extension into an algebraic closure: there are $[L:K]_s$ of them, and $[L:K]$ for a separable extension. For an algebraic extension of infinite separable degree $\kappa$ the count is $2^\kappa$, a larger cardinal. For example the field of algebraic numbers has $2^{\aleph_0}$ automorphisms.

In this section a separably closed field is a field $\Omega$ over which each separable polynomial splits, the class `IsSepClosed` of Section 2. An algebraically closed field is separably closed.

### Definitions

**Definition (Separable closure).** Let $K$ be a field. A separable closure of $K$ is an extension $\Omega/K$ such that $\Omega/K$ is separable and $\Omega$ is separably closed.

A separable closure is algebraic, since each separable element is algebraic. In Mathlib this is the class `IsSepClosure K L` for an extension `L`, with `isSepClosure_iff` for the two conditions. A separably closed field is a separable closure of itself.

**Definition (The separable closure).** Let $K$ be a field and $\overline{K}$ its algebraic closure of Chapter 3. The separable closure $K^{\mathrm{sep}}$ is the relative separable closure of $K$ in $\overline{K}$ of Section 2: the set of the elements of $\overline{K}$ that are separable over $K$.

The proposition below shows that $K^{\mathrm{sep}}$ is a separable closure of $K$, so separable closures exist. This choice inside a fixed algebraic closure also makes $\overline{K}/K^{\mathrm{sep}}$ purely inseparable, by the theorem on the two layers of Section 2.

::: mathlib
`SeparableClosure` · `Mathlib.FieldTheory.IsSepClosed`

`SeparableClosure K` is an abbreviation for the type of `separableClosure K (AlgebraicClosure K)`, so it is a field and a `K`-algebra at once. The instance `SeparableClosure.isSepClosed` says that it is separably closed. The docstring names `IsSepClosed.lift` as the way to embed a separable extension into it.

<?decl SeparableClosure?>
:::

### Theorems and proofs

**Proposition (Relative separable closures).** Let $E/F$ be an extension, with $E$ separably closed, and let $F_s$ be the separable closure of $F$ in $E$. Then $F_s$ is a separable closure of $F$.

*Proof.* The extension $F_s/F$ is separable by Section 2. Let $f$ be an irreducible separable polynomial over $F_s$. It has a root $\alpha \in E$, because $E$ is separably closed. Then $\alpha$ is separable over $F_s$, and $F_s/F$ is separable, so $\alpha$ is separable over $F$ (`Algebra.IsSeparable.trans`), and $\alpha \in F_s$. So $f$ has degree $1$, and each separable polynomial over $F_s$ splits into factors of degree $1$. $\square$

::: mathlib
`separableClosure.isSepClosure` · `Mathlib.FieldTheory.IsSepClosed`

The instance `IsSepClosure F (separableClosure F E)` for `[IsSepClosed E]`. The Mathlib proof uses `separableClosure.separableClosure_eq_bot`, the statement that $F_s$ has no separable elements over it in $E$ outside $F_s$, and `IsSepClosed.separableClosure_eq_bot_iff`. With $E = \overline{F}$ it gives `IsSepClosure F (SeparableClosure F)`.

<?decl separableClosure.isSepClosure?>
:::

**Proposition (Normal extensions).** Let $E/F$ be normal, and let $F_s$ be the separable closure of $F$ in $E$. Then $F_s/F$ is Galois.

*Proof.* The extension $F_s/F$ is separable. Let $\alpha \in F_s$, with minimal polynomial $f$ over $F$. Since $E/F$ is normal, $f$ splits in $E$, and each root of $f$ has the separable minimal polynomial $f$, so it lies in $F_s$. So $f$ splits in $F_s$, and $F_s/F$ is normal. $\square$

So a separable closure is Galois over $K$: it is the separable closure of $K$ in itself, and the instance `IsSepClosure.isGalois` states this directly.

::: mathlib
`separableClosure.isGalois` · `Mathlib.FieldTheory.IsSepClosed`

The instance `IsGalois F (separableClosure F E)` for `[Normal F E]`. The Mathlib proof shows that the normal closure of $F_s$ in $E$ is $F_s$ itself.

<?decl separableClosure.isGalois?>
:::

**Proposition (Embedding into a separably closed field).** Let $L/K$ be a separable extension, and $M$ a separably closed field that contains $K$. Then there is a $K$-embedding $L \to M$.

*Proof idea.* For $L = K(\alpha)$, the minimal polynomial of $\alpha$ is separable, so it splits in $M$, and $\alpha$ can go to any of its roots in $M$. For $L = K(\alpha_1, \dots, \alpha_r)$, extend one step at a time: the minimal polynomial of $\alpha_{k+1}$ over $K(\alpha_1, \dots, \alpha_k)$ divides its minimal polynomial over $K$, so it is separable and splits in $M$. For an infinite extension, Zorn's lemma on the partial embeddings of intermediate fields gives a maximal one, as for the algebraic closure in Chapter 3, and the finite step shows that its domain is $L$. $\square$

The embedding is not unique: in the simple case there are as many choices as roots of the minimal polynomial in $M$.

::: mathlib
`IsSepClosed.lift` · `Mathlib.FieldTheory.IsSepClosed`

`IsSepClosed.lift : L →ₐ[K] M` for `[IsSepClosed M]` and `[Algebra.IsSeparable K L]`. It is one embedding, chosen by the axiom of choice from `IntermediateField.nonempty_algHom_of_adjoin_splits`. It is the separable analogue of `IsAlgClosed.lift` of Chapter 3. The lemma `IsSepClosed.surjective_domRestrict_of_isSeparable` says that each embedding of an intermediate field extends.

<?decl IsSepClosed.lift?>
:::

**Corollary (Uniqueness of separable closures).** Let $L$ and $M$ be separable closures of $K$. Then $L$ and $M$ are isomorphic over $K$.

*Proof.* The embedding proposition gives $K$-embeddings $\varphi \colon L \to M$ and $\psi \colon M \to L$. The map $\varphi \circ \psi$ is a $K$-embedding of the algebraic extension $M$ into itself. For $\beta \in M$ it maps the finite set of the roots in $M$ of the minimal polynomial of $\beta$ injectively into itself, so onto itself, and $\beta$ is in its image. So $\varphi \circ \psi$ is surjective, $\varphi$ is surjective, and $\varphi$ is an isomorphism. $\square$

The isomorphism is not unique. The choices of it are the elements of the Galois group of $L/K$, and this group is often infinite. This differs from Section 4, where the isomorphism of two perfect closures is unique.

::: mathlib
`IsSepClosure.equiv` · `Mathlib.FieldTheory.IsSepClosed`

`IsSepClosure.equiv K L M : L ≃ₐ[K] M` for `[IsSepClosure K L]` and `[IsSepClosure K M]`. It is built from `IsSepClosed.lift` and `Algebra.IsAlgebraic.algHom_bijective`, the surjectivity argument of the proof.

<?decl IsSepClosure.equiv?>
:::

**Proposition (Perfect fields).** Let $K$ be a perfect field and $\Omega/K$ an extension. Then $\Omega$ is a separable closure of $K$ if and only if it is an algebraic closure of $K$.

*Proof.* Let $\Omega$ be a separable closure. Then $\Omega/K$ is algebraic, so $\Omega$ is perfect by Section 2, and each irreducible polynomial over $\Omega$ is separable, so it splits: $\Omega$ is algebraically closed. Conversely, let $\Omega$ be an algebraic closure. An algebraically closed field is separably closed, and an algebraic extension of a perfect field is separable by Section 2. $\square$

::: mathlib
`IsSepClosure.isAlgClosure_of_perfectField` · `Mathlib.FieldTheory.IsSepClosed`

The instance `IsAlgClosure K L` from `[IsSepClosure K L]` and `[PerfectField K]`, the first half of the proof. The converse is the instance `IsSepClosure.of_isAlgClosure_of_perfectField`. The proof rests on `IsSepClosed.isAlgClosed_of_perfectField`: a perfect separably closed field is algebraically closed.

<?decl IsSepClosure.isAlgClosure_of_perfectField?>
:::

**Proposition (Embeddings of an infinite separable extension).** Let $E/F$ be a separable algebraic extension whose degree $\kappa = \dim_F E$ is an infinite cardinal, and let $\overline{E}$ be an algebraic closure of $E$. Then the set of the $F$-embeddings $E \to \overline{E}$ has cardinality $2^\kappa$.

*Proof idea.* Choose a basis of $E/F$, well ordered by an ordinal of cardinality $\kappa$. Define a chain of intermediate fields $E_i$, where $E_{i+1}$ adds to $E_i$ the first basis element outside $E_i$. A subalgebra generated by an infinite set of size $\lambda$ has dimension at most $\lambda$, so the chain has $\kappa$ steps before it reaches $E$. Each step $E_{i+1}/E_i$ is finite, separable and not trivial, so an embedding of $E_i$ has a finite number $d_i \ge 2$ of extensions to $E_{i+1}$. By transfinite recursion, the embeddings of $E$ are in bijection with the families of choices, one at each step. So the cardinality lies between $2^\kappa$ and $\aleph_0^\kappa$, and these two cardinals are equal for infinite $\kappa$. $\square$

For a finite separable extension the count is the degree itself, by Section 2. The jump from $\kappa$ to $2^\kappa$ comes from the infinite product of the choices.

::: mathlib
`Field.Emb.cardinal_eq_two_pow_rank` · `Mathlib.FieldTheory.CardinalEmb`

The theorem `Cardinal.mk (Field.Emb F E) = 2 ^ Module.rank F E` for `[Algebra.IsSeparable F E]` and the hypothesis `Cardinal.aleph0 ≤ Module.rank F E`. Here `Field.Emb F E` is the type of the `F`-algebra maps from `E` to `AlgebraicClosure E`. The module docstring explains the transfinite recursion in detail.

<?decl Field.Emb.cardinal_eq_two_pow_rank?>
:::

**Corollary (Infinite separable degree).** Let $E/F$ be algebraic, and let its separable degree, the degree of the separable closure $E_s$ of $F$ in $E$, be an infinite cardinal $\kappa$. Then the $F$-embeddings $E \to \overline{E}$ form a set of cardinality $2^\kappa$.

*Proof.* The extension $E/E_s$ is purely inseparable, so each $F$-embedding of $E_s$ into an algebraically closed field extends in exactly one way to $E$ (Section 4). So $E$ and $E_s$ have the same number of $F$-embeddings, and the counting proposition applies to $E_s/F$. $\square$

::: mathlib
`Field.Emb.cardinal_eq_two_pow_sepDegree` · `Mathlib.FieldTheory.CardinalEmb`

The same equation with `Field.sepDegree F E`, the rank of `separableClosure F E`, for `[Algebra.IsAlgebraic F E]` and `Cardinal.aleph0 ≤ Field.sepDegree F E`. The reduction to $E_s$ is `Field.Emb.cardinal_separableClosure`. The theorem `Field.Emb.cardinal_eq` joins the finite and the infinite cases.

<?decl Field.Emb.cardinal_eq_two_pow_sepDegree?>
:::

### Examples

**Example (The real and the rational numbers).** The field $\mathbb{C}$ is algebraically closed and $\mathbb{C}/\mathbb{R}$ is separable, so $\mathbb{C}$ is a separable closure of $\mathbb{R}$. The field $\mathbb{Q}$ is perfect, so its separable closure is the field $\overline{\mathbb{Q}}$ of algebraic numbers. The degree $[\overline{\mathbb{Q}} : \mathbb{Q}]$ is $\aleph_0$: it is infinite, since $X^n - 2$ is irreducible for each $n$, and $\overline{\mathbb{Q}}$ is countable. The counting proposition gives $2^{\aleph_0}$ embeddings $\overline{\mathbb{Q}} \to \overline{\mathbb{Q}}$ over $\mathbb{Q}$. Each of them is an automorphism, by the argument in the proof of the uniqueness corollary. So $\overline{\mathbb{Q}}$ has as many automorphisms as there are real numbers, while each finite subextension has only finitely many embeddings.

**Example (Finite fields).** Let $K = \mathbb{F}_p$. It is perfect, so its separable closure is its algebraic closure $\overline{\mathbb{F}}_p$, the union of the finite fields $\mathbb{F}_{p^n}$ in it. The degree is $\aleph_0$, so again there are $2^{\aleph_0}$ automorphisms over $\mathbb{F}_p$. They are not only the powers of the Frobenius map, which form a countable set.

**Example (An imperfect field).** Let $K = \mathbb{F}_p(t)$, and let $K^{\mathrm{sep}} \subseteq \overline{K}$ be its separable closure. The element $t^{1/p}$ is a root of $X^p - t = (X - t^{1/p})^p$, which is irreducible over $K$ and not separable. So $t^{1/p} \notin K^{\mathrm{sep}}$, and $K^{\mathrm{sep}} \ne \overline{K}$. The field $K^{\mathrm{sep}}$ is separably closed but not perfect, since $t$ has no $p$th root in it. The extension $\overline{K}/K^{\mathrm{sep}}$ is purely inseparable of infinite degree: it contains the roots $t^{1/p^n}$ for all $n$.

**Example (The absolute Galois group).** Let $K$ be a field. Each $K$-automorphism $\sigma$ of $\overline{K}$ maps separable elements to separable elements, so it restricts to an automorphism of $K^{\mathrm{sep}}$. Conversely, each $K$-automorphism of $K^{\mathrm{sep}}$ extends to $\overline{K}$ by the lifting of Chapter 3, and the extension is unique since $\overline{K}/K^{\mathrm{sep}}$ is purely inseparable (Section 4). So restriction is an isomorphism from $\operatorname{Aut}(\overline{K}/K)$, the absolute Galois group of Chapter 5, to the Galois group of $K^{\mathrm{sep}}/K$.

### The library around it

The file `Mathlib.FieldTheory.IsSepClosed` follows the pattern of the algebraic closure in `Mathlib.FieldTheory.IsAlgClosed.Basic`: a class for the absolute notion, a class for a closure of a given field, a lift, an equivalence and a chosen model. The declarations of the section without their own box are these.

- `IsSepClosure.of_isAlgClosure_of_perfectField`: over a perfect field, an algebraic closure is a separable closure. Lean uses it as an instance, so the separable closure results apply to `AlgebraicClosure K` when `K` is perfect.

The characteristic $0$ case of the theory is a special case of the perfect case. An algebraic extension of a separably closed field is purely inseparable, by the instance `Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed`. The counting results of `Mathlib.FieldTheory.CardinalEmb` work with `Field.Emb F E` and `Field.sepDegree F E` of Section 2.

### Exercises

1. (A) Show that a separably closed field of characteristic $0$ is algebraically closed.
2. (A) Let $\Omega$ be separably closed and $L/\Omega$ algebraic. Show that $L/\Omega$ is purely inseparable.
3. (A) Show that $\mathbb{C}$ has no separable closure other than itself, up to isomorphism.
4. (B) Let $K$ be a field and $L/K$ separable algebraic. Show that a separable closure of $L$ is a separable closure of $K$.
5. (B) Let $K = \mathbb{F}_p(t)$. Show that the separable closure of $K$ is not perfect, and that its perfect closure in $\overline{K}$ is $\overline{K}$.
6. (B) Let $E/F$ be an algebraic extension of finite separable degree $n$. Show that there are exactly $n$ embeddings of $E$ into $\overline{E}$ over $F$, without the assumption that $[E:F]$ is finite.
7. (C) Show that the separable closure $K^{\mathrm{sep}}$ of $K = \mathbb{F}_p(t)$ has infinite degree over $K$, and deduce that $K^{\mathrm{sep}}$ has $2^{\aleph_0}$ automorphisms over $K$.
8. (C) Let $E/F$ be separable of countable infinite degree. Show by a direct argument, with a chain $E_1 \subset E_2 \subset \dots$ of finite subextensions, that $E$ has at least $2^{\aleph_0}$ embeddings into $\overline{E}$ over $F$.

### Notes and history

The separable closure takes the place of the algebraic closure in the Galois theory of infinite extensions. Its Galois group over $K$ is a profinite group, and by the counting proposition of this section its cardinality is $2^\kappa$ when $[K^{\mathrm{sep}}:K] = \kappa$ is infinite. Mathlib proves the count by a transfinite recursion along a well ordered basis, and the docstring of `Mathlib.FieldTheory.CardinalEmb` describes the steps.

### Reference

<?reference?>
