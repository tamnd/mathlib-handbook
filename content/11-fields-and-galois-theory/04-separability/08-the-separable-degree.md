---
title: The separable degree
kind: theory
modules:
  - Mathlib.FieldTheory.SeparableDegree
  - Mathlib.FieldTheory.SeparableClosure
explains:
  E3: [Algebra.IsSeparable.trans]
  E2: [Field.embEquivOfEquiv, Field.embEquivOfAdjoinSplits, Field.embEquivOfIsAlgClosed, Field.embProdEmbOfIsAlgebraic, AlgEquiv.separableClosure, Field.finSepDegree_eq_of_equiv, Field.finSepDegree_eq_of_adjoin_splits, Field.finSepDegree_eq_of_isAlgClosed, Field.infinite_emb_of_transcendental, Polynomial.natSepDegree_le_natDegree, Polynomial.natSepDegree_eq_natDegree_iff, Polynomial.natSepDegree_eq_of_splits, Polynomial.natSepDegree_eq_of_isAlgClosed, Polynomial.natSepDegree_expand, Polynomial.HasSeparableContraction.natSepDegree_eq, Irreducible.natSepDegree_dvd_natDegree, IntermediateField.finSepDegree_adjoin_simple_eq_finrank_iff, IntermediateField.isSeparable_adjoin_simple_iff_isSeparable, Field.finSepDegree_dvd_finrank, le_separableClosure_iff, IntermediateField.isSeparable_adjoin_iff_isSeparable, separableClosure.normalClosure_eq_self]
  E1: auto
lower:
  Field.embEquivOfEquiv: "the bijection behind Field.finSepDegree_eq_of_equiv, a transport of embeddings along an isomorphism"
  Field.embEquivOfAdjoinSplits: "the bijection behind Field.finSepDegree_eq_of_adjoin_splits, a change of the target field of the embeddings"
  Field.embEquivOfIsAlgClosed: "the case of Field.embEquivOfAdjoinSplits with an algebraically closed target and all of E as generators"
  Field.embProdEmbOfIsAlgebraic: "the bijection that proves the tower law Field.finSepDegree_mul_finSepDegree_of_isAlgebraic of Section 2"
  AlgEquiv.separableClosure: "the API of separableClosure: an isomorphism of extensions restricts to the separable closures"
  Field.finSepDegree_eq_of_equiv: "the count form of Field.embEquivOfEquiv: isomorphic extensions have the same separable degree"
  Field.finSepDegree_eq_of_adjoin_splits: "the count form of Field.embEquivOfAdjoinSplits; it shows that Field.finSepDegree does not depend on the target field"
  Field.finSepDegree_eq_of_isAlgClosed: "the case of Field.finSepDegree_eq_of_adjoin_splits with an algebraically closed target"
  Field.infinite_emb_of_transcendental: "a remark on the junk value of Field.finSepDegree: it is 0 for an extension that is not algebraic"
  Polynomial.natSepDegree_le_natDegree: "the polynomial form of Field.finSepDegree_le_finrank of Section 2: a polynomial has at most its degree of distinct roots"
  Polynomial.natSepDegree_eq_natDegree_iff: "the polynomial form of Field.finSepDegree_eq_finrank_iff, a restatement of Polynomial.nodup_roots_iff_of_splits"
  Polynomial.natSepDegree_eq_of_splits: "the API of Polynomial.natSepDegree: the count of distinct roots in any field where the polynomial splits"
  Polynomial.natSepDegree_eq_of_isAlgClosed: "the case of Polynomial.natSepDegree_eq_of_splits with an algebraically closed field"
  Polynomial.natSepDegree_expand: "a technical step of Irreducible.natSepDegree_dvd_natDegree: the substitution of X to the power q for X keeps the distinct roots"
  Polynomial.HasSeparableContraction.natSepDegree_eq: "a technical step of Irreducible.natSepDegree_dvd_natDegree, from Polynomial.natSepDegree_expand"
  Irreducible.natSepDegree_dvd_natDegree: "the polynomial form of Field.finSepDegree_dvd_finrank for a simple extension"
  IntermediateField.finSepDegree_adjoin_simple_eq_finrank_iff: "the case of a simple extension of Field.finSepDegree_eq_finrank_iff of Section 2"
  IntermediateField.isSeparable_adjoin_simple_iff_isSeparable: "the case of one generator of IntermediateField.isSeparable_adjoin_iff_isSeparable"
  Field.finSepDegree_dvd_finrank: "a corollary of Field.finSepDegree_mul_finInsepDegree of Section 2"
  le_separableClosure_iff: "the API of separableClosure: it is the largest separable intermediate field"
  IntermediateField.isSeparable_adjoin_iff_isSeparable: "a corollary of the theorem of Section 2 that separableClosure is a field"
  separableClosure.normalClosure_eq_self: "the API of separableClosure: it is stable under the embeddings over the base field"
families: []
requires: [V11.C03, V06.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The separable degree

### Overview

Section 2 defines the separable degree $[E:F]_s$ of an extension as the number of $F$-embeddings of $E$ into an algebraic closure. It proves the tower law $[K:F]_s = [K:E]_s [E:F]_s$ and the criterion $[E:F]_s = [E:F]$ for a separable finite extension. This section collects the results that support these two theorems, and it proves the main application: separability is transitive in towers.

The results come in three groups. The first group shows that the count does not depend on the choices in the definition. An isomorphic extension, another algebraically closed field, or any field in which the generators split gives the same number. For an extension that is not algebraic the count is infinite. The second group is about polynomials. The separable degree $\deg_s f$ of a polynomial $f$ is the number of its distinct roots, and the simple extension $F(\alpha)$ has the separable degree $\deg_s m_\alpha$ (Section 2). The substitution of $X^{p}$ for $X$ in characteristic $p$ does not change $\deg_s$, and this gives the divisibility $\deg_s f \mid \deg f$ for an irreducible $f$. The third group applies the criterion of Section 2 to the separable closure $F_s$ of $F$ in $E$. It shows that $F(S)/F$ is separable when each element of $S$ is separable, and that $F_s$ is stable under the embeddings over $F$.

Section 1 proved that $K/F$ separable implies $K/E$ and $E/F$ separable, for a tower $F \subseteq E \subseteq K$. It stated the converse without a proof. The theorem of this section proves the converse with the tower law for the separable degree.

The section uses the extension of embeddings into an algebraically closed field and the uniqueness of the algebraic closure and of splitting fields (Chapter 3), the embeddings of a simple extension (Section 1) and the theorems of Section 2. In the whole section, $F \subseteq E$ is an extension of fields, $\overline{E}$ is an algebraic closure of $E$, and $\operatorname{Emb}_F(E)$ is the set of the $F$-algebra homomorphisms $E \to \overline{E}$. For an algebraic element $\alpha$, $m_\alpha$ is its minimal polynomial over $F$.

### Definitions

The definitions of this section are bijections between sets of embeddings. Each of them is a choice: Mathlib constructs one bijection, but the bijection is not canonical. Only the count that it gives is canonical.

**Definition (Transport of embeddings).** Let $i \colon E \to K$ be an isomorphism of $F$-algebras, and let $j \colon \overline{E} \to \overline{K}$ be an isomorphism that extends $i$. The transport along $i$ is the bijection $\operatorname{Emb}_F(E) \to \operatorname{Emb}_F(K)$, $\sigma \mapsto j \circ \sigma \circ i^{-1}$.

The isomorphism $j$ exists, because $\overline{K}$ is an algebraic closure of $E$ through $i$, and two algebraic closures of $E$ are isomorphic over $E$ (Chapter 3). The inverse is $\tau \mapsto j^{-1} \circ \tau \circ i$.

**Definition (Change of the target).** Let $\Omega$ be an extension of $F$. Let $E = F(S)$ for a set $S$ of elements algebraic over $F$, such that each $m_s$ with $s \in S$ splits in $\Omega$. The change of the target is a bijection from $\operatorname{Emb}_F(E)$ to the set $\operatorname{Hom}_F(E, \Omega)$ of the $F$-algebra homomorphisms $E \to \Omega$.

An $F$-homomorphism sends $s$ to a root of $m_s$, and $E$ is generated by $S$. So the image of each $\sigma \in \operatorname{Emb}_F(E)$ lies in the subfield $M \subseteq \overline{E}$ generated over $F$ by the roots of all the $m_s$, and the image of each homomorphism $E \to \Omega$ lies in the subfield $M' \subseteq \Omega$ generated by the roots of the $m_s$ in $\Omega$. Both $M$ and $M'$ are splitting fields over $F$ of the family $(m_s)_{s \in S}$, so there is an $F$-isomorphism $M \to M'$ (Chapter 3). The composition with it is the bijection. If $E/F$ is algebraic and $\Omega$ is algebraically closed, then $S = E$ satisfies the hypothesis.

**Definition (Product decomposition).** Let $F \subseteq E \subseteq K$ be a tower with $K/E$ algebraic. The product decomposition is a bijection $\operatorname{Emb}_F(E) \times \operatorname{Emb}_E(K) \to \operatorname{Emb}_F(K)$.

By the change of the target, take $\overline{K}$ as the target of the embeddings of $E$. Each $\sigma \in \operatorname{Emb}_F(E)$ then extends to a homomorphism $\tilde\sigma \colon \overline{K} \to \overline{K}$ (Chapter 3). Fix such a $\tilde\sigma$ for each $\sigma$. The bijection sends $(\sigma, \tau)$ to $\tilde\sigma \circ \tau$. This is the map of the proof of the tower law in Section 2, and the proof there shows that it is bijective. If $E/F$ is not algebraic, $\tilde\sigma$ need not be surjective. But its image is algebraically closed, so it contains each element of $\overline{K}$ that is algebraic over $\sigma(E)$, and this is all that the proof needs.

**Definition (Separable closures under an isomorphism).** Let $i \colon E \to K$ be an isomorphism of $F$-algebras, and let $F_s(E)$ and $F_s(K)$ be the separable closures of $F$ in $E$ and in $K$. The restriction of $i$ is an isomorphism $F_s(E) \to F_s(K)$ of $F$-algebras.

The map $i$ fixes $F$, so $x$ and $i(x)$ have the same minimal polynomial over $F$. Thus $x$ is separable if and only if $i(x)$ is separable, and $i$ maps $F_s(E)$ onto $F_s(K)$.

### Theorems and proofs

#### The count does not depend on the choices

**Proposition.** Let $E \cong K$ as $F$-algebras. Then $[E:F]_s = [K:F]_s$.

*Proof.* The transport of embeddings is a bijection $\operatorname{Emb}_F(E) \to \operatorname{Emb}_F(K)$. $\square$

**Proposition.** Let $E = F(S)$ and $\Omega$ be as in the change of the target. Then $[E:F]_s = |\operatorname{Hom}_F(E, \Omega)|$. In particular, if $E/F$ is algebraic and $\Omega$ is an algebraically closed extension of $F$, then $[E:F]_s = |\operatorname{Hom}_F(E, \Omega)|$.

*Proof.* The change of the target is a bijection. For the second statement take $S = E$: each $m_s$ splits in the algebraically closed field $\Omega$. $\square$

So the definition of Section 2 can use any algebraically closed field, such as $\mathbb{C}$ for a number field.

**Proposition.** If $E/F$ is not algebraic, then $\operatorname{Emb}_F(E)$ is infinite.

*Proof.* Let $B$ be a transcendence basis of $E/F$ (Chapter 2, Section 1). It is not empty, because $E/F$ is not algebraic. Fix $b_0 \in B$, and for $n \ge 1$ let $\varphi_n$ be the $F$-homomorphism of the polynomial ring $F[B]$ that sends $b_0$ to $b_0^n$ and fixes the other elements of $B$. It sends distinct monomials to distinct monomials, so it is injective, and it extends to an embedding $\varphi_n \colon F(B) \to F(B) \subseteq \overline{E}$. The values $\varphi_n(b_0) = b_0^n$ are distinct, so $\operatorname{Emb}_F(F(B))$ is infinite. The extension $E/F(B)$ is algebraic, so $\operatorname{Emb}_{F(B)}(E)$ is not empty (Chapter 3). The product decomposition for $F \subseteq F(B) \subseteq E$ shows that $\operatorname{Emb}_F(E)$ is infinite. $\square$

Mathlib counts with `Nat.card`, which gives $0$ for an infinite set. So `Field.finSepDegree F E` is $0$ for an extension that is not algebraic, and the separable degree has a meaning only for algebraic extensions.

#### The separable degree of a polynomial

Let $f \in F[X]$, and let $\deg_s f$ be the number of distinct roots of $f$ in a splitting field.

**Proposition.** $\deg_s f \le \deg f$. If $f \neq 0$, then $\deg_s f = \deg f$ if and only if $f$ is separable.

*Proof.* In a splitting field, $f$ has $\deg f$ roots counted with multiplicity, so it has at most $\deg f$ distinct roots. Equality holds if and only if the roots are distinct, and by the theorem of Section 1 this holds if and only if $f$ is separable. $\square$

**Proposition.** Let $f$ split in an extension $E$ of $F$, for example an algebraically closed $E$. Then $\deg_s f$ is the number of distinct roots of $f$ in $E$.

*Proof.* The subfield of $E$ generated over $F$ by the roots of $f$ is a splitting field of $f$. Two splitting fields are isomorphic over $F$ (Chapter 3), and the isomorphism maps the roots of $f$ in one bijectively onto the roots in the other. $\square$

**Proposition.** Let $F$ have exponential characteristic $q$, and $n \ge 0$. Then $\deg_s f(X^{q^n}) = \deg_s f$.

*Proof.* For $q = 1$ there is nothing to prove. Let $q = p$ be prime, and count the roots in an algebraic closure $\Omega$ of $F$ by the previous proposition. The map $x \mapsto x^{p^n}$ of $\Omega$ is injective, as a power of the Frobenius map, and it is surjective, since $X^{p^n} - a$ has a root in $\Omega$. An element $x$ is a root of $f(X^{p^n})$ if and only if $x^{p^n}$ is a root of $f$. So the map is a bijection from the roots of $f(X^{p^n})$ onto the roots of $f$. $\square$

**Corollary.** Let $f = g(X^{q^m})$ with $g$ separable. Then $\deg_s f = \deg g$.

*Proof.* By the previous proposition $\deg_s f = \deg_s g$, and $\deg_s g = \deg g$ since $g$ is separable. $\square$

**Corollary.** If $f$ is irreducible, then $\deg_s f$ divides $\deg f$.

*Proof.* In characteristic $0$, $f$ is separable by Section 1, so $\deg_s f = \deg f$. In characteristic $p$, Section 1 gives $f = g(X^{p^e})$ with $g$ separable. Then $\deg f = p^e \deg g$, and $\deg_s f = \deg g$ by the corollary. $\square$

#### Separable degree and separable extensions

**Proposition.** Let $\alpha \in E$ be algebraic over $F$. Then $[F(\alpha):F]_s = [F(\alpha):F]$ if and only if $\alpha$ is separable over $F$. Also, $F(\alpha)/F$ is a separable extension if and only if $\alpha$ is separable over $F$.

*Proof.* By Section 2, $[F(\alpha):F]_s = \deg_s m_\alpha$, and $[F(\alpha):F] = \deg m_\alpha$ (Chapter 2). The first proposition on polynomials gives the first statement. For the second, if $F(\alpha)/F$ is separable, then its element $\alpha$ is separable. The converse is the last statement of the theorem on the separable degree and separability in Section 2, with one generator. $\square$

**Proposition.** The separable degree $[E:F]_s$ divides $[E:F]$.

*Proof.* If $[E:F]$ is infinite, Mathlib uses the value $0$ for it, and each number divides $0$. Let $E/F$ be finite. In characteristic $0$, $E/F$ is separable, and Section 2 gives $[E:F]_s = [E:F]$. In characteristic $p$, the theorem on the two layers in Section 2 gives $[E:F] = [E:F]_s \, [E:F_s]$. $\square$

**Theorem (Transitivity of separability).** Let $F \subseteq E \subseteq K$ be fields. If $E/F$ and $K/E$ are separable, then $K/F$ is separable.

The idea is to reduce to a finite tower, where the separable degree counts.

*Proof.* Let $x \in K$, and let $g = X^n + c_{n-1} X^{n-1} + \dots + c_0 \in E[X]$ be the minimal polynomial of $x$ over $E$. It is separable, since $K/E$ is separable. Put $M = F(c_0, \dots, c_{n-1}) \subseteq E$.

Step 1. Each $c_i$ lies in $E$, so it is separable over $F$. By the theorem on the separable degree and separability in Section 2, $M/F$ is finite and separable, and $[M:F]_s = [M:F]$.

Step 2. The polynomial $g$ lies in $M[X]$, and it is irreducible over $M$, since a factorization over $M$ is also one over $E$. So $g$ is the minimal polynomial of $x$ over $M$. It is separable, so $x$ is separable over $M$, and the proposition on simple extensions gives $[M(x):M]_s = [M(x):M]$.

Step 3. The extension $M(x)/F$ is finite by the tower law (Chapter 1). By the tower law for the separable degree (Section 2),
$$[M(x):F]_s = [M(x):M]_s \, [M:F]_s = [M(x):M] \, [M:F] = [M(x):F].$$
So $M(x)/F$ is separable by the criterion of Section 2, and its element $x$ is separable over $F$. $\square$

Both hypotheses are needed, and the counterexample below shows this for $E/F$. The theorem completes the statement on towers of Section 1: for a tower $F \subseteq E \subseteq K$, $K/F$ is separable if and only if $K/E$ and $E/F$ are separable.

::: mathlib
`Algebra.IsSeparable.trans` · `Mathlib.FieldTheory.SeparableDegree`

The statement takes the tower as `[Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]`, and the two hypotheses as instances `[Algebra.IsSeparable F E] [Algebra.IsSeparable E K]`. It is a theorem, not an instance, since Lean cannot guess the middle field `E`. The form for one element is `IsSeparable.of_algebra_isSeparable_of_isSeparable`, and the proof in Mathlib follows the steps above.

<?decl Algebra.IsSeparable.trans?>
:::

#### The separable closure

Let $F_s$ be the separable closure of $F$ in $E$. Section 2 proves that it is a field.

**Proposition.** An intermediate field $L$ of $E/F$ lies in $F_s$ if and only if $L/F$ is separable. For a set $S \subseteq E$, $F(S)/F$ is separable if and only if each $s \in S$ is separable over $F$.

*Proof.* The first statement is the definition of $F_s$: both sides say that each element of $L$ is separable over $F$. For the second, if $F(S)/F$ is separable, then so is each $s \in S$. Conversely, if $S \subseteq F_s$, then $F(S) \subseteq F_s$ since $F_s$ is a field, and the first statement applies. $\square$

**Proposition.** Let $\sigma \colon F_s \to E$ be an $F$-homomorphism. Then $\sigma(F_s) \subseteq F_s$. So the normal closure of $F_s$ in $E$, the field generated by all the images $\sigma(F_s)$, is $F_s$.

*Proof.* For $x \in F_s$, $\sigma(x)$ is a root of $m_x$, and $m_x$ is irreducible, so $m_x$ is also the minimal polynomial of $\sigma(x)$. It is separable, so $\sigma(x) \in F_s$. The inclusion is one of the maps $\sigma$, so the field generated by the images contains $F_s$, and by the first statement it is $F_s$. $\square$

### Examples

**Example (A tower of square roots).** Let $p$ be an odd prime, $F = \mathbb{F}_p(t)$, and let $u$ be a root of $X^4 - t$ in an extension. Put $E = F(u^2)$ and $K = F(u)$. The element $u^2$ is a root of $X^2 - t$, whose derivative $2X$ is not $0$, so $E/F$ is separable by the proposition on simple extensions. Over $E$, $u$ is a root of $X^2 - u^2$, with the derivative $2X \neq 0$, so $K/E$ is separable. The theorem gives that $K/F$ is separable. A direct check agrees: $X^4 - t$ is irreducible by the criterion of Eisenstein at $t$ (Chapter 2), and $X \cdot 4X^3 - 4(X^4 - t) = 4t$ is a unit of $F$, so $X^4 - t$ and its derivative are coprime.

**Counterexample (The hypothesis on $E/F$).** Let $F = \mathbb{F}_p(t)$ and $E = K = F(s)$ with $s^p = t$. Then $K/E$ is separable, since $K = E$. But $E/F$ is not separable (Section 1), and so $K/F$ is not separable.

**Example (Separable degrees of polynomials).** Let $p$ be odd, $F = \mathbb{F}_p(t)$ and $f = X^{2p} - t$. Then $f = g(X^p)$ with $g = X^2 - t$ separable. By the corollary, $\deg_s f = \deg g = 2$, and $2$ divides $\deg f = 2p$. This agrees with the example on the two layers in Section 2.

**Example (A transcendental extension).** Let $E = F(X)$. For each $n \ge 1$ the substitution $X \mapsto X^n$ is an $F$-embedding of $F(X)$ into itself, and so into $\overline{E}$. These embeddings are distinct, so $\operatorname{Emb}_F(E)$ is infinite, and Mathlib gives $[E:F]_s = 0$.

### The library around it

- `Field.embEquivOfEquiv`: the transport of embeddings along an isomorphism `E ≃ₐ[F] K`, as an equivalence `Field.Emb F E ≃ Field.Emb F K`.
- `Field.finSepDegree_eq_of_equiv`: isomorphic extensions have the same `Field.finSepDegree`.
- `Field.embEquivOfAdjoinSplits`: the change of the target, for `adjoin F S = ⊤` and minimal polynomials that split in `K`.
- `Field.finSepDegree_eq_of_adjoin_splits`: under the same hypotheses, `Field.finSepDegree F E = Nat.card (E →ₐ[F] K)`.
- `Field.embEquivOfIsAlgClosed`: the change of the target to an algebraically closed `K`, for an algebraic `E / F`.
- `Field.finSepDegree_eq_of_isAlgClosed`: the count of the $F$-homomorphisms into an algebraically closed field.
- `Field.embProdEmbOfIsAlgebraic`: the product decomposition `Field.Emb F E × Field.Emb E K ≃ Field.Emb F K` for `K / E` algebraic.
- `Field.infinite_emb_of_transcendental`: an instance, `Infinite (Field.Emb F E)` under `[Algebra.Transcendental F E]`.
- `AlgEquiv.separableClosure`: the isomorphism of the separable closures induced by `E ≃ₐ[F] K`.
- `Polynomial.natSepDegree_le_natDegree`: `f.natSepDegree ≤ f.natDegree`.
- `Polynomial.natSepDegree_eq_natDegree_iff`: for `f ≠ 0`, equality holds if and only if `f.Separable`.
- `Polynomial.natSepDegree_eq_of_splits`: the count of the distinct elements of `f.aroots E` when `f` splits over `E`.
- `Polynomial.natSepDegree_eq_of_isAlgClosed`: the same count over an algebraically closed `E`.
- `Polynomial.natSepDegree_expand`: `(expand F (q ^ n) f).natSepDegree = f.natSepDegree` under `[ExpChar F q]`.
- `Polynomial.HasSeparableContraction.natSepDegree_eq`: the separable degree is the degree `hf.degree` of the separable contraction.
- `Irreducible.natSepDegree_dvd_natDegree`: `f.natSepDegree ∣ f.natDegree` for an irreducible `f`.
- `IntermediateField.finSepDegree_adjoin_simple_eq_finrank_iff`: for `α` algebraic, the two degrees of `F⟮α⟯` agree if and only if `IsSeparable F α`.
- `IntermediateField.isSeparable_adjoin_simple_iff_isSeparable`: `Algebra.IsSeparable F F⟮x⟯ ↔ IsSeparable F x`.
- `Field.finSepDegree_dvd_finrank`: `finSepDegree F E ∣ finrank F E`, with no hypothesis, by the junk value $0$ of `Module.finrank`.
- `le_separableClosure_iff`: `L ≤ separableClosure F E ↔ Algebra.IsSeparable F L`.
- `IntermediateField.isSeparable_adjoin_iff_isSeparable`: `Algebra.IsSeparable F (adjoin F S) ↔ ∀ x ∈ S, IsSeparable F x`.
- `separableClosure.normalClosure_eq_self`: the normal closure `IntermediateField.normalClosure` of the separable closure in `E` is the separable closure.

The separable degree of a polynomial is `Polynomial.natSepDegree`, defined as the number of distinct roots in `f.SplittingField`. The cardinal version of the separable degree, for infinite extensions, is `Field.sepDegree`, and `Field.finSepDegree_eq` compares the two.

### Exercises

1. (A) Compute $\deg_s f$ for $f = X^{p^2} - t$ and for $f = (X^2 - t)^p (X - 1)$ over $\mathbb{F}_p(t)$, with $p$ odd.
2. (A) Let $F$ be infinite. Show that the substitutions $X \mapsto X + a$ with $a \in F$ are distinct $F$-embeddings of $F(X)$ into itself.
3. (B) Let $F \subseteq E \subseteq K$ be fields with $K/F$ algebraic. Show that $K/F$ is separable if and only if $K/E$ and $E/F$ are separable.
4. (B) Let $F \subseteq E \subseteq K$ with $E/F$ separable and $K/F$ algebraic. Show that the separable closure of $F$ in $K$ equals the separable closure of $E$ in $K$.
5. (B) Let $\alpha$ and $\beta$ be separable over $F$. Show that $\alpha + \beta$ and $\alpha \beta$ are separable over $F$, with the proposition on $F(S)$.
6. (B) Let $F = \mathbb{Q}$ and $E = K = \mathbb{Q}(\sqrt[3]{2})$, with $i$ the identity. Find two isomorphisms $j$ of $\overline{\mathbb{Q}}$ that extend $i$ and give different transports of embeddings. So the transport is not canonical.
7. (C) Let $f \in F[X]$ be irreducible of characteristic $p$, and $f = g(X^{p^e})$ with $g$ separable. Show that each root of $f$ in a splitting field has the multiplicity $p^e$.

### Notes and history

The notation $[E:F]_s$ for the separable degree is the notation of the standard textbooks, such as the Algebra of Lang.

### Reference

<?reference?>
