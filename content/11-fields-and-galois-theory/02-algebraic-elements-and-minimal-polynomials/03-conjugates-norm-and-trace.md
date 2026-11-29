---
title: Conjugates, norm and trace
kind: theory
modules:
  - Mathlib.FieldTheory.Minpoly.IsConjRoot
  - Mathlib.FieldTheory.Minpoly.ConjRootClass
  - Mathlib.RingTheory.Norm.Defs
  - Mathlib.RingTheory.Norm.Basic
  - Mathlib.RingTheory.Norm.Transitivity
  - Mathlib.RingTheory.Trace.Defs
  - Mathlib.RingTheory.Trace.Basic
  - Mathlib.RingTheory.Trace.Quotient
  - Mathlib.RingTheory.NormTrace
  - Mathlib.FieldTheory.NormalizedTrace
explains:
  E3: [IsConjRoot, Algebra.norm, Algebra.trace, Algebra.norm_eq_prod_roots, trace_eq_sum_roots, isConjRoot_iff_mem_minpoly_rootSet]
  E2: [Algebra.norm_eq_matrix_det, Algebra.trace_eq_matrix_trace, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, PowerBasis.trace_gen_eq_nextCoeff_minpoly, trace_eq_finrank_mul_minpoly_nextCoeff, Algebra.norm_norm, Algebra.trace_trace, Algebra.norm_algebraMap, Algebra.trace_algebraMap, Algebra.norm_eq_zero_iff, Algebra.traceForm, traceForm_nondegenerate, trace_eq_sum_embeddings, Algebra.norm_eq_prod_embeddings, Algebra.norm_eq_one_of_not_exists_basis, Algebra.trace_eq_zero_of_not_exists_basis, ConjRootClass, isConjRoot_of_algEquiv, Algebra.normalizedTrace, notMem_iff_exists_ne_and_isConjRoot, isConjRoot_iff_exists_algEquiv, Algebra.normalizedTrace_self, Algebra.normalizedTrace_intermediateField, Algebra.normalizedTrace_trans, Module.Basis.traceDual, Module.Basis.traceDual_powerBasis_eq, Algebra.trace_algebraMap_of_basis, Algebra.trace_trace_of_basis]
  E1: auto
lower:
  Module.Basis.traceDual: "the dual basis of a nondegenerate bilinear form, used for discriminants in number theory"
  Module.Basis.traceDual_powerBasis_eq: "an explicit formula for Module.Basis.traceDual, used in number theory for the different"
  traceForm_nondegenerate: "a consequence of trace_eq_sum_embeddings and the independence of characters, with a proof of three sentences"
  trace_eq_sum_embeddings: "the form of trace_eq_sum_roots for a separable extension, where each root is the image of one embedding"
  Algebra.trace_algebraMap: "the formula for the trace of a scalar, a direct computation"
  Algebra.trace_algebraMap_of_basis: "the version of Algebra.trace_algebraMap with an explicit basis"
  Algebra.trace_trace: "the transitivity of the trace, a computation with a product basis"
  Algebra.trace_trace_of_basis: "the version of Algebra.trace_trace with explicit bases"
  Algebra.normalizedTrace: "a variant of Algebra.trace for algebraic extensions of infinite degree in characteristic zero: the trace over the simple extension divided by its degree"
  Algebra.normalizedTrace_self: "the API of Algebra.normalizedTrace: its value for the trivial extension"
  Algebra.normalizedTrace_intermediateField: "the API of Algebra.normalizedTrace: its compatibility with an intermediate field"
  Algebra.normalizedTrace_trans: "the analogue for Algebra.normalizedTrace of the transitivity Algebra.trace_trace"
  notMem_iff_exists_ne_and_isConjRoot: "a consequence of the theorem on the embeddings of a simple extension: a separable element outside K has a second root of its minimal polynomial"
  isConjRoot_iff_exists_algEquiv: "the form for IsConjRoot of Normal.minpoly_eq_iff_mem_orbit, which Chapter 5, Section 1 proves"
families: []
requires: [V11.C01, V07.C05]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Conjugates, norm and trace

### Overview

The numbers $\sqrt 2$ and $-\sqrt 2$ cannot be told apart by an equation over $\mathbb{Q}$: they have the same minimal polynomial. Such elements are conjugate. This section proves that the embeddings of $K(\alpha)$ into a field $E$ correspond to the roots of $m_\alpha$ in $E$. So the conjugates of $\alpha$ are the possible images of $\alpha$. This count of embeddings is the start of Galois theory.

The section then defines two maps $L \to K$ for a finite extension: the norm and the trace. They are the determinant and the trace of the multiplication map $x \mapsto \alpha x$ on the $K$-vector space $L$. The section computes them from the coefficients of $m_\alpha$ and expresses them as the product and the sum of the conjugates.

The section needs Section 2, Chapter 1, and the determinant, the trace, the characteristic polynomial and the theorem of Cayley-Hamilton from Volume 7, Chapter 5.

### Definitions

**Definition (Conjugates).** Let $L/K$ be an extension and $\alpha, \beta \in L$ algebraic over $K$. Then $\beta$ is conjugate to $\alpha$ over $K$ if $m_{\alpha,K} = m_{\beta,K}$. Equivalently, $m_{\alpha,K}(\beta) = 0$: then $m_\alpha$ is monic, irreducible and has the root $\beta$, so it is $m_\beta$ by Section 2.

::: mathlib
`IsConjRoot` · `Mathlib.FieldTheory.Minpoly.IsConjRoot`

`IsConjRoot R x y` is defined as `minpoly R x = minpoly R y`. It is an equivalence relation, and the type of classes is `ConjRootClass K L`. For a non integral `x` the junk value `minpoly R x = 0` makes all non integral elements conjugate to each other, so the useful lemmas take `IsIntegral`. The second form of the definition is `isConjRoot_iff_mem_minpoly_rootSet`, and an automorphism `s` gives `isConjRoot_of_algEquiv x s : IsConjRoot R x (s x)`.

<?decl isConjRoot_iff_mem_minpoly_rootSet?>

<?decl IsConjRoot?>
:::

**Definition (Norm and trace).** Let $L/K$ be finite and $\alpha \in L$. Let $\mu_\alpha \colon L \to L$, $x \mapsto \alpha x$, the multiplication by $\alpha$, a $K$-linear map. The norm and the trace of $\alpha$ are
$$N_{L/K}(\alpha) = \det \mu_\alpha, \qquad \operatorname{Tr}_{L/K}(\alpha) = \operatorname{tr} \mu_\alpha.$$

Since $\mu_{\alpha\beta} = \mu_\alpha \circ \mu_\beta$ and $\mu_{\alpha + \beta} = \mu_\alpha + \mu_\beta$, the norm is multiplicative and the trace is $K$-linear. For $a \in K$, $\mu_a$ is $a$ times the identity, so $N(a) = a^n$ and $\operatorname{Tr}(a) = na$ with $n = [L:K]$. If $\alpha \neq 0$, then $\mu_\alpha$ is invertible with the inverse $\mu_{\alpha^{-1}}$, so $N(\alpha) \neq 0$.

::: mathlib
`Algebra.norm` · `Mathlib.RingTheory.Norm.Defs`

`Algebra.norm R : S →* R` is a monoid homomorphism, for any `R`-algebra `S`. It is the determinant of `Algebra.lmul R S s` when `S` has a finite basis over `R`, and the junk value `1` otherwise (`Algebra.norm_eq_one_of_not_exists_basis`). For a basis `b`, `Algebra.norm_eq_matrix_det` computes it as the determinant of `Algebra.leftMulMatrix b s`. The rules of the text are `Algebra.norm_algebraMap : norm R (algebraMap R S x) = x ^ finrank R S` and `Algebra.norm_eq_zero_iff`.

<?decl Algebra.norm?>
:::

::: mathlib
`Algebra.trace` · `Mathlib.RingTheory.Trace.Defs`

`Algebra.trace R S : S →ₗ[R] R` is an `R`-linear map, with the junk value `0` when there is no finite basis (`Algebra.trace_eq_zero_of_not_exists_basis`). `Algebra.trace_eq_matrix_trace` computes it with a basis, and `Algebra.trace_algebraMap` gives `trace R S (algebraMap R S x) = finrank R S • x`. Note the two explicit arguments: `Algebra.trace K L x`, but `Algebra.norm K x`.

<?decl Algebra.trace?>
:::

### Theorems and proofs

**Theorem (Embeddings of a simple extension).** Let $\alpha$ be algebraic over $K$ with minimal polynomial $m$, and let $E/K$ be an extension. The map $\sigma \mapsto \sigma(\alpha)$ is a bijection from the set of $K$-algebra homomorphisms $K(\alpha) \to E$ to the set of roots of $m$ in $E$. In particular there are at most $\deg m$ such homomorphisms.

*Proof.* Let $\sigma \colon K(\alpha) \to E$ fix $K$. Then $m(\sigma(\alpha)) = \sigma(m(\alpha)) = 0$, since $\sigma$ fixes the coefficients. So $\sigma(\alpha)$ is a root. The map is injective: each element of $K(\alpha) = K[\alpha]$ is $f(\alpha)$ with $f \in K[X]$, and $\sigma(f(\alpha)) = f(\sigma(\alpha))$ is determined by $\sigma(\alpha)$.

The map is surjective. Let $\beta \in E$ with $m(\beta) = 0$. Evaluation at $\beta$ is a $K$-algebra map $K[X] \to E$, and its kernel contains $m$. So it induces $K[X]/(m) \to E$, with $X \mapsto \beta$. Compose with the isomorphism $K(\alpha) \cong K[X]/(m)$ of Section 2, which sends $\alpha$ to the class of $X$. The result $\sigma$ satisfies $\sigma(\alpha) = \beta$. A polynomial of degree $n$ has at most $n$ roots in a field. $\square$

So $\alpha$ has exactly $\deg m$ images in $E$ when $m$ has $\deg m$ distinct roots in $E$. Chapter 4 calls such an $m$ separable.

::: mathlib
`IntermediateField.algHomAdjoinIntegralEquiv` · `Mathlib.FieldTheory.IntermediateField.Adjoin.Basic`

`algHomAdjoinIntegralEquiv F hα : (F⟮α⟯ →ₐ[F] K) ≃ {x // x ∈ (minpoly F α).aroots K}` is the bijection of the theorem. `aroots` is the multiset of roots in `K`. The count `IntermediateField.card_algHom_adjoin_integral` gives `deg m` homomorphisms when `m` is separable and splits in `K`.

<?decl IntermediateField.algHomAdjoinIntegralEquiv?>
:::

**Corollary.** Let $\alpha \in L$ be algebraic over $K$, and let $m_\alpha$ have $\deg m_\alpha$ distinct roots in $L$. Then $\alpha \notin K$ if and only if $\alpha$ has a conjugate $\beta \in L$ with $\beta \neq \alpha$.

*Proof.* If $\alpha \in K$, then $m_\alpha = X - \alpha$, and $\alpha$ is its only root. If $\alpha \notin K$, then $\deg m_\alpha \ge 2$, so $m_\alpha$ has at least two distinct roots in $L$. A root $\beta \neq \alpha$ is a conjugate of $\alpha$, by the definition. $\square$

::: mathlib
`notMem_iff_exists_ne_and_isConjRoot` · `Mathlib.FieldTheory.Minpoly.IsConjRoot`

The hypotheses are `IsSeparable K x` and that `minpoly K x` splits in `L`. The conclusion is `x ∉ ⊥ ↔ ∃ y, x ≠ y ∧ IsConjRoot K x y`, where `⊥` is the image of `K` in the lattice of intermediate fields.

<?decl notMem_iff_exists_ne_and_isConjRoot?>
:::

**Proposition.** Let $L/K$ be a normal extension and $\alpha, \beta \in L$. Then $\beta$ is conjugate to $\alpha$ over $K$ if and only if $\sigma(\beta) = \alpha$ for some automorphism $\sigma$ of $L$ over $K$.

*Proof idea.* An automorphism $\sigma$ over $K$ fixes the coefficients of $m_\beta$, so $m_\beta(\sigma(\beta)) = 0$, and $\sigma(\beta)$ is a conjugate of $\beta$. For the converse, the theorem above gives a $K$-embedding $K(\beta) \to L$ with $\beta \mapsto \alpha$. The theorem on conjugates of Chapter 5, Section 1 extends it to an automorphism of $L$ when $L/K$ is finite and normal. For an infinite normal extension, the same argument extends the embedding to $L$ by the extension theorem for algebraic closures (Chapter 3). $\square$

::: mathlib
`isConjRoot_iff_exists_algEquiv` · `Mathlib.FieldTheory.Minpoly.IsConjRoot`

Under `[Normal K L]`, the statement `IsConjRoot K x y ↔ ∃ σ : Gal(L/K), σ y = x`. It is the form for `IsConjRoot` of `Normal.minpoly_eq_iff_mem_orbit`.

<?decl isConjRoot_iff_exists_algEquiv?>
:::

**Theorem (Norm and trace from the minimal polynomial).** Let $L/K$ be finite, $\alpha \in L$, and $m_\alpha = X^n + c_{n-1}X^{n-1} + \dots + c_0$. Let $d = [L:K(\alpha)]$. Then the characteristic polynomial of $\mu_\alpha$ on $L$ is $m_\alpha^d$, and
$$\operatorname{Tr}_{L/K}(\alpha) = -d\,c_{n-1}, \qquad N_{L/K}(\alpha) = \bigl((-1)^n c_0\bigr)^d.$$

*Proof.* First let $L = K(\alpha)$, so $d = 1$. Let $\chi$ be the characteristic polynomial of $\mu_\alpha$. It is monic of degree $n = [K(\alpha):K]$. By Cayley-Hamilton (Volume 7, Chapter 5), $\chi(\mu_\alpha) = 0$. Apply this map to $1 \in L$: $\chi(\mu_\alpha)(1) = \chi(\alpha) \cdot 1 = \chi(\alpha)$, since $\mu_\alpha^k(1) = \alpha^k$. So $\chi(\alpha) = 0$, and $m_\alpha$ divides $\chi$. Both are monic of degree $n$, so $\chi = m_\alpha$.

In general, let $\beta_1, \dots, \beta_d$ be a basis of $L$ over $K(\alpha)$. By the tower law, the elements $\alpha^i\beta_j$ with $0 \leq i < n$ form a basis of $L$ over $K$. The subspace $V_j$ spanned by $\beta_j, \alpha\beta_j, \dots, \alpha^{n-1}\beta_j$ is stable under $\mu_\alpha$, and $x \mapsto x\beta_j$ is an isomorphism $K(\alpha) \to V_j$ that commutes with $\mu_\alpha$. So the matrix of $\mu_\alpha$ is block diagonal, with $d$ blocks, each the matrix of $\mu_\alpha$ on $K(\alpha)$. The characteristic polynomial is $m_\alpha^d$.

For a monic $\chi$ of degree $N$, the trace is minus the coefficient of $X^{N-1}$, and the determinant is $(-1)^N\chi(0)$. For $\chi = m_\alpha^d$, the coefficient of $X^{nd-1}$ is $d\,c_{n-1}$, and $\chi(0) = c_0^d$. So $N(\alpha) = (-1)^{nd}c_0^d$. $\square$

**Corollary (Product and sum of conjugates).** In the setting of the theorem, suppose $m_\alpha = (X - \alpha_1)\cdots(X - \alpha_n)$ in some extension $E$ of $K$. Then
$$\operatorname{Tr}_{L/K}(\alpha) = d\,(\alpha_1 + \dots + \alpha_n), \qquad N_{L/K}(\alpha) = (\alpha_1 \cdots \alpha_n)^d.$$

*Proof.* Expand the product: $c_{n-1} = -(\alpha_1 + \dots + \alpha_n)$ and $c_0 = (-1)^n\alpha_1\cdots\alpha_n$. $\square$

The roots are counted with multiplicity. Chapter 3 constructs a field $E$ in which $m_\alpha$ splits.

::: mathlib
`Algebra.norm_eq_prod_roots` · `Mathlib.RingTheory.Norm.Transitivity`

For `hF : (map (algebraMap K F) (minpoly K x)).Splits`, the statement is `algebraMap K F (norm K x) = ((minpoly K x).aroots F).prod ^ finrank K⟮x⟯ L`. The power `finrank K⟮x⟯ L` is the $d$ of the theorem. The case $L = K(\alpha)$ with a power basis is `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly : norm R pb.gen = (-1) ^ pb.dim * coeff 0`.

<?decl Algebra.norm_eq_prod_roots?>
:::

::: mathlib
`trace_eq_sum_roots` · `Mathlib.RingTheory.Trace.Basic`

The statement is `algebraMap K F (trace K L x) = finrank K⟮x⟯ L • ((minpoly K x).aroots F).sum`, under the same splitting hypothesis and `[FiniteDimensional K L]`. The coefficient forms are `PowerBasis.trace_gen_eq_nextCoeff_minpoly : trace K S pb.gen = -(minpoly K pb.gen).nextCoeff` and `trace_eq_finrank_mul_minpoly_nextCoeff`. Here `nextCoeff` is the coefficient $c_{n-1}$.

<?decl trace_eq_sum_roots?>
:::

**Theorem (Transitivity).** For finite extensions $K \subseteq E \subseteq L$, $N_{L/K} = N_{E/K} \circ N_{L/E}$ and $\operatorname{Tr}_{L/K} = \operatorname{Tr}_{E/K} \circ \operatorname{Tr}_{L/E}$.

*Proof idea.* For the trace, let $(e_i)$ be a basis of $E/K$ and $(f_j)$ a basis of $L/E$, so that $(e_i f_j)$ is a basis of $L/K$. Write $\alpha f_j = \sum_k a_{kj} f_k$ with $a_{kj} \in E$. The coefficient of $e_i f_j$ in $\alpha e_i f_j$ is the coefficient of $e_i$ in $a_{jj} e_i$. The sum over $i$ and $j$ is $\sum_j \operatorname{Tr}_{E/K}(a_{jj}) = \operatorname{Tr}_{E/K}(\operatorname{Tr}_{L/E}(\alpha))$. The proof for the norm needs the determinant of a block matrix with commuting blocks, and this volume does not give it. $\square$

In Mathlib the transitivity is `Algebra.trace_trace` and `Algebra.norm_norm`; the version with explicit bases is `Algebra.trace_trace_of_basis`.

**Definition (Trace form).** For $L/K$ finite, the trace form is the symmetric bilinear form $(x, y) \mapsto \operatorname{Tr}_{L/K}(xy)$ on $L$.

In Mathlib it is `Algebra.traceForm`. For separable extensions the sums over roots become sums over embeddings into an algebraically closed field $E$: by `trace_eq_sum_embeddings`, $\operatorname{Tr}_{L/K}(x) = \sum_\sigma \sigma(x)$, over the $K$-embeddings $\sigma \colon L \to E$, and `Algebra.norm_eq_prod_embeddings` is the analogue for the norm.

**Proposition (Nondegenerate trace form).** Let $L/K$ be finite and separable. Then the trace form is nondegenerate.

*Proof.* Let $x \neq 0$ with $\operatorname{Tr}(xy) = 0$ for each $y \in L$. With $y = x^{-1}z$, the trace is $0$ on $L$. By `trace_eq_sum_embeddings` the sum of the distinct embeddings $\sigma \colon L \to E$ is then $0$, which contradicts the independence of characters of Dedekind (Chapter 5, Section 2). $\square$

**Definition (Trace dual basis).** Let $L/K$ be finite and separable and $(b_i)$ a basis of $L/K$. The trace dual basis is the basis $(b_i^\vee)$ with $\operatorname{Tr}(b_i^\vee b_j) = 1$ for $i = j$ and $0$ for $i \neq j$. It exists and is unique by the proposition.

**Proposition (Dual of a power basis).** Let $L = K(\alpha)$ be separable over $K$, $f$ the minimal polynomial of $\alpha$, of degree $n$, and $f/(X - \alpha) = \sum_{i<n} a_i X^i$ in $L[X]$. Then the trace dual basis of $1, \alpha, \dots, \alpha^{n-1}$ is $(a_i / f'(\alpha))$.

*Proof idea.* For $j < n$, interpolation at the $n$ distinct roots $\sigma(\alpha)$ of $f$ gives $\sum_\sigma \sigma\big(f/(X - \alpha)\big)\,\sigma(\alpha)^j / \sigma(f'(\alpha)) = X^j$. The coefficient of $X^i$ is $\operatorname{Tr}(a_i \alpha^j / f'(\alpha))$. $\square$

::: mathlib
`Module.Basis.traceDual_powerBasis_eq` · `Mathlib.RingTheory.Trace.Basic`

The dual basis is `b.traceDual`, defined by `Module.Basis.traceDual` from `traceForm_nondegenerate`. For a power basis `pb`, the value at `i` is `(minpolyDiv K pb.gen).coeff i / aeval pb.gen (derivative (minpoly K pb.gen))`.

<?decl Module.Basis.traceDual_powerBasis_eq?>
:::

The trace $\operatorname{Tr}_{L/K}$ needs a finite extension. In characteristic zero, a division by the degree extends it to each algebraic extension.

**Definition (Normalized trace).** Let $K$ be a field of characteristic zero and $L/K$ an algebraic extension. The normalized trace of $a \in L$ is $T_{L/K}(a) = [K(a):K]^{-1} \operatorname{Tr}_{K(a)/K}(a)$.

The normalized trace gives a $K$-linear map $L \to K$ with $T_{L/K}(1) = 1$, also when $[L:K]$ is infinite. The key fact is that each finite intermediate field $E$ with $a \in E$ gives the same value: $T_{L/K}(a) = [E:K]^{-1} \operatorname{Tr}_{E/K}(a)$. For the proof, transitivity gives $\operatorname{Tr}_{E/K}(a) = \operatorname{Tr}_{K(a)/K}(\operatorname{Tr}_{E/K(a)}(a)) = [E:K(a)] \operatorname{Tr}_{K(a)/K}(a)$, and $[E:K] = [E:K(a)]\,[K(a):K]$. For $a, b \in L$, the field $E = K(a, b)$ is finite, so the key fact with this $E$ gives the additivity, and it also gives $T_{L/K}(ca) = c \, T_{L/K}(a)$ for $c \in K$.

**Proposition (Normalized trace).** Let $K$ have characteristic zero.

(a) $T_{K/K}$ is the identity of $K$.

(b) If $L/K$ is algebraic and $E$ is an intermediate field, then $T_{L/K}(a) = T_{E/K}(a)$ for $a \in E$.

(c) If $K \subseteq E \subseteq L$ are algebraic extensions, then $T_{E/K} \circ T_{L/E} = T_{L/K}$.

*Proof.* For (a), $K(a) = K$ for $a \in K$, and $\operatorname{Tr}_{K/K}(a) = a$. For (b), the field $K(a)$ is the same in $E$ and in $L$. For (c), let $a \in L$ and let $m$ be its minimal polynomial over $E$, of degree $d$. Let $E_0 \subseteq E$ be the field that the coefficients of $m$ generate over $K$. It is generated by finitely many algebraic elements, so it is finite over $K$. The polynomial $m$ is monic and irreducible over $E$, so also over $E_0$, and it is the minimal polynomial of $a$ over $E_0$. By the theorem on norm and trace from the minimal polynomial, $\operatorname{Tr}_{E(a)/E}(a)$ and $\operatorname{Tr}_{E_0(a)/E_0}(a)$ are both $-c_{d-1}$, with $c_{d-1}$ the coefficient of $X^{d-1}$ in $m$. So $b = T_{L/E}(a) = d^{-1} \operatorname{Tr}_{E_0(a)/E_0}(a)$, and $b \in E_0$. The key fact for $E_0 \subseteq E$ and for $E_0(a) \subseteq L$, with transitivity, gives $T_{L/K}(a) = [E_0(a):K]^{-1} \operatorname{Tr}_{E_0/K}(d b) = [E_0:K]^{-1} \operatorname{Tr}_{E_0/K}(b) = T_{E/K}(b)$. $\square$

### Examples

**Example (Quadratic fields).** Let $d \in \mathbb{Q}$ not be a square and $L = \mathbb{Q}(\sqrt d)$ with the basis $1, \sqrt d$. For $\alpha = a + b\sqrt d$, $\alpha \cdot 1 = a + b\sqrt d$ and $\alpha\sqrt d = bd + a\sqrt d$. So the matrix of $\mu_\alpha$ is
$$\begin{pmatrix} a & bd \\ b & a \end{pmatrix}, \qquad N(\alpha) = a^2 - db^2, \qquad \operatorname{Tr}(\alpha) = 2a.$$
The conjugates are $a \pm b\sqrt d$, with the product $a^2 - db^2$ and the sum $2a$. For $d = 2$, $N(1 + \sqrt 2) = -1$. The norm is multiplicative, so $N((1 + \sqrt 2)^k) = (-1)^k$. Each $(1 + \sqrt 2)^k$ lies in $\mathbb{Z}[\sqrt 2]$ with its inverse $(-1)^k(1 - \sqrt 2)^k$, so $\mathbb{Z}[\sqrt 2]$ has infinitely many units.

**Example (A cube root).** Let $c = \sqrt[3]{2}$ and $L = \mathbb{Q}(c)$, with $m_c = X^3 - 2$. Then $\operatorname{Tr}(c) = 0$ and $N(c) = (-1)^3 \cdot (-2) = 2$. The conjugates are $c, c\omega, c\omega^2$ with $\omega = e^{2\pi i/3}$, and $c^3\omega^3 = 2$ and $c(1 + \omega + \omega^2) = 0$ agree. Only the root $c$ is real, so by the theorem on embeddings, $\mathbb{Q}(c)$ has exactly one embedding into $\mathbb{R}$, and three into $\mathbb{C}$. For $\alpha = c^2$, the theorem with $d = 1$ applies to $m_{c^2} = X^3 - 4$, so $N(c^2) = 4 = N(c)^2$.

**Example (The trace form can vanish).** The nondegeneracy of the trace form needs separability. Let $K = \mathbb{F}_p(t)$ and $L = K(s)$ with $s^p = t$. Chapter 4 shows that $X^p - t$ is irreducible, so $[L:K] = p$ with the basis $1, s, \dots, s^{p-1}$. Then $\operatorname{Tr}(1) = p = 0$ in $K$. For $0 < i < p$, the element $s^i$ generates $L$, since $\gcd(i, p) = 1$, and it is a root of $X^p - t^i$. This polynomial is then its minimal polynomial, with $c_{p-1} = 0$, so $\operatorname{Tr}(s^i) = 0$. By linearity the trace is $0$ on all of $L$, and the trace form is $0$.

### The library around it

`Mathlib.FieldTheory.NormalizedTrace` treats the normalized trace.

- `Algebra.trace_algebraMap_of_basis`: for a basis indexed by `ι`, `trace R S (algebraMap R S x) = Fintype.card ι • x`, the formula $\operatorname{Tr}(a) = na$ of the definition.
- `Algebra.normalizedTrace`: for `CharZero F` and `Algebra.IsIntegral F K`, `Algebra.normalizedTrace F K : K →ₗ[F] F` is the trace of $x$ from $F(x)$ to $F$, divided by $[F(x):F]$; `Algebra.normalizedTrace_def` gives this formula.
- `Algebra.normalizedTrace_self`: it states `Algebra.normalizedTrace F F = LinearMap.id`.
- `Algebra.normalizedTrace_intermediateField`: for an intermediate field `E` and `a : E`, the normalized trace of `a` from `K` equals its normalized trace from `E`.
- `Algebra.normalizedTrace_trans`: for a tower `F`, `E`, `K` of algebraic extensions in characteristic zero, it states that the composition of `Algebra.normalizedTrace E K`, with its scalars restricted to `F`, and `Algebra.normalizedTrace F E` is `Algebra.normalizedTrace F K`.

**Common errors of a learner.** The first error is to forget the exponent $d$: the norm of $\sqrt 2$ from $\mathbb{Q}(\sqrt 2, \sqrt 3)$ to $\mathbb{Q}$ is $(-2)^2 = 4$, not $-2$. The second error is to use `Algebra.norm` for an infinite extension: the junk value $1$ makes each statement trivial.

### Exercises

1. (A) Compute $N$ and $\operatorname{Tr}$ of $3 + 2\sqrt 5$ from $\mathbb{Q}(\sqrt 5)$ to $\mathbb{Q}$. Hint: the formula for quadratic fields.

2. (A) Find the conjugates of $\sqrt 2 + \sqrt 3$ over $\mathbb{Q}$ and over $\mathbb{Q}(\sqrt 2)$. Hint: the two minimal polynomials of Section 2.

3. (A) Compute $\operatorname{Tr}$ and $N$ of $1 + c$ from $\mathbb{Q}(\sqrt[3]{2})$ to $\mathbb{Q}$. Hint: $m_{1+c}(X) = m_c(X - 1)$.

4. (B) Show that $N_{L/K}(\alpha) \neq 0$ for $\alpha \neq 0$ using the minimal polynomial, not the inverse. Hint: $c_0 \neq 0$ since $m_\alpha$ is irreducible.

5. (B) How many $\mathbb{Q}$-embeddings does $\mathbb{Q}(\sqrt 2, \sqrt 3)$ have into $\mathbb{C}$? Hint: extend in two steps with the theorem on embeddings.

6. (B) Compute $N$ and $\operatorname{Tr}$ of $\sqrt 2$ and of $\sqrt 2 + \sqrt 3$ from $\mathbb{Q}(\sqrt 2, \sqrt 3)$ to $\mathbb{Q}$. Hint: $d = 2$ for $\sqrt 2$ and $d = 1$ for $\sqrt 2 + \sqrt 3$.

7. (B) Show that $x^2 - 2y^2 = 7$ has infinitely many integer solutions. Hint: $N(3 + \sqrt 2) = 7$ and multiply by powers of $3 + 2\sqrt 2$.

8. (B) Let $L/K$ be finite with $[L:K] = n$ nonzero in $K$. Show that $\operatorname{Tr}_{L/K}$ is surjective. Hint: $\operatorname{Tr}(a/n) = a$ for $a \in K$.

9. (C) Show that the units of $\mathbb{Z}[\sqrt 2]$ are the numbers $\pm(1 + \sqrt 2)^k$ with $k \in \mathbb{Z}$. Hint: for a unit $u > 1$, choose $k$ with $1 \leq u(1 + \sqrt 2)^{-k} < 1 + \sqrt 2$. For a unit $v = a + b\sqrt 2$ in this interval, the conjugate satisfies $|a - b\sqrt 2| = 1/v$, and this bounds $a$ and $b$.

### Notes and history

The norm and the trace come from the theory of algebraic numbers of the nineteenth century, where they were defined as the product and the sum of the conjugates. Mathlib defines them by the determinant, for each finite free algebra.

### Reference

<?reference?>
