---
title: The discriminant and the different
kind: theory
modules:
  - Mathlib.RingTheory.Discriminant
  - Mathlib.RingTheory.DedekindDomain.Different
explains:
  E3: [differentIdeal]
  E2: [Algebra.discr_of_matrix_vecMul, Algebra.discr_zero_of_not_linearIndependent, Algebra.discr_not_zero_of_basis, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, Algebra.discr_isIntegral, Algebra.discr_mul_isIntegral_mem_adjoin, aeval_derivative_mem_differentIdeal, differentIdeal_eq_differentIdeal_mul_differentIdeal]
  E1: auto
lower:
  Algebra.discr_of_matrix_vecMul: "the change of family rule for the discriminant, a one line computation with the trace matrix"
  Algebra.discr_zero_of_not_linearIndependent: "the vanishing of the discriminant of a dependent family, a short linear algebra lemma"
  Algebra.discr_not_zero_of_basis: "the nonvanishing of the discriminant of a basis, a restatement of the nondegeneracy of the trace form"
  Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two: "the formula of the discriminant by the embeddings, a computation tool from the formula of the trace as a sum of conjugates"
  Algebra.discr_isIntegral: "the integrality of the discriminant of integral elements, a short consequence of the integrality of traces"
  Algebra.discr_mul_isIntegral_mem_adjoin: "the bound on integral elements by the discriminant of a power basis, a lemma by Cramer's rule"
  aeval_derivative_mem_differentIdeal: "the membership of the derivative of the minimal polynomial in the different, a corollary of conductor_mul_differentIdeal"
  differentIdeal_eq_differentIdeal_mul_differentIdeal: "the tower formula of the different, a property of the different ideal, which has E3 here"
families: []
requires: [V10.C01, V11]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The discriminant and the different

### Overview

Section 3 of this chapter describes how a prime $\mathfrak p$ of a Dedekind domain $A$ factors in an extension $B$. Only finitely many primes ramify, and two invariants of the extension find them. The discriminant of a basis is an element of the base field; it is a determinant of traces, and it is easy to compute. The different is an ideal of $B$; its prime factors are exactly the ramified primes of $B$. Section 5 lists the library around these invariants. This section proves the basic properties of the discriminant, and it treats the different ideal in full: its definition by the trace dual, its first properties, the element $f'(x)$ in it, and its behaviour in a tower.

Throughout, $A$ is an integrally closed domain with fraction field $K$, $L/K$ is a finite separable extension of degree $n$, and $B$ is the integral closure of $A$ in $L$. When $A$ is a Dedekind domain, $B$ is a Dedekind domain by Section 1, and $L$ is the fraction field of $B$. The trace $\mathrm{Tr} = \mathrm{Tr}_{L/K}$ is the trace of Volume 11.

### Definitions

**Definition (Discriminant of a family).** Let $B$ be an $A$-algebra and $b = (b_1, \dots, b_n)$ a family in $B$. The trace matrix of $b$ is $T(b) = (\mathrm{Tr}_{B/A}(b_i b_j))_{i,j}$, and the discriminant of $b$ is $\mathrm{disc}(b) = \det T(b) \in A$.

This is `Algebra.discr A b`, with the trace matrix `Algebra.traceMatrix A b`. Section 5 gives the box and the list of formulas.

**Definition (Trace dual).** For a $B$-submodule $I$ of $L$, the trace dual of $I$ is
$$I^\vee = \{ x \in L \mid \mathrm{Tr}(xa) \in A \text{ for all } a \in I \}.$$
It is a $B$-submodule of $L$: if $x \in I^\vee$ and $c \in B$, then $\mathrm{Tr}(cxa) = \mathrm{Tr}(x(ca))$ and $ca \in I$. In Mathlib it is `Submodule.traceDual A K I`.

The ring $B$ is in its own dual $B^\vee$. Indeed, for $x, a \in B$ the product $xa$ is integral over $A$, so its trace is an element of $K$ that is integral over $A$ (`Algebra.isIntegral_trace`). Since $A$ is integrally closed, the trace is in $A$. The module $B^\vee$ is the inverse different, or codifferent, of $B$ over $A$.

**Definition (Different ideal).** Let $A$ be an integrally closed domain and $B$ a Dedekind domain that is a torsion free $A$-algebra. The different of $B$ over $A$ is the ideal
$$\mathfrak D_{B/A} = (B^\vee)^{-1} \cap B$$
of $B$, the inverse of the trace dual of $B$, read as an ideal. When $L/K$ is finite and separable and $B$ is finite over $A$, the trace dual $B^\vee$ is a nonzero fractional ideal of $B$, and then $\mathfrak D_{B/A} = (B^\vee)^{-1}$ exactly.

::: mathlib
`differentIdeal` · `Mathlib.RingTheory.DedekindDomain.Different`

The different `differentIdeal A B : Ideal B`, defined as the preimage in `B` of `1 / Submodule.traceDual A (FractionRing A) 1`. The identity `coeIdeal_differentIdeal` says that its image in the fractional ideals of `L` is `(FractionalIdeal.dual A K 1)⁻¹`, and `differentIdeal_ne_bot` says that it is nonzero for a finite separable extension.

<?decl differentIdeal?>
:::

Motivation. The discriminant of a basis depends on the basis, and it is only an element of $K$. Over a principal ideal domain such as $\mathbb Z$, the discriminant of an $A$-basis of $B$ is well defined up to the square of a unit, and its prime factors are the ramified primes of $A$. Over a general Dedekind domain, $B$ need not be free over $A$, and the discriminant ideal of $B$ over $A$ is the ideal of $A$ generated by the discriminants of all bases of $L$ in $B$. The different is a finer invariant. It is an ideal of $B$ and not of $A$, so it sees the primes of $B$ one by one. The theorem of Section 5 says that a prime $P$ of $B$ divides $\mathfrak D_{B/A}$ if and only if $P$ is ramified over $A$. The discriminant ideal is the norm of the different. For a number field, Mathlib has this link as `NumberField.absNorm_differentIdeal`: the absolute norm of the different of the ring of integers is the absolute value of the discriminant. Volume 12 treats it.

First properties. Let $A$ be a Dedekind domain, $L/K$ finite and separable, and $B$ the integral closure of $A$ in $L$.

1. $\mathfrak D_{B/A}$ is an integral ideal of $B$. Indeed $B \subseteq B^\vee$, and inversion reverses inclusions of nonzero fractional ideals, so $(B^\vee)^{-1} \subseteq B^{-1} = B$.
2. $\mathfrak D_{B/A}$ is nonzero, `differentIdeal_ne_bot`. Choose a basis $b$ of $L$ over $K$ with all $b_i \in B$, and let $d = \mathrm{disc}(b)$. Then $d \ne 0$ by the propositions below. Each $x \in B^\vee$ has the form $x = \sum c_j b_j$ with $c_j \in K$, and $T(b)c = (\mathrm{Tr}(x b_i))_i \in A^n$. By Cramer's rule $d c_j \in A$, so $d B^\vee \subseteq B$. So $B^\vee$ is a nonzero fractional ideal, and its inverse is nonzero. The Lean form of the inclusion is `isIntegral_discr_mul_of_mem_traceDual`.
3. $\mathfrak D_{B/A} = B$ if and only if $B^\vee = B$, since inversion is a bijection on nonzero fractional ideals.
4. The dual of a nonzero fractional ideal $I$ is $I^\vee = B^\vee I^{-1} = (\mathfrak D_{B/A} I)^{-1}$. So the different determines all the trace duals. This is `FractionalIdeal.dual_eq_mul_inv` of Section 5.

### Theorems and proofs

**Discriminants of families.** The first four results are linear algebra over $K$ and over $A$.

**Proposition (Change of family).** Let $b = (b_1, \dots, b_n)$ be a family in an $A$-algebra $B$ and $P$ an $n \times n$ matrix over $A$. Let $b'_j = \sum_i b_i P_{ij}$. Then $\mathrm{disc}(b') = \det(P)^2 \, \mathrm{disc}(b)$.

*Proof.* The trace is $A$-linear, so $\mathrm{Tr}(b'_k b'_l) = \sum_{i,j} P_{ik} \mathrm{Tr}(b_i b_j) P_{jl}$. So $T(b') = P^{t} \, T(b) \, P$, and the determinant is multiplicative with $\det P^{t} = \det P$. $\square$

::: mathlib
`Algebra.discr_of_matrix_vecMul` · `Mathlib.RingTheory.Discriminant`

The rule `discr A (b ᵥ* P.map (algebraMap A B)) = P.det ^ 2 * discr A b`, with the row vector `b` times the matrix `P`. Section 5 has the companion `Algebra.discr_of_matrix_mulVec` for `P *ᵥ b`.

<?decl Algebra.discr_of_matrix_vecMul?>
:::

**Proposition (Dependent families).** Let $A$ be a domain. If the family $b$ is not linearly independent over $A$, then $\mathrm{disc}(b) = 0$.

*Proof.* Choose $c \in A^n$, $c \ne 0$, with $\sum_j c_j b_j = 0$. For each $i$, $\sum_j \mathrm{Tr}(b_i b_j) c_j = \mathrm{Tr}(b_i \sum_j c_j b_j) = 0$, so $T(b) c = 0$. A square matrix over a domain with a nonzero vector in its kernel has determinant zero, as one sees over the fraction field of $A$. $\square$

::: mathlib
`Algebra.discr_zero_of_not_linearIndependent` · `Mathlib.RingTheory.Discriminant`

From `¬LinearIndependent A b`, the equation `Algebra.discr A b = 0`, for a domain `A`.

<?decl Algebra.discr_zero_of_not_linearIndependent?>
:::

**Proposition (Bases of a separable extension).** Let $L/K$ be finite and separable, and let $b$ be a basis of $L$ over $K$. Then $\mathrm{disc}(b) \ne 0$.

*Proof.* The trace form $(x, y) \mapsto \mathrm{Tr}(xy)$ of a finite separable extension is nondegenerate, `traceForm_nondegenerate` in Volume 11. The matrix of a nondegenerate bilinear form in a basis is invertible, and $T(b)$ is this matrix. $\square$

::: mathlib
`Algebra.discr_not_zero_of_basis` · `Mathlib.RingTheory.Discriminant`

For a basis `b : Module.Basis ι K L` of a finite separable extension, `Algebra.discr K b ≠ 0`.

<?decl Algebra.discr_not_zero_of_basis?>
:::

**Proposition (Discriminant by embeddings).** Let $L/K$ be finite and separable, $E$ an algebraically closed field over $K$, and $\sigma_1, \dots, \sigma_n$ the $K$-embeddings of $L$ into $E$. For a family $b$ of $n$ elements of $L$, the image of $\mathrm{disc}(b)$ in $E$ is $\det(\sigma_i(b_j))^2$.

*Proof.* Let $M = (\sigma_k(b_j))_{k,j}$. For a separable extension, $\mathrm{Tr}(x) = \sum_k \sigma_k(x)$ in $E$, `trace_eq_sum_embeddings`. So the image of $\mathrm{Tr}(b_i b_j)$ is $\sum_k \sigma_k(b_i) \sigma_k(b_j)$, that is, the image of $T(b)$ is $M^{t} M$. Take determinants. $\square$

::: mathlib
`Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two` · `Mathlib.RingTheory.Discriminant`

The equation `algebraMap K E (discr K b) = (embeddingsMatrixReindex K E b e).det ^ 2`, where `e : ι ≃ (L →ₐ[K] E)` numbers the embeddings. The Vandermonde form for a power basis, `Algebra.discr_powerBasis_eq_prod`, is in Section 5.

<?decl Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two?>
:::

**Integral elements.** Now let $R$ be a subring of $K$. The next two results bound the integral elements of $L$.

**Proposition (Integrality of the discriminant).** If each $b_i$ is integral over $R$, then $\mathrm{disc}(b)$ is integral over $R$.

*Proof.* Each product $b_i b_j$ is integral over $R$, so its trace is integral over $R$, `Algebra.isIntegral_trace`. The integral elements of $K$ over $R$ form a subring, and the determinant is a polynomial in the entries. $\square$

::: mathlib
`Algebra.discr_isIntegral` · `Mathlib.RingTheory.Discriminant`

From `∀ i, IsIntegral R (b i)`, the conclusion `IsIntegral R (Algebra.discr K b)`, for a tower `R → K → L`.

<?decl Algebra.discr_isIntegral?>
:::

**Proposition (Bound on integral elements).** Let $R$ be integrally closed with fraction field $K$, let $\alpha \in L$ be integral over $R$ with $L = K(\alpha)$, and let $d = \mathrm{disc}(1, \alpha, \dots, \alpha^{n-1})$. Then $d z \in R[\alpha]$ for each $z \in L$ that is integral over $R$.

*Proof.* Write $z = \sum_j c_j \alpha^j$ with $c_j \in K$. Then $\mathrm{Tr}(z \alpha^i) = \sum_j \mathrm{Tr}(\alpha^{i+j}) c_j$, so $T c = t$ with $t_i = \mathrm{Tr}(z \alpha^i)$. Each $z\alpha^i$ is integral, so $t_i$ is in $K$ and integral over $R$, so $t_i \in R$. The entries of $T$ are in $R$ for the same reason, and $\det T = d \ne 0$. By Cramer's rule, $d c_j$ is a determinant with entries in $R$, so $d c_j \in R$ and $d z = \sum_j (d c_j) \alpha^j \in R[\alpha]$. $\square$

::: mathlib
`Algebra.discr_mul_isIntegral_mem_adjoin` · `Mathlib.RingTheory.Discriminant`

For a power basis `B` of `L` over `K` with `IsIntegral R B.gen`, and `z` integral over `R`, the membership `Algebra.discr K B.basis • z ∈ Algebra.adjoin R {B.gen}`. So the ring of integers lies between $R[\alpha]$ and $d^{-1}R[\alpha]$.

<?decl Algebra.discr_mul_isIntegral_mem_adjoin?>
:::

**The different of a generator.** Let $A$ be a Dedekind domain, and $x \in B$ with $L = K(x)$. Let $f$ be the minimal polynomial of $x$ over $A$. Section 5 states the formula $\mathfrak f(x) \cdot \mathfrak D_{B/A} = (f'(x))$ with the conductor $\mathfrak f(x)$ of $A[x]$ in $B$, `conductor_mul_differentIdeal`. Its key input is Euler's lemma, `traceForm_dualSubmodule_adjoin`: the trace dual of $A[x]$ is $f'(x)^{-1} A[x]$.

**Proposition ($f'(x)$ lies in the different).** In this setting, $f'(x) \in \mathfrak D_{B/A}$.

*Proof.* Since $A[x] \subseteq B$, the trace dual reverses the inclusion: $B^\vee \subseteq A[x]^\vee = f'(x)^{-1} A[x]$. So $f'(x) B^\vee \subseteq A[x] \subseteq B$. By the definition of the different as $\{ y \in B \mid y B^\vee \subseteq B \}$, the element $f'(x)$ is in $\mathfrak D_{B/A}$. $\square$

::: mathlib
`aeval_derivative_mem_differentIdeal` · `Mathlib.RingTheory.DedekindDomain.Different`

From `Algebra.adjoin K {algebraMap B L x} = ⊤`, the membership `aeval x (derivative (minpoly A x)) ∈ differentIdeal A B`. The proof in Mathlib uses `conductor_mul_differentIdeal`.

<?decl aeval_derivative_mem_differentIdeal?>
:::

So, when $B = A[x]$, the conductor is $B$ and $\mathfrak D_{B/A} = (f'(x))$.

**The different of a tower.** Let $A \subseteq B \subseteq C$ be Dedekind domains, each finite over the one below, with fraction fields $K \subseteq L \subseteq M$ and $M/K$ separable.

**Theorem (Tower formula).** $\mathfrak D_{C/A} = \mathfrak D_{C/B} \cdot \mathfrak D_{B/A} C$.

*Proof.* Write $C^{\vee A}$ and $C^{\vee B}$ for the trace duals of $C$ over $A$ and over $B$, and $J = B^{\vee A} = \mathfrak D_{B/A}^{-1}$. By transitivity of the trace, $\mathrm{Tr}_{M/K} = \mathrm{Tr}_{L/K} \circ \mathrm{Tr}_{M/L}$ (`Algebra.trace_trace`). So $x \in C^{\vee A}$ if and only if the $B$-module $\mathrm{Tr}_{M/L}(xC)$ lies in $J$. Since $J$ is invertible, this holds if and only if $\mathrm{Tr}_{M/L}(x J^{-1} C) = J^{-1} \mathrm{Tr}_{M/L}(xC) \subseteq B$, that is, $x J^{-1} C \subseteq C^{\vee B}$. So $C^{\vee A} = C^{\vee B} \cdot JC$, and the inverses give the formula. $\square$

::: mathlib
`differentIdeal_eq_differentIdeal_mul_differentIdeal` · `Mathlib.RingTheory.DedekindDomain.Different`

The equation `differentIdeal A C = differentIdeal B C * (differentIdeal A B).map (algebraMap B C)`. The statement for the inverse differents is `FractionalIdeal.dual_eq_dual_mul_dual`.

<?decl differentIdeal_eq_differentIdeal_mul_differentIdeal?>
:::

With the theorem of Section 5 on ramified primes, the tower formula shows that a prime of $C$ is unramified over $A$ if and only if it is unramified over $B$ and its prime of $B$ is unramified over $A$.

### Examples

**Example (The Gaussian integers).** Let $A = \mathbb Z$ and $B = \mathbb Z[i]$, with the basis $b = (1, i)$. The traces are $\mathrm{Tr}(1) = 2$, $\mathrm{Tr}(i) = 0$ and $\mathrm{Tr}(i^2) = -2$, so $T(b) = \mathrm{diag}(2, -2)$ and $\mathrm{disc}(b) = -4$. With the two embeddings, the identity and complex conjugation, the matrix $(\sigma_k(b_j))$ is $\begin{pmatrix} 1 & i \\ 1 & -i \end{pmatrix}$, with determinant $-2i$ and square $-4$, as the proposition on embeddings says. Here $B = \mathbb Z[x]$ for $x = i$ with $f = X^2 + 1$. The conductor is $B$, so $\mathfrak D_{B/\mathbb Z} = (f'(i)) = (2i) = (2)$. Since $2 = -i(1+i)^2$, the different is $(1+i)^2$. Its only prime factor is $(1+i)$, so $(1+i)$ is the only ramified prime of $\mathbb Z[i]$. This agrees with $2 = -i(1+i)^2$ and with the fact that an odd prime $p$ is a product of distinct primes or stays prime.

**Example (The Eisenstein integers).** Let $L = \mathbb Q(\sqrt{-3})$ and $\alpha = \sqrt{-3}$. The trace matrix of $(1, \alpha)$ is $\mathrm{diag}(2, -6)$, so $d = \mathrm{disc}(1, \alpha) = -12$. The bound on integral elements gives $B \subseteq \frac{1}{12} \mathbb Z[\alpha]$, and indeed $\omega = (1 + \alpha)/2$ is integral and not in $\mathbb Z[\alpha]$. The ring of integers is $B = \mathbb Z[\omega]$, where $\omega$ has minimal polynomial $X^2 - X + 1$. So $\mathfrak D_{B/\mathbb Z} = (2\omega - 1) = (\sqrt{-3})$, and $3$ is the only ramified prime. The conductor formula gives the same answer from $\alpha$: the conductor of $\mathbb Z[\alpha]$ in $B$ is $2B$, and $2B \cdot \mathfrak D_{B/\mathbb Z} = (f'(\alpha)) = (2\sqrt{-3})$.

**Example (A dependent family).** In $\mathbb Z[i]$ over $\mathbb Z$, the family $(1, 2)$ is not linearly independent. Its trace matrix is $\begin{pmatrix} 2 & 4 \\ 4 & 8 \end{pmatrix}$, with determinant $0$. With $P = \begin{pmatrix} 1 & 2 \\ 0 & 0 \end{pmatrix}$, the family is $b P$ for $b = (1, i)$, and $\det(P)^2 \, \mathrm{disc}(b) = 0$, as the change of family rule says.

### The library around it

The module `Mathlib.RingTheory.Discriminant` defines `Algebra.discr` and proves the rules of this section, with the power basis formulas of Section 5. The module `Mathlib.RingTheory.DedekindDomain.Different` defines `Submodule.traceDual`, `FractionalIdeal.dual` and `differentIdeal`, and proves the conductor formula, the tower formula and the criterion for ramified primes. The bound `pow_sub_one_dvd_differentIdeal` says that $P^{e-1}$ divides the different when $P^e$ divides $\mathfrak p B$. The discriminant of a number field and the link `NumberField.absNorm_differentIdeal` are in Volume 12.

- `Algebra.discr_of_matrix_vecMul`: the change of family rule with the matrix on the right.
- `Algebra.discr_zero_of_not_linearIndependent`: a dependent family has discriminant zero.
- `Algebra.discr_not_zero_of_basis`: a basis of a separable extension has nonzero discriminant.
- `aeval_derivative_mem_differentIdeal`: $f'(x) \in \mathfrak D_{B/A}$ for a generator $x$.

Common errors of a learner:

- `differentIdeal A B` needs the instances `[IsDedekindDomain B]` and `[Module.IsTorsionFree A B]`, but most of its properties also need `Module.Finite A B` and the separability of `FractionRing B` over `FractionRing A`.
- The trace dual `Submodule.traceDual A K 1` is the inverse different, not the different. The different is an ideal of `B`, and the dual is a submodule of `L`.
- The bound `Algebra.discr_mul_isIntegral_mem_adjoin` uses the discriminant over the field `K`, written `Algebra.discr K B.basis`, not a discriminant over `R`.

### Exercises

1. (A) Compute $\mathrm{disc}(1, \sqrt d)$ over $\mathbb Z$ for a squarefree integer $d$, and compare it with $\mathrm{disc}(1, (1 + \sqrt d)/2)$ when $d \equiv 1 \pmod 4$.
2. (A) Show that $\mathfrak D_{B/A} = B$ if and only if $\mathrm{Tr}(xB) \subseteq A$ implies $x \in B$ for every $x \in L$.
3. (A) Show that $\mathrm{disc}(u b_1, b_2, \dots, b_n) = u^2 \mathrm{disc}(b)$ for $u \in A$, with the change of family rule.
4. (B) Let $d \equiv 2, 3 \pmod 4$ be squarefree and $B = \mathbb Z[\sqrt d]$. Prove that $\mathfrak D_{B/\mathbb Z} = (2 \sqrt d)$, and find the ramified primes.
5. (B) Let $\alpha$ be a root of $X^3 - 2$. Show that $3\alpha^2$ lies in the different of the ring of integers of $\mathbb Q(\alpha)$ over $\mathbb Z$, and that the different divides $(6)$.
6. (B) Let $A \subseteq B \subseteq C$ be as in the tower formula. Prove that if $B/A$ and $C/B$ are unramified at all primes, then so is $C/A$.
7. (C) Use the bound on integral elements with $\alpha = \sqrt[3]{2}$ and $\mathrm{disc}(1, \alpha, \alpha^2) = -108$ to show that the ring of integers of $\mathbb Q(\alpha)$ lies in $\frac{1}{108}\mathbb Z[\alpha]$. Then show that it is $\mathbb Z[\alpha]$, with Eisenstein's criterion at $2$ and at $3$.

### Notes and history

The discriminant and the different are the classical invariants of ramification in algebraic number theory. The definition of the different by the trace dual works for every Dedekind extension with a separable extension of fraction fields. Another classical definition uses the ideal generated by the elements $f'(x)$ for the elements $x \in B$ with $L = K(x)$. For rings of integers of number fields it agrees with the trace definition. For a smooth curve over a field, the different is the divisor of the ramification in the Riemann Hurwitz formula. Mathlib defines `differentIdeal` with the trace dual, as in this section, and proves the formulas of the different by fractional ideals.

### Reference

<?reference?>
