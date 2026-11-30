---
title: Symmetric polynomials and Newton's identities
kind: theory
modules:
  - Mathlib.RingTheory.MvPolynomial.Homogeneous
  - Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
  - Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
explains:
  E3: [MvPolynomial.sum_homogeneousComponent, MvPolynomial.IsSymmetric, MvPolynomial.mul_esymm_eq_sum, MvPolynomial.esymm]
  E2: []
  E1: auto
families: []
requires: [V06.C05, V09.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Symmetric polynomials and Newton's identities

### Overview

The coefficients of a monic polynomial are, up to sign, the elementary symmetric functions of its roots: $(T - x_1)(T - x_2) = T^2 - (x_1 + x_2) T + x_1 x_2$. The sums of powers of the roots, such as $x_1^2 + x_2^2$, are also symmetric, and Newton's identities express them through the coefficients. This section proves three basic facts. A polynomial is the sum of its homogeneous components. The symmetric polynomials form a subalgebra that contains the homogeneous components of each of its elements. Newton's identities hold over every commutative ring, with a proof by a sign reversing involution. Section 10 of this chapter is the guide to the library on these topics.

### Definitions

Let $R$ be a commutative ring and $\sigma$ a set of variables. Section 1 of this chapter defines the ring $R[\sigma]$, the degree $|a|$ of a monomial $x^a$, the total degree $\deg f$, and the homogeneous component $f_d$ of degree $d$, the sum of the terms $c_a x^a$ of $f$ with $|a| = d$.

A bijection $e \colon \sigma \to \sigma$ is a permutation of the variables. By the universal property of Section 1 there is exactly one $R$-algebra homomorphism $\operatorname{ren}_e \colon R[\sigma] \to R[\sigma]$ with $\operatorname{ren}_e(x_i) = x_{e(i)}$. On a monomial, $\operatorname{ren}_e(x^a) = x^b$ with $b(e(i)) = a(i)$, so $|b| = |a|$. The map $\operatorname{ren}_e$ is bijective, with inverse $\operatorname{ren}_{e^{-1}}$.

**Definition (Symmetric polynomial).** A polynomial $\varphi \in R[\sigma]$ is symmetric if $\operatorname{ren}_e(\varphi) = \varphi$ for every permutation $e$ of $\sigma$.

The symmetric polynomials are the polynomials that do not see the order of the variables. They appear as the coefficients of $\prod_i (T - x_i)$, as the discriminant, and as every expression in the roots of an equation that does not depend on how the roots are numbered.

The first properties follow from the fact that each $\operatorname{ren}_e$ is an $R$-algebra homomorphism.

1. Constants are symmetric, and sums, products and $R$-multiples of symmetric polynomials are symmetric. So the symmetric polynomials form an $R$-subalgebra of $R[\sigma]$.
2. A polynomial $\varphi = \sum c_a x^a$ is symmetric if and only if $c_{a \circ e} = c_a$ for every monomial $a$ and every permutation $e$. Indeed, the coefficient of $x^a$ in $\operatorname{ren}_e(\varphi)$ is $c_{a \circ e}$.

Now let $\sigma$ be finite with $n$ elements. For $A \subseteq \sigma$ write $x^A = \prod_{i \in A} x_i$. For $k \ge 0$ the elementary symmetric polynomial and the power sum are
$$e_k = \sum_{A \subseteq \sigma,\ |A| = k} x^A, \qquad p_k = \sum_{i \in \sigma} x_i^k.$$
So $e_0 = 1$, $e_k = 0$ for $k > n$, and $p_0 = n$. A permutation $e$ maps the subsets of size $k$ bijectively to the subsets of size $k$, and it permutes the terms $x_i^k$. So $e_k$ and $p_k$ are symmetric. They are also homogeneous of degree $k$.

**Definition (Elementary symmetric polynomial).** Let $\sigma$ be finite with $n$ elements and let $k \ge 0$. The elementary symmetric polynomial of degree $k$ is the sum of the products of $k$ distinct variables,
$$e_k = \sum_{A \subseteq \sigma,\ |A| = k} \ \prod_{i \in A} x_i \in R[\sigma].$$

::: mathlib
`MvPolynomial.esymm` · `Mathlib.RingTheory.MvPolynomial.Symmetric.Defs`

`MvPolynomial.esymm σ R k` is `∑ t ∈ powersetCard k univ, ∏ i ∈ t, X i` for `[Fintype σ]` over a `CommSemiring`. The product formula below is `MvPolynomial.prod_C_add_X_eq_sum_esymm`, with `Polynomial.X` in the role of $T$ and the variables $x_i$ as constants. The link with the elementary symmetric functions of a multiset is `MvPolynomial.esymm_eq_multiset_esymm`.

<?decl MvPolynomial.esymm?>
:::

The polynomials $e_k$ are the coefficients of the polynomial whose roots are the variables. In the polynomial ring $R[\sigma][T]$,
$$\prod_{i \in \sigma} (T + x_i) = \sum_{k = 0}^{n} e_k \, T^{n - k}.$$
To see this, expand the product: for each $i$ choose the factor $T$ or the factor $x_i$. The choice of $x_i$ exactly for $i \in A$ gives the term $x^A T^{n - |A|}$, and the terms with $|A| = k$ add up to $e_k T^{n - k}$. Replace each $x_i$ by $-x_i$. As $e_k$ is homogeneous of degree $k$, this gives the formula of Vieta, $\prod_i (T - x_i) = \sum_k (-1)^k e_k T^{n - k}$. This is why the $e_k$ appear in the theory of equations, and the fundamental theorem of Section 10 says that they generate all symmetric polynomials. The first properties are these.

1. $e_0 = 1$, $e_1 = \sum_i x_i$, $e_n = \prod_i x_i$, and $e_k = 0$ for $k > n$, because $\sigma$ has no subset with more than $n$ elements.
2. $e_k$ has $\binom{n}{k}$ terms, each with the coefficient $1$. It is homogeneous of degree $k$ and symmetric.
3. A ring homomorphism $R \to S$ maps $e_k$ over $R$ to $e_k$ over $S$, because the definition uses only the coefficient $1$.

::: mathlib
`MvPolynomial.IsSymmetric` · `Mathlib.RingTheory.MvPolynomial.Symmetric.Defs`

`φ.IsSymmetric` is `∀ e : Equiv.Perm σ, rename e φ = φ`, for any type `σ` of variables over a `CommSemiring`. Property 1 is `MvPolynomial.IsSymmetric.add`, `MvPolynomial.IsSymmetric.mul`, `MvPolynomial.IsSymmetric.C` and the subalgebra `MvPolynomial.symmetricSubalgebra` with `MvPolynomial.mem_symmetricSubalgebra`. The families `MvPolynomial.esymm σ R k` and `MvPolynomial.psum σ R k` need `[Fintype σ]`, and their symmetry is `MvPolynomial.esymm_isSymmetric` and `MvPolynomial.psum_isSymmetric`.

<?decl MvPolynomial.IsSymmetric?>
:::

### Theorems and proofs

**Theorem (Sum of the homogeneous components).** Let $f \in R[\sigma]$. Then
$$f = \sum_{d = 0}^{\deg f} f_d.$$
The decomposition is unique: if $f = \sum_{d = 0}^{N} g_d$ with each $g_d$ homogeneous of degree $d$, then $g_d = f_d$ for all $d \le N$, and $f_d = 0$ for $d > N$.

*Proof.* Compare the coefficients of a monomial $x^a$. The coefficient of $x^a$ in $f_d$ is $c_a$ if $|a| = d$, and $0$ otherwise. If $|a| \le \deg f$, exactly one term of the sum, the term $d = |a|$, contributes, and the coefficient of $x^a$ in the sum is $c_a$. If $|a| > \deg f$, then $c_a = 0$ by the definition of the total degree, and no term of the sum contributes. So both sides have the same coefficients. For the uniqueness, fix $a$. Only $g_{|a|}$ can contain $x^a$, so the coefficient of $x^a$ in $g_{|a|}$ is $c_a$ when $|a| \le N$, and $c_a = 0$ when $|a| > N$. So $g_d$ is the sum of the terms $c_a x^a$ of $f$ with $|a| = d$, that is $g_d = f_d$. $\square$

::: mathlib
`MvPolynomial.sum_homogeneousComponent` · `Mathlib.RingTheory.MvPolynomial.Homogeneous`

The statement `∑ i ∈ Finset.range (φ.totalDegree + 1), homogeneousComponent i φ = φ` over a `CommSemiring`. Here `MvPolynomial.homogeneousComponent n` is an $R$-linear map, its coefficients are `MvPolynomial.coeff_homogeneousComponent`, and it vanishes above the total degree, `MvPolynomial.homogeneousComponent_eq_zero`. The uniqueness is the statement that `MvPolynomial.decomposition` is a direct sum decomposition into the submodules `MvPolynomial.homogeneousSubmodule σ R n`.

<?decl MvPolynomial.sum_homogeneousComponent?>
:::

**Proposition (Components of a symmetric polynomial).** If $\varphi \in R[\sigma]$ is symmetric, then each homogeneous component $\varphi_d$ is symmetric.

*Proof.* Let $e$ be a permutation. The map $\operatorname{ren}_e$ sends the term $c_a x^a$ to a term of the same degree $|a|$. So $\operatorname{ren}_e(\varphi_d)$ is the part of degree $d$ of $\operatorname{ren}_e(\varphi)$, that is $\operatorname{ren}_e(\varphi_d) = (\operatorname{ren}_e \varphi)_d = \varphi_d$. $\square$

So the symmetric polynomials are the sums of homogeneous symmetric polynomials, and it is enough to study each degree.

**Theorem (Newton's identities).** Let $\sigma$ be finite, $R$ a commutative ring and $k \ge 0$. In $R[\sigma]$,
$$\sum_{i = 0}^{k - 1} (-1)^i e_i \, p_{k - i} + (-1)^k \, k \, e_k = 0.$$
Equivalently, $k e_k = (-1)^{k+1} \sum_{i = 0}^{k - 1} (-1)^i e_i \, p_{k - i}$.

The idea of the proof is to write the left side as a sum of signed monomials over a finite set, and to pair the elements of the set so that the two monomials of each pair cancel.

*Proof.* For $k = 0$ both sides are $0$. Let $k \ge 1$. Let $P$ be the set of pairs $(A, j)$ with $A \subseteq \sigma$, $j \in \sigma$, $|A| \le k$, and $j \in A$ in the case $|A| = k$. Give the pair the weight
$$w(A, j) = (-1)^{|A|} \, x^A \, x_j^{k - |A|}.$$

First, the sum of the weights is the left side. Group the pairs by $i = |A|$. For $i < k$ the element $j$ is arbitrary, and
$$\sum_{|A| = i} \sum_{j \in \sigma} (-1)^i x^A x_j^{k - i} = (-1)^i \Bigl( \sum_{|A| = i} x^A \Bigr) \Bigl( \sum_j x_j^{k - i} \Bigr) = (-1)^i e_i \, p_{k - i}.$$
For $i = k$ the element $j$ runs over $A$, and the weight is $(-1)^k x^A$. Each $A$ has $k$ elements, so these pairs give $(-1)^k k e_k$.

Second, define a map $\tau \colon P \to P$. If $j \in A$, let $\tau(A, j) = (A \setminus \{j\}, j)$. If $j \notin A$, let $\tau(A, j) = (A \cup \{j\}, j)$. The image is in $P$. In the first case $|A \setminus \{j\}| = |A| - 1 < k$. In the second case $|A| \ne k$, because a pair with $|A| = k$ has $j \in A$; so $|A \cup \{j\}| = |A| + 1 \le k$, and $j \in A \cup \{j\}$. Clearly $\tau \circ \tau$ is the identity, and $\tau$ exchanges the pairs with $j \in A$ and the pairs with $j \notin A$.

Third, $\tau$ reverses the weights. Let $j \notin A$ and $i = |A| < k$. Then
$$w(A \cup \{j\}, j) = (-1)^{i + 1} x^A x_j \cdot x_j^{k - i - 1} = -(-1)^i x^A x_j^{k - i} = -w(A, j).$$

So the sum over $P$ is the sum over the pairs $(A, j)$ with $j \notin A$ of $w(A, j) + w(\tau(A, j)) = 0$. The two parts give the identity. $\square$

The proof uses no division, so the identity holds over every commutative ring. The factor $k$ in front of $e_k$ is the reason why $e_k$ is not always a polynomial in the power sums: in characteristic $p$ the identity for $k = p$ gives no information on $e_p$.

::: mathlib
`MvPolynomial.mul_esymm_eq_sum` · `Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities`

The statement `↑k * esymm σ R k = (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * esymm σ R a.1 * psum σ R a.2` under `[Fintype σ] [CommRing R]`, where `Finset.HasAntidiagonal.antidiagonal k` is the set of pairs $(i, j)$ with $i + j = k$. The form `MvPolynomial.psum_eq_mul_esymm_sub_sum` solves for $p_k$, and `MvPolynomial.sum_antidiagonal_card_esymm_psum_eq_zero` is the identity for $k = n$. The Mathlib proof is the involution above.

<?decl MvPolynomial.mul_esymm_eq_sum?>
:::

### Examples

**Example (A symmetric and a nonsymmetric polynomial).** In $\mathbb{Z}[x, y]$ the only permutations are the identity and the exchange $s$ of $x$ and $y$. The polynomial $x^2 y + x y^2$ is symmetric, since $s$ maps it to $y^2 x + y x^2$, the same polynomial. The polynomial $x^2 y$ is not symmetric: $s$ maps it to $x y^2$. The coefficient criterion says the same: the monomial $a = (2, 1)$ has the coefficient $1$, and $a \circ s = (1, 2)$ has the coefficient $0$. Over $\mathbb{Z}$, $x^2 y + x y^2 = e_1 e_2$ with $e_1 = x + y$ and $e_2 = xy$.

**Example (Vieta in three variables).** Let $\sigma = \{1, 2, 3\}$. Expand
$$(T - x_1)(T - x_2)(T - x_3) = T^3 - e_1 T^2 + e_2 T - e_3,$$
with $e_1 = x_1 + x_2 + x_3$, $e_2 = x_1 x_2 + x_1 x_3 + x_2 x_3$ and $e_3 = x_1 x_2 x_3$. The left side does not change under a permutation of the $x_i$, so the coefficients on the right are symmetric. This is a second proof that $e_1, e_2, e_3$ are symmetric.

**Example (Newton's identities for small $k$).** For $k = 1$ the identity says $e_1 = p_1$. For $k = 2$ it says $2 e_2 = e_1 p_1 - p_2$, so
$$p_2 = e_1^2 - 2 e_2.$$
For $k = 3$ it says $3 e_3 = p_3 - e_1 p_2 + e_2 p_1$, so
$$p_3 = 3 e_3 + e_1 (e_1^2 - 2 e_2) - e_2 e_1 = e_1^3 - 3 e_1 e_2 + 3 e_3.$$
Check at $x_1 = x_2 = x_3 = 1$: $e_1 = 3$, $e_2 = 3$, $e_3 = 1$, and $27 - 27 + 3 = 3 = p_3$. Check at $(x_1, x_2, x_3) = (1, 2, 0)$: $e_1 = 3$, $e_2 = 2$, $e_3 = 0$, and $27 - 18 + 0 = 9 = 1 + 8$.

**Example (Homogeneous components).** Let $f = x^2 + 3xy + y^2 + x + y + 1 \in \mathbb{Z}[x, y]$. Then $\deg f = 2$, and the theorem gives $f = f_0 + f_1 + f_2$ with $f_0 = 1$, $f_1 = x + y$ and $f_2 = x^2 + 3xy + y^2$. The polynomial $f$ is symmetric, and so is each component, as the proposition says. In terms of $e_1 = x + y$ and $e_2 = xy$, $f_2 = e_1^2 + e_2$ and $f_1 = e_1$.

**Counterexample (Characteristic $2$).** Over $\mathbb{F}_2$ the elementary symmetric polynomial $e_2 = xy$ is not a polynomial in the power sums $p_k = x^k + y^k$, $k \ge 1$. Apply the $\mathbb{F}_2$-algebra homomorphism $\mathbb{F}_2[x, y] \to \mathbb{F}_2[t]$ with $x, y \mapsto t$. It maps each $p_k$ to $2 t^k = 0$, so it maps each polynomial in the $p_k$ to a constant. It maps $e_2$ to $t^2$, which is not constant. Newton's identity for $k = 2$ reads $0 = e_1 p_1 - p_2$ here, and it gives no information on $e_2$.

**Example (Elementary symmetric polynomials in four variables).** Let $\sigma = \{1, 2, 3, 4\}$. Then $e_1 = x_1 + x_2 + x_3 + x_4$ and
$$e_2 = x_1 x_2 + x_1 x_3 + x_1 x_4 + x_2 x_3 + x_2 x_4 + x_3 x_4,$$
with $\binom{4}{2} = 6$ terms. Also $e_3 = x_1 x_2 x_3 + x_1 x_2 x_4 + x_1 x_3 x_4 + x_2 x_3 x_4$, $e_4 = x_1 x_2 x_3 x_4$ and $e_5 = 0$. At $x_1 = x_2 = x_3 = x_4 = 1$ the values are $4, 6, 4, 1$. These are the coefficients of $(T + 1)^4 = T^4 + 4T^3 + 6T^2 + 4T + 1$, as the product formula says.

**Example (The coefficients of a polynomial from its roots).** Evaluate $e_1, e_2, e_3$ at $(x_1, x_2, x_3) = (1, 2, 3)$: $e_1 = 6$, $e_2 = 1 \cdot 2 + 1 \cdot 3 + 2 \cdot 3 = 11$ and $e_3 = 6$. The formula of Vieta gives $(T - 1)(T - 2)(T - 3) = T^3 - 6T^2 + 11T - 6$. A direct check: $(T - 1)(T - 2) = T^2 - 3T + 2$, and $(T^2 - 3T + 2)(T - 3) = T^3 - 6T^2 + 11T - 6$.

### The library around it

Section 10 of this chapter is the guide to the library: the complete homogeneous polynomials `MvPolynomial.hsymm`, the grading by `MvPolynomial.homogeneousSubmodule`, the identity of Euler, and the fundamental theorem of symmetric polynomials. The fundamental theorem says that the map $R[y_1, \dots, y_n] \to R[x_1, \dots, x_n]$ with $y_i \mapsto e_i$ is injective with image the symmetric polynomials; it is `MvPolynomial.esymmAlgHom_fin_bijective` and `MvPolynomial.esymmAlgEquiv`. This section does not prove it. A permutation acts by `MvPolynomial.rename`, and `MvPolynomial.rename_esymm` says that a bijection of the variables maps $e_k$ to $e_k$.

### Exercises

1. (A) Show that $x^3 + y^3 + z^3 - 3xyz$ is symmetric, and write it as a polynomial in $e_1, e_2, e_3$.
2. (A) Write the homogeneous components of $(x + y + 1)^3$, and check that each is symmetric.
3. (A) Use Newton's identities to express $p_4$ through $e_1, e_2, e_3, e_4$.
4. (B) Let $n \ge 2$ and let $2$ be a nonzero element of $R$ that is not a zero divisor. Show that $\prod_{i < j} (x_i - x_j)^2$ is symmetric and that $\prod_{i < j} (x_i - x_j)$ is not symmetric in $R[x_1, \dots, x_n]$.
5. (B) Let $K$ be a field of characteristic $0$ and $a_1, \dots, a_n \in K$ with $\sum_i a_i^k = 0$ for $k = 1, \dots, n$. Show that $a_1 = \cdots = a_n = 0$. Hint: show $e_k(a) = 0$ for $k \ge 1$ and compare $\prod_i (T - a_i)$ with $T^n$.
6. (B) Show that a homogeneous polynomial $\varphi$ of degree $d$ is symmetric if and only if it is a linear combination of the orbit sums $\sum_{b} x^b$, where $b$ runs over the monomials of degree $d$ of the form $a \circ e$ for a fixed $a$.
7. (C) Let $h_k$ be the sum of all monomials of degree $k$ in $x_1, \dots, x_n$. Prove that $\sum_{i = 0}^{k} (-1)^i e_i h_{k - i} = 0$ for $k \ge 1$, either with a sign reversing involution or with the product $\prod_i (1 - x_i T) \cdot \prod_i (1 - x_i T)^{-1}$ in $R[x_1, \dots, x_n][[T]]$.
8. (A) Show that $e_k(1, \dots, 1) = \binom{n}{k}$ and that $\prod_{i \in \sigma} (1 + x_i) = \sum_{k = 0}^{n} e_k$. Compute $e_2(1, 2, 3, 4)$ in two ways: from the definition, and from $e_2 = \frac{1}{2}(e_1^2 - p_2)$.

### Notes and history

Newton's identities are named after Isaac Newton, and some texts add the name of Albert Girard. The fundamental theorem of symmetric polynomials is classical and is in every text on Galois theory. The proof of Newton's identities by a sign reversing involution is the combinatorial proof of Zeilberger, which the Mathlib file cites.

### Reference

<?reference?>
