---
title: The proof of the product formula
kind: theory
modules:
  - Mathlib.NumberTheory.NumberField.ProductFormula
explains:
  E3: [NumberField.prod_abs_eq_one]
  E1: auto
families: []
requires: [V10.C04, V12.C05, V14.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The proof of the product formula

### Overview

For a nonzero rational number $x$, the identity
$$\lvert x \rvert \cdot \prod_p \lvert x \rvert_p = 1$$
holds, where $\lvert x \rvert_p = p^{-v_p(x)}$ is the $p$-adic absolute value of Chapter 5. The proof is short: write $x = \pm \prod_p p^{v_p(x)}$, so $\lvert x \rvert = \prod_p p^{v_p(x)}$, and this is the inverse of $\prod_p \lvert x \rvert_p$. The identity says that the places of $\mathbb{Q}$ are not independent: if $x$ is small at some places, then it is large at other places.

This section proves the same identity for a number field $K$. The places of $K$ are the infinite places of Section 4 and the finite places of Section 6. With the correct normalization, the product of all the absolute values of $x \in K^\times$ is again $1$. The normalization is the key point. At a finite place $\mathfrak p$ the absolute value is $\lvert x \rvert_{\mathfrak p} = N(\mathfrak p)^{-v_{\mathfrak p}(x)}$, with the size $N(\mathfrak p) = \lvert \mathcal{O}_K / \mathfrak p \rvert$ of the residue field in place of a prime number. At a complex place the absolute value enters with the exponent $2$.

The product formula is the base of the theory of heights of Section 8. A height measures the arithmetic size of a point by a product over all places, and the product formula makes this product independent of the choice of the homogeneous coordinates. It also gives the first properties of the adele ring: the diagonal image of $K^\times$ lies in the ideles of norm $1$.

The proof has two halves. Both halves compute the absolute value $\lvert N_{K/\mathbb{Q}}(x) \rvert$ of the norm of $x$. The infinite half gives $\lvert N_{K/\mathbb{Q}}(x) \rvert$, because the norm is the product of the conjugates of $x$. The finite half gives $\lvert N_{K/\mathbb{Q}}(x) \rvert^{-1}$, because the norm of the principal ideal $(x)$ is $\lvert N_{K/\mathbb{Q}}(x) \rvert$ and unique factorization of ideals splits this norm into local factors. The product of the two halves is $1$.

### Definitions

Let $K$ be a number field of degree $n$ with ring of integers $\mathcal{O}_K$.

**Definition (Infinite places and multiplicities).** An infinite place $w$ of $K$ is an absolute value $w(x) = \lvert \sigma(x) \rvert$, where $\sigma : K \to \mathbb{C}$ is a field embedding. The embeddings $\sigma$ and $\bar\sigma$ give the same place. The place is real if $\sigma(K) \subseteq \mathbb{R}$, and complex otherwise. Its multiplicity $m_w$ is $1$ for a real place and $2$ for a complex place (`NumberField.InfinitePlace.mult`, `NumberField.InfinitePlace.mult_isReal`, `NumberField.InfinitePlace.mult_isComplex`).

A real place comes from exactly one embedding, and a complex place comes from exactly two embeddings. So the number of embeddings is $\sum_w m_w = r_1 + 2 r_2 = n$ (`NumberField.InfinitePlace.card_add_two_mul_card_eq_rank`).

**Definition (Absolute norm of an ideal).** For a nonzero ideal $I$ of $\mathcal{O}_K$, the absolute norm is $N(I) = \lvert \mathcal{O}_K / I \rvert$ (`Ideal.absNorm`, `Ideal.absNorm_apply`). It is multiplicative: $N(IJ) = N(I) N(J)$.

**Definition (Finite places).** Let $\mathfrak p$ be a nonzero prime ideal of $\mathcal{O}_K$. For $x \in K^\times$, the exponent $v_{\mathfrak p}(x) \in \mathbb{Z}$ is the exponent of $\mathfrak p$ in the factorization of the fractional ideal $x \mathcal{O}_K$. The finite place of $\mathfrak p$ is
$$\lvert x \rvert_{\mathfrak p} = N(\mathfrak p)^{-v_{\mathfrak p}(x)}, \qquad \lvert 0 \rvert_{\mathfrak p} = 0.$$
In Lean, `NumberField.FinitePlace.mk` makes the place from the prime, and `NumberField.FinitePlace.mk_apply` says that its value is the norm of the image of $x$ in the completion at $\mathfrak p$.

For $K = \mathbb{Q}$ and $\mathfrak p = (p)$, the residue field has $p$ elements, and $\lvert x \rvert_{\mathfrak p}$ is the usual $p$-adic absolute value.

### Theorems and proofs

#### The infinite half

**Lemma 1.** For $x \in K$, $\prod_{w \text{ infinite}} w(x)^{m_w} = \lvert N_{K/\mathbb{Q}}(x) \rvert$.

*Proof.* The norm of $x$ is the determinant of the $\mathbb{Q}$-linear map $y \mapsto xy$ on $K$. Over $\mathbb{C}$ this map has the eigenvalues $\sigma(x)$, one for each embedding $\sigma : K \to \mathbb{C}$. So
$$N_{K/\mathbb{Q}}(x) = \prod_{\sigma} \sigma(x),$$
which is `Algebra.norm_eq_prod_embeddings`. Take absolute values: $\lvert N_{K/\mathbb{Q}}(x) \rvert = \prod_\sigma \lvert \sigma(x) \rvert$. Now group the embeddings by places. A real place $w$ has one embedding $\sigma$, and its factor is $\lvert \sigma(x) \rvert = w(x) = w(x)^{m_w}$. A complex place $w$ has the two embeddings $\sigma$ and $\bar\sigma$, and $\lvert \bar\sigma(x) \rvert = \lvert \overline{\sigma(x)} \rvert = \lvert \sigma(x) \rvert$. Its two factors give $w(x)^2 = w(x)^{m_w}$. $\square$

In Lean, Lemma 1 is `NumberField.InfinitePlace.prod_eq_abs_norm`.

#### The norm of a principal ideal

**Lemma 2.** For $x \in \mathcal{O}_K$ with $x \neq 0$, $N(x \mathcal{O}_K) = \lvert N_{K/\mathbb{Q}}(x) \rvert$.

*Proof.* The ring $\mathcal{O}_K$ is a free $\mathbb{Z}$-module of rank $n$. Let $A$ be the matrix of the map $y \mapsto xy$ in a $\mathbb{Z}$-basis of $\mathcal{O}_K$. The same basis is a $\mathbb{Q}$-basis of $K$, so $\det A = N_{K/\mathbb{Q}}(x)$. The image of the map is the ideal $x \mathcal{O}_K$. By the elementary divisor theorem of Volume 7, Chapter 7, there are bases of $\mathbb{Z}^n$ in which $A$ becomes a diagonal matrix with entries $d_1, \dots, d_n$. Then $\mathbb{Z}^n / A \mathbb{Z}^n \cong \bigoplus_i \mathbb{Z}/d_i\mathbb{Z}$ has $\lvert d_1 \cdots d_n \rvert = \lvert \det A \rvert$ elements, since a change of bases multiplies the determinant by $\pm 1$. So $\lvert \mathcal{O}_K / x\mathcal{O}_K \rvert = \lvert N_{K/\mathbb{Q}}(x) \rvert$. $\square$

In Lean, Lemma 2 is `Ideal.absNorm_span_singleton`, stated with the norm `Algebra.norm` of $\mathcal{O}_K$ over $\mathbb{Z}$.

#### The finite half

**Lemma 3.** For $x \in K^\times$, $\lvert x \rvert_{\mathfrak p} = 1$ for all but finitely many primes $\mathfrak p$.

*Proof.* Write $x = a/b$ with $a, b \in \mathcal{O}_K$ nonzero. Then $v_{\mathfrak p}(x) = v_{\mathfrak p}(a) - v_{\mathfrak p}(b)$, and $v_{\mathfrak p}(a) \neq 0$ only if $\mathfrak p$ divides $a \mathcal{O}_K$. A nonzero ideal has only finitely many prime factors (`Ideal.finite_factors`). The same holds for $b$. Outside these finitely many primes, $v_{\mathfrak p}(x) = 0$ and $\lvert x \rvert_{\mathfrak p} = 1$. $\square$

In Lean, Lemma 3 is `NumberField.FinitePlace.hasFiniteMulSupport`. So the product over all finite places is a finite product, and Lean writes it with `finprod`.

**Proposition 4.** For $x \in K^\times$, $\prod_{\mathfrak p} \lvert x \rvert_{\mathfrak p} = \lvert N_{K/\mathbb{Q}}(x) \rvert^{-1}$.

*Proof.* First let $x \in \mathcal{O}_K$, $x \neq 0$. Unique factorization of ideals gives
$$x \mathcal{O}_K = \prod_{\mathfrak p} \mathfrak p^{v_{\mathfrak p}(x)},$$
a finite product (`Ideal.finprod_heightOneSpectrum_factorization`). The absolute norm is multiplicative, so with Lemma 2,
$$\lvert N_{K/\mathbb{Q}}(x) \rvert = N(x\mathcal{O}_K) = \prod_{\mathfrak p} N(\mathfrak p)^{v_{\mathfrak p}(x)} = \prod_{\mathfrak p} \lvert x \rvert_{\mathfrak p}^{-1}.$$
This is the claim for $x \in \mathcal{O}_K$. The local form of this step is `NumberField.HeightOneSpectrum.embedding_mul_absNorm`: $\lvert x \rvert_{\mathfrak p} \cdot N(\mathfrak p^{v_{\mathfrak p}(x)}) = 1$.

Now let $x \in K^\times$. Some nonzero integer $d$ makes $dx \in \mathcal{O}_K$, so $x = a/b$ with $a = dx$ and $b = d$ in $\mathcal{O}_K$. Each place is multiplicative, so $\lvert x \rvert_{\mathfrak p} = \lvert a \rvert_{\mathfrak p} / \lvert b \rvert_{\mathfrak p}$. All three functions $\mathfrak p \mapsto \lvert \cdot \rvert_{\mathfrak p}$ are $1$ outside a finite set by Lemma 3, so the products over $\mathfrak p$ are finite products and the quotient passes through them. The norm is multiplicative too. So
$$\prod_{\mathfrak p} \lvert x \rvert_{\mathfrak p} = \frac{\lvert N(a) \rvert^{-1}}{\lvert N(b) \rvert^{-1}} = \lvert N(a/b) \rvert^{-1} = \lvert N_{K/\mathbb{Q}}(x) \rvert^{-1}. \qquad \square$$

In Lean, the case of integers is `NumberField.FinitePlace.prod_eq_inv_abs_norm_int`, and the general case is `NumberField.FinitePlace.prod_eq_inv_abs_norm`.

#### The product formula

**Theorem (Product formula).** Let $K$ be a number field and $x \in K^\times$. Then
$$\prod_{w \text{ infinite}} w(x)^{m_w} \cdot \prod_{\mathfrak p} \lvert x \rvert_{\mathfrak p} = 1.$$

*Proof.* By Lemma 1 the first product is $\lvert N_{K/\mathbb{Q}}(x) \rvert$. By Proposition 4 the second product is $\lvert N_{K/\mathbb{Q}}(x) \rvert^{-1}$. The norm of a nonzero element is nonzero, so the product is $1$. $\square$

::: mathlib
`NumberField.prod_abs_eq_one` · `Mathlib.NumberTheory.NumberField.ProductFormula`

The finite places are the type `NumberField.FinitePlace K`, and the second product is a `finprod` over this type. The first product is a `Finset` product over all infinite places, with the exponent $m_w$ given by `NumberField.InfinitePlace.mult`. The proof in Mathlib is the proof of this section: it multiplies `NumberField.InfinitePlace.prod_eq_abs_norm` and `NumberField.FinitePlace.prod_eq_inv_abs_norm`.

<?decl NumberField.prod_abs_eq_one?>
:::

**Example.** Let $K = \mathbb{Q}(i)$ and $x = 3 + 4i$. The only infinite place is complex, with $w(x) = \lvert 3 + 4i \rvert = 5$ and $m_w = 2$, so the infinite part is $25$. The norm is $N(x) = 3^2 + 4^2 = 25$, and $x = (2 + i)^2 \cdot (\text{unit})$, since $(2 + i)^2 = 3 + 4i$. So $x \mathcal{O}_K = \mathfrak p^2$ with $\mathfrak p = (2 + i)$ and $N(\mathfrak p) = 5$. The finite part is $\lvert x \rvert_{\mathfrak p} = 5^{-2}$, and all other finite places give $1$. The product is $25 \cdot \frac{1}{25} = 1$.

### Examples

**Example.** Let $K = \mathbb{Q}$ and $x = -\frac{12}{5}$. The infinite place gives $\frac{12}{5}$. The finite places give $\lvert x \rvert_2 = 2^{-2}$, $\lvert x \rvert_3 = 3^{-1}$ and $\lvert x \rvert_5 = 5$, and all other primes give $1$. The product is $\frac{12}{5} \cdot \frac14 \cdot \frac13 \cdot 5 = 1$.

**Example.** Let $K = \mathbb{Q}(\sqrt2)$ and $x = 1 + \sqrt2$. The two embeddings are real, with $\sigma_1(x) = 1 + \sqrt2$ and $\sigma_2(x) = 1 - \sqrt2$. The infinite part is $(1 + \sqrt2)(\sqrt2 - 1) = 1$. Here $N(x) = (1 + \sqrt2)(1 - \sqrt2) = -1$, so $x$ is a unit, $x \mathcal{O}_K = \mathcal{O}_K$, and each finite place gives $1$. For a unit both halves of the product formula are $1$ separately. This is the reason why the logarithmic embedding of the units in Section 10 lies in the hyperplane where the sum of the coordinates is $0$.

**Example.** Let $K = \mathbb{Q}(\sqrt{-5})$ and $x = 2$. The only infinite place is complex, and the infinite part is $2^2 = 4$. The prime $2$ is ramified: $2\mathcal{O}_K = \mathfrak p^2$ with $\mathfrak p = (2, 1 + \sqrt{-5})$ and $N(\mathfrak p) = 2$. So $\lvert 2 \rvert_{\mathfrak p} = 2^{-2}$, and the product is $4 \cdot \frac14 = 1$. The prime $\mathfrak p$ is not principal, but the formula does not need generators of the primes.

**Counterexample.** Without the multiplicities the formula fails. In $K = \mathbb{Q}(i)$ with $x = 2$, the plain product over all places is $\lvert 2 \rvert \cdot \lvert 2 \rvert_{(1+i)} = 2 \cdot 2^{-2} = \frac12$, since $2\mathcal{O}_K = (1+i)^2$ and $N((1+i)) = 2$. The square $w(2)^2 = 4$ at the complex place restores the value $1$. With the other common normalization, the finite places of $\mathbb{Q}(i)$ use $p^{-v_{\mathfrak p}(x)}$ in place of $N(\mathfrak p)^{-v_{\mathfrak p}(x)}$, and then the formula also fails at the inert primes.

### The library around it

The module `Mathlib.NumberTheory.NumberField.ProductFormula` has the two halves and the product formula. The infinite half `NumberField.InfinitePlace.prod_eq_abs_norm` is in `Mathlib.NumberTheory.NumberField.InfinitePlace.Basic`, and it uses `NumberField.InfinitePlace.prod_eq_prod_mul_prod` to split a product over the places into the real and the complex places.

The finite places are the absolute values `NumberField.FinitePlace K`, and `NumberField.FinitePlace.equivHeightOneSpectrum` matches them with the nonzero primes of $\mathcal{O}_K$. A product over `NumberField.FinitePlace K` is therefore a product over the primes. Section 6 treats these places and their completions.

The adelic form of the product formula is `NumberField.AdeleRing.norm_algebraMap_eq_one_of_ne_zero` of Section 6: the diagonal adele of $x \in K^\times$ has norm $1$. Its two halves are `NumberField.InfiniteAdeleRing.coe_norm_eq_abs_norm` and `NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm`, which are Lemma 1 and Proposition 4 for the norms of the infinite and finite adeles.

The heights of Section 8 are defined for a field with a family of absolute values that satisfies a product formula. For a number field this family is the set of all places with the multiplicities of this section.

For the absolute norm, `Ideal.absNorm` is a `MonoidWithZeroHom`, so the multiplicativity is `map_mul`.

### Exercises

1. (A) Check the product formula for $x = \frac{7}{18} \in \mathbb{Q}$.
2. (A) Check the product formula for $x = 1 + i$ and for $x = 3$ in $\mathbb{Q}(i)$. Use that $3$ is prime in $\mathbb{Z}[i]$ with norm $N((3)) = 9$.
3. (A) Let $K = \mathbb{Q}(\sqrt2)$ and $x = \sqrt2$. Compute the infinite part and the finite part of the product formula.
4. (B) Show that $x \in \mathcal{O}_K$ is a unit if and only if $\lvert x \rvert_{\mathfrak p} = 1$ for all finite places $\mathfrak p$, and deduce that $\prod_w w(x)^{m_w} = 1$ for each unit $x$.
5. (B) Let $x \in K^\times$ with $w(x) \leq 1$ at each infinite place $w$ and $\lvert x \rvert_{\mathfrak p} \leq 1$ at each finite place. Show that $w(x) = 1$ at all places, and that $x$ is a root of unity. Use that the integers of bounded size at all infinite places form a finite set.
6. (B) Let $L/K$ be an extension of number fields and $x \in K^\times$. Use $N_{L/\mathbb{Q}}(x) = N_{K/\mathbb{Q}}(x)^{[L:K]}$ to show that the infinite part of the product formula for $x$ in $L$ is the power $[L:K]$ of the infinite part in $K$.
7. (B) Let $I$ be a nonzero ideal of $\mathcal{O}_K$ and $x \in I$ nonzero. Show that $N(I)$ divides $N_{K/\mathbb{Q}}(x)$.
8. (C) Prove Lemma 2 without the elementary divisor theorem: show that $\lvert \mathcal{O}_K / x\mathcal{O}_K \rvert$ is the index of the lattice $x\mathcal{O}_K$ in $\mathcal{O}_K$, and compare the covolumes of the two lattices in the mixed space of Section 3.

### Notes and history

The proof of this section follows Neukirch, *Algebraic Number Theory*, Chapter III, Section 1. Many textbooks state the formula with the normalized absolute values of the completions: at a complex place the normalized absolute value is $\lvert \sigma(x) \rvert^2$, which is not an absolute value in the strict sense because it fails the triangle inequality. Mathlib keeps the true absolute values `NumberField.InfinitePlace` and puts the square into the exponent `NumberField.InfinitePlace.mult`. The product formula also holds for the function fields of curves over finite fields. A theorem of Artin and Whaples says that these fields and the number fields are the only fields with a product formula of this kind.

### Reference

<?reference?>
