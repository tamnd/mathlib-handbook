---
title: The perfection of a ring
kind: theory
modules:
  - Mathlib.RingTheory.Perfection
explains:
  E3: [Perfection]
  E1: auto
families: []
requires: [V06.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The perfection of a ring

### Overview

Let $p$ be a prime and $R$ a commutative ring of characteristic $p$. The Frobenius $F(x) = x^p$ is a ring map $R \to R$ (Volume 6, Chapter 4, Section 1). The ring $R$ is perfect when $F$ is bijective. Most rings of characteristic $p$ are not perfect, but each of them receives a map from a universal perfect ring, its perfection $\operatorname{Perf}(R)$. An element of $\operatorname{Perf}(R)$ is a sequence $(x_0, x_1, x_2, \dots)$ of elements of $R$ in which each term is a $p$-th root of the term before it.

Section 3 of this chapter uses the perfection to build the tilt and the map $\theta$ of Fontaine. This section gives the definition and proves the basic theory in full: the perfection is a ring of characteristic $p$, it is perfect, it has a universal property, and its coordinates are surjective when the Frobenius of $R$ is surjective. The examples show that the perfection can be much smaller than $R$: the perfection of $\mathbb{F}_p[t]$ is $\mathbb{F}_p$.

### Definitions

Throughout, $p$ is a prime number, and a ring of characteristic $p$ is a commutative ring $R$ in which $n \cdot 1 = 0$ exactly when $p \mid n$.

**Definition (Perfect ring).** A ring $R$ of characteristic $p$ is perfect if its Frobenius $F : R \to R$, $F(x) = x^p$, is bijective. Then $F^{-1}$ is a ring map, and $F^{-n}(x)$ is the unique $p^n$-th root of $x$.

A finite field is perfect, by the theorem on the Frobenius in Volume 6, Chapter 4, Section 1. A perfect ring is reduced: if $x^k = 0$, choose $m$ with $p^m \ge k$; then $F^m(x) = x^{p^m} = 0 = F^m(0)$, so $x = 0$ since $F$ is injective. The class `PerfectRing` of Mathlib expresses this notion, and Volume 11 treats it for fields.

**Definition (Perfection).** Let $R$ be a ring of characteristic $p$. The perfection of $R$ is the set
$$\operatorname{Perf}(R) = \{(x_n)_{n \ge 0} \in R^{\mathbb{N}} : x_{n+1}^p = x_n \text{ for all } n \ge 0\},$$
with the operations of $R^{\mathbb{N}}$, term by term. The map $\pi_n : \operatorname{Perf}(R) \to R$, $(x_k)_k \mapsto x_n$, is the $n$-th coordinate.

The motivation is that $\operatorname{Perf}(R)$ is the inverse limit of the system
$$\cdots \xrightarrow{F} R \xrightarrow{F} R \xrightarrow{F} R.$$
An element of the limit is a compatible family $(x_n)$ with $F(x_{n+1}) = x_n$. The terms of an element are determined from the right: $x_n = x_{n+k}^{p^k}$ for all $k \ge 0$. So $x_0$ has a $p^n$-th root for every $n$, namely $x_n$. The first properties are in the theorems below: $\operatorname{Perf}(R)$ is a ring of characteristic $p$, each $\pi_n$ is a ring map, and $\operatorname{Perf}(R)$ is perfect. The definition makes sense for a commutative monoid as well, with only the multiplication, and then $\operatorname{Perf}(M)$ is a commutative monoid.

::: mathlib
`Perfection` · `Mathlib.RingTheory.Perfection`

`Perfection α p` is the subtype `{ f : ℕ → α // ∀ n, f (n + 1) ^ p = f n }`, defined for any type with a power operation. It is a `CommMonoid` for a commutative monoid, and a `CommSemiring` or `CommRing` when `Fact p.Prime` and `CharP R p` hold. The coordinates are `Perfection.coeff R p n`, a ring map, and `Perfection.coeffMonoidHom` for monoids. Two elements with the same coordinates are equal, `Perfection.ext`.

<?decl Perfection?>
:::

### Theorems and proofs

**Theorem (The perfection is a ring).** Let $R$ be a ring of characteristic $p$. Then $\operatorname{Perf}(R)$ is a subring of $R^{\mathbb{N}}$, it has characteristic $p$, and each coordinate $\pi_n$ is a ring map.

*Proof.* The Frobenius $F$ of $R$ is a ring map (Volume 6, Chapter 4, Section 1). The constant sequences $0$ and $1$ are in $\operatorname{Perf}(R)$, since $0^p = 0$ and $1^p = 1$. Let $x = (x_n)$ and $y = (y_n)$ be in $\operatorname{Perf}(R)$. Then
$$(x_{n+1} + y_{n+1})^p = x_{n+1}^p + y_{n+1}^p = x_n + y_n, \qquad (x_{n+1} y_{n+1})^p = x_{n+1}^p y_{n+1}^p = x_n y_n,$$
and $(-x_{n+1})^p = F(-x_{n+1}) = -F(x_{n+1}) = -x_n$. So $x + y$, $xy$ and $-x$ are in $\operatorname{Perf}(R)$, and $\operatorname{Perf}(R)$ is a subring. The operations are term by term, so each $\pi_n$ is a ring map.

For the characteristic, let $n \in \mathbb{Z}$. The element $n \cdot 1$ of $\operatorname{Perf}(R)$ is the constant sequence $(n \cdot 1_R)$. It is $0$ if and only if $n \cdot 1_R = 0$, that is, if and only if $p \mid n$. $\square$

The commutativity of $R$ is used for $(x y)^p = x^p y^p$, and the characteristic $p$ is used for $(x + y)^p = x^p + y^p$. Without the characteristic, the set is not closed under addition, as a counterexample below shows.

::: mathlib
`Perfection.subring` · `Mathlib.RingTheory.Perfection`

Mathlib builds the ring structure of `Perfection R p` from `Perfection.subring R p`, a `Subring (ℕ → R)`, and from `Perfection.subsemiring` for a semiring. The characteristic is the instance `Perfection.instCharP`. The coordinate formula `Perfection.coeff_mk` holds by definition.

<?decl Perfection.subring?>
:::

**Theorem (The perfection is perfect).** Let $R$ be a ring of characteristic $p$. The Frobenius of $\operatorname{Perf}(R)$ is
$$F(x_0, x_1, x_2, \dots) = (x_0^p, x_0, x_1, \dots),$$
and it is bijective, with inverse the shift $\sigma(x_0, x_1, x_2, \dots) = (x_1, x_2, x_3, \dots)$. So $\operatorname{Perf}(R)$ is perfect, and $\pi_{n+1}(F(x)) = \pi_n(x)$ and $\pi_n(\sigma(x)) = \pi_{n+1}(x)$ for all $n$.

*Proof.* The power $x^p$ is computed term by term, so $F(x)_n = x_n^p$. For $n \ge 1$, $x_n^p = x_{n-1}$ by the definition of $\operatorname{Perf}(R)$. This gives the formula for $F$. The shift of a sequence in $\operatorname{Perf}(R)$ is in $\operatorname{Perf}(R)$, since $x_{n+2}^p = x_{n+1}$ for all $n$. For $x \in \operatorname{Perf}(R)$ and each $n$,
$$\sigma(F(x))_n = F(x)_{n+1} = x_{n+1}^p = x_n, \qquad F(\sigma(x))_n = \sigma(x)_n^p = x_{n+1}^p = x_n.$$
So $\sigma \circ F$ and $F \circ \sigma$ are the identity, and $F$ is bijective. The formulas for the coordinates are the two computations above. $\square$

As a consequence, $\operatorname{Perf}(R)$ is reduced, by the remark after the definition of a perfect ring.

::: mathlib
`Perfection.instPerfectRing` · `Mathlib.RingTheory.Perfection`

The instance `Perfection.instPerfectRing` holds already for the perfection of a commutative monoid. The shift is `Perfection.pthRoot R p`, and `Perfection.coe_pthRoot_eq_symm_frobeniusEquiv` identifies it with the inverse of the Frobenius. The coordinate rules are `Perfection.coeff_frobenius`, `Perfection.coeff_symm_frobeniusEquiv` and their iterates `Perfection.coeff_iterate_frobenius`.

<?decl Perfection.instPerfectRing?>
:::

**Theorem (Universal property).** Let $P$ be a perfect ring of characteristic $p$ and $S$ a ring of characteristic $p$. The map $\varphi \mapsto \pi_0 \circ \varphi$ is a bijection from the set of ring maps $P \to \operatorname{Perf}(S)$ to the set of ring maps $P \to S$. Its inverse sends $f : P \to S$ to the map
$$\tilde f(r) = \bigl(f(r), f(F^{-1}(r)), f(F^{-2}(r)), \dots\bigr).$$

The idea: a perfect ring has a unique $p^n$-th root of each element, and a ring map must send this root to a compatible $p^n$-th root. So the zeroth coordinate determines the whole map.

*Proof.* First, $\tilde f(r)$ is in $\operatorname{Perf}(S)$: since $f$ is a ring map,
$$f(F^{-(n+1)}(r))^p = f\bigl((F^{-(n+1)}(r))^p\bigr) = f(F^{-n}(r)).$$
Each coordinate $r \mapsto f(F^{-n}(r))$ is a composite of the ring maps $F^{-n}$ and $f$, and the ring operations of $\operatorname{Perf}(S)$ are term by term. So $\tilde f$ is a ring map, and $\pi_0 \circ \tilde f = f$.

It remains to show that each ring map $\varphi : P \to \operatorname{Perf}(S)$ is $\tilde f$ for $f = \pi_0 \circ \varphi$. Let $F_P$ and $F_{\mathrm{Perf}}$ be the Frobenius maps of $P$ and $\operatorname{Perf}(S)$. A ring map commutes with $p$-th powers, so $\varphi \circ F_P = F_{\mathrm{Perf}} \circ \varphi$. Both Frobenius maps are bijective, by the hypothesis on $P$ and the previous theorem. So $\varphi \circ F_P^{-1} = F_{\mathrm{Perf}}^{-1} \circ \varphi = \sigma \circ \varphi$. By induction, $\varphi \circ F_P^{-n} = \sigma^n \circ \varphi$. For $r \in P$ and $n \ge 0$, the previous theorem gives $\pi_n = \pi_0 \circ \sigma^n$, and so
$$\pi_n(\varphi(r)) = \pi_0(\sigma^n(\varphi(r))) = \pi_0(\varphi(F_P^{-n}(r))) = f(F_P^{-n}(r)) = \pi_n(\tilde f(r)).$$
So $\varphi = \tilde f$. $\square$

The hypothesis that $P$ is perfect is needed. For $P = \mathbb{F}_p[t]$ and $S = \mathbb{F}_p[t]$, the identity $P \to S$ has no lift to $\operatorname{Perf}(S)$, since $\operatorname{Perf}(\mathbb{F}_p[t]) \cong \mathbb{F}_p$ by an example below. For each ring map $\varphi : P \to \operatorname{Perf}(S)$, the image of $\pi_0 \circ \varphi$ lies in $\mathbb{F}_p$, so $\pi_0 \circ \varphi$ is not the identity.

::: mathlib
`Perfection.lift` · `Mathlib.RingTheory.Perfection`

`Perfection.lift p R S : (R →+* S) ≃ (R →+* Perfection S p)` is the bijection of the theorem, with the roles of the letters changed: `R` is the perfect ring. Its inverse is composition with `Perfection.coeff S p 0`, and `Perfection.hom_ext` is the uniqueness part. Mathlib also abstracts the property into the predicate `PerfectionMap p π`, with `PerfectionMap.of` for the zeroth coordinate.

<?decl Perfection.lift?>
:::

**Theorem (Surjective coordinates).** Let $R$ be a ring of characteristic $p$ whose Frobenius is surjective. Then each coordinate $\pi_n : \operatorname{Perf}(R) \to R$ is surjective.

*Proof.* Fix $n$ and $a \in R$. Define $x_m$ for $m \ge 0$ as follows. For $m \le n$, put $x_m = a^{p^{n-m}}$. For $m > n$, choose $x_m$ by induction on $m$ with $x_m^p = x_{m-1}$; this is possible because the Frobenius is surjective. Then $x_{m+1}^p = x_m$ for $m \ge n$ by the choice. For $m < n$, $x_{m+1}^p = (a^{p^{n-m-1}})^p = a^{p^{n-m}} = x_m$. So $x = (x_m) \in \operatorname{Perf}(R)$, and $\pi_n(x) = x_n = a$. $\square$

The surjectivity of the Frobenius is needed, by the example of $\mathbb{F}_p[t]$ below. Injectivity of the coordinates fails in general, even with a surjective Frobenius, as Exercise 5 shows.

::: mathlib
`Perfection.coeff_surjective` · `Mathlib.RingTheory.Perfection`

`Perfection.coeff_surjective` takes the hypothesis `Function.Surjective (frobenius R p)` and gives the surjectivity of `Perfection.coeff R p n` for each `n`. The proof in Mathlib builds the same sequence with `Classical.choose`.

<?decl Perfection.coeff_surjective?>
:::

### Examples

**Example (A perfect ring).** Let $R$ be perfect, for example a finite field $\mathbb{F}_q$. Then $\pi_0 : \operatorname{Perf}(R) \to R$ is a ring isomorphism. It is surjective by the theorem on surjective coordinates. It is injective: for $x \in \operatorname{Perf}(R)$, $x_n^{p^n} = x_0$, so $x_n = F^{-n}(x_0)$ is determined by $x_0$. The inverse is $a \mapsto (a, F^{-1}(a), F^{-2}(a), \dots)$. For $\mathbb{F}_q$ with $q = p^e$, the Frobenius has order $e$, so $F^{-1} = F^{e-1}$, and the element of $\operatorname{Perf}(\mathbb{F}_q)$ over $a$ has the term $x_n = a^{p^m}$, where $0 \le m < e$ and $m \equiv -n$ modulo $e$. It is a periodic sequence with a period that divides $e$. In Mathlib this is `PerfectionMap.id` together with `PerfectionMap.of`.

**Example (The polynomial ring).** Let $R = \mathbb{F}_p[t]$. Let $x \in \operatorname{Perf}(R)$ and $n \ge 0$. For each $k \ge 0$, $x_n = x_{n+k}^{p^k}$. If $x_n \ne 0$, then $x_{n+k} \ne 0$ and $\deg x_n = p^k \deg x_{n+k}$. So $p^k$ divides $\deg x_n$ for all $k$, and $\deg x_n = 0$. Hence each $x_n$ is in $\mathbb{F}_p$. For $a \in \mathbb{F}_p$, $a^p = a$ by Fermat's little theorem, so $x_n = x_{n+1}^p = x_{n+1}$. So $x$ is a constant sequence $(a, a, a, \dots)$ with $a \in \mathbb{F}_p$, and each such sequence is in $\operatorname{Perf}(R)$. So $\operatorname{Perf}(\mathbb{F}_p[t]) \cong \mathbb{F}_p$, and $\pi_0$ is the inclusion $\mathbb{F}_p \to \mathbb{F}_p[t]$. It is not surjective: $t$ has no $p$-th root in $\mathbb{F}_p[t]$. The perfection keeps only the elements that have $p^n$-th roots for all $n$.

**Example (Nilpotent elements).** Let $R = \mathbb{F}_p[t]/(t^2)$, with elements $a + b t$ for $a, b \in \mathbb{F}_p$. By the binomial theorem and $t^2 = 0$, $(a + bt)^p = a^p + p a^{p-1} b t = a$, since $p = 0$ in $R$ and $a^p = a$. Let $x \in \operatorname{Perf}(R)$ with $x_n = a_n + b_n t$. Then $x_n = x_{n+1}^p = a_{n+1}$. So $x_n \in \mathbb{F}_p$, that is, $b_n = 0$ and $a_n = a_{n+1}$ for all $n$. So $\operatorname{Perf}(R) \cong \mathbb{F}_p$ again. The perfection forgets the nilpotent element $t$, in line with the fact that a perfect ring is reduced.

**Counterexample (Characteristic $p$ is needed).** Let $p$ be odd and consider the same set for the ring $\mathbb{Z}$: the sequences of integers with $x_{n+1}^p = x_n$. Then $x_0 = x_n^{p^n}$ is a $p^n$-th power for all $n$. An integer with $|x_0| \ge 2$ is not a $p^n$-th power once $2^{p^n} > |x_0|$. So $x_0 \in \{-1, 0, 1\}$, and since the map $y \mapsto y^p$ is injective on $\mathbb{Z}$ for odd $p$, the whole sequence is constant. The set is $\{(-1), (0), (1)\}$ of constant sequences. It is closed under products, but $(1) + (1) = (2)$ is not in it. So it is a monoid and not a ring. This is why Mathlib gives `Perfection ℤ p` only a `CommMonoid` structure.

### The library around it

The module `Mathlib.RingTheory.Perfection` contains all the results of this section. The functoriality is `Perfection.map`, which sends $f : R \to S$ to the map $(x_n) \mapsto (f(x_n))$, with `Perfection.coeff_map`. For monoids, the universal property is `Perfection.liftMonoidHom` and the functoriality is `Perfection.mapMonoidHom`. One fact on coordinates holds in a ring of characteristic $p$: if $x_m \ne 0$ and $m \le n$, then $x_n \ne 0$, `Perfection.coeff_ne_zero_of_le`, since $x_m = x_n^{p^{n-m}}$.

The structure `PerfectionMap p π` says that a ring map $\pi : P \to R$ from a perfect ring has the universal property of the theorem. Each perfection map gives an isomorphism with the perfection, `PerfectionMap.equiv`, and `PerfectionMap.lift` restates the universal property for it.

The perfection is a limit along the Frobenius, and it maps to $R$. Mathlib also has the dual construction `PerfectClosure`, the direct limit along the Frobenius, in `Mathlib.FieldTheory.PerfectClosure`. It receives a map from $R$. For $R = \mathbb{F}_p[t]$, the perfect closure is the ring $\mathbb{F}_p[t^{1/p^\infty}]$ of all $t^{1/p^n}$, while the perfection is $\mathbb{F}_p$.

The tilt `PreTilt O p` of Section 3 is the perfection of `ModP O p`, the quotient $O/p$.

Common errors of a learner:

- The ring structure of `Perfection R p` needs the instances `Fact p.Prime` and `CharP R p`. Without them, only the monoid structure is available.
- The coordinate of index `0` is the projection to `R`. The coordinates of higher index are $p$-th roots: `Perfection.coeff_pow_p'` says that the $p$-th power of coordinate $n + 1$ is coordinate $n$.
- The inverse of the Frobenius of the perfection is best written `(frobeniusEquiv (Perfection R p) p).symm`, as the docstring of `Perfection.pthRoot` advises.

### Exercises

1. (A) Show that $\operatorname{Perf}(R)$ is reduced directly from the definition, without the theorem that it is perfect.
2. (A) Show that $\operatorname{Perf}(R \times S) \cong \operatorname{Perf}(R) \times \operatorname{Perf}(S)$ for rings $R$ and $S$ of characteristic $p$.
3. (B) Show that $\pi_0 : \operatorname{Perf}(R) \to R$ is an isomorphism if and only if $R$ is perfect.
4. (B) Let $k$ be a field of characteristic $p$. Show that $\pi_0$ identifies $\operatorname{Perf}(k)$ with the subfield $\bigcap_{n \ge 0} k^{p^n}$, the largest perfect subfield of $k$. Compute it for $k = \mathbb{F}_p(t)$.
5. (B) Let $A = \mathbb{F}_p[t^{1/p^\infty}]$, the union of the rings $\mathbb{F}_p[t^{1/p^n}]$, and $R = A/(t)$. Show that the Frobenius of $R$ is surjective. Show that $(0, t^{1/p}, t^{1/p^2}, \dots)$ is a nonzero element of $\operatorname{Perf}(R)$ with $\pi_0 = 0$, so $\pi_0$ is not injective.
6. (C) Let $f : R \to S$ be a surjective ring map of rings of characteristic $p$ whose kernel $I$ satisfies $I^{[p]} = 0$, that is, $x^p = 0$ for all $x \in I$. Show that $\operatorname{Perf}(f) : \operatorname{Perf}(R) \to \operatorname{Perf}(S)$ is an isomorphism.

### Notes and history

The perfection is also called the inverse limit perfection, and some texts write $R^{\mathrm{perf}}$ or $R^\flat$. Its dual, the direct limit along the Frobenius, is the perfect closure. In $p$-adic Hodge theory the perfection of $O/p$ for a $p$-adically complete ring $O$ is the tilt $O^\flat$, the subject of Section 3 of this chapter.

### Reference

<?reference?>
