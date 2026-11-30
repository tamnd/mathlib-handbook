---
title: Structure polynomials and comparison maps of Witt vectors
kind: theory
modules:
  - Mathlib.RingTheory.WittVector.Defs
  - Mathlib.RingTheory.WittVector.Basic
  - Mathlib.RingTheory.WittVector.Compare
explains:
  E2: [WittVector.wittZero, WittVector.wittOne, WittVector.wittAdd, WittVector.wittSub, WittVector.wittMul, WittVector.wittNeg, WittVector.sub_coeff, WittVector.map, WittVector.toZModPow]
  E1: auto
lower:
  WittVector.wittZero: "the structure polynomials of the zero of WittVector, all equal to 0 by WittVector.wittZero_eq_zero; a case of wittStructureInt"
  WittVector.wittOne: "the structure polynomials of the one of WittVector, given by WittVector.wittOne_zero_eq_one and WittVector.wittOne_pos_eq_zero; a case of wittStructureInt"
  WittVector.wittAdd: "the structure polynomials of the addition of WittVector, a case of wittStructureInt for X 0 + X 1"
  WittVector.wittSub: "the structure polynomials of the subtraction of WittVector, a case of wittStructureInt for X 0 - X 1"
  WittVector.wittMul: "the structure polynomials of the multiplication of WittVector, a case of wittStructureInt for X 0 * X 1"
  WittVector.wittNeg: "the structure polynomials of the negation of WittVector, a case of wittStructureInt for - X 0"
  WittVector.sub_coeff: "the API of the definition WittVector: the coordinates of a difference, the form of WittVector.add_coeff for subtraction"
  WittVector.map: "the functoriality of WittVector in the ring R, a tool for the reduction to the universal ring"
  WittVector.toZModPow: "a technical step of the construction of WittVector.toPadicInt and of the isomorphism WittVector.equiv"
families: []
requires: [V07, V10.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Structure polynomials and comparison maps of Witt vectors

### Overview

Section 2 of this chapter defines the ring $W(R)$ of $p$-typical Witt vectors. Its elements are the sequences $(a_0, a_1, a_2, \dots)$ of elements of $R$, and its ring operations are the unique ones for which the ghost map
$$w : W(R) \to R^{\mathbb{N}}, \quad a \mapsto (w_0(a), w_1(a), \dots), \qquad w_n(a) = \sum_{i=0}^{n} p^i a_i^{p^{n-i}},$$
is a ring map for every ring $R$. Section 2 then proves that $W(k)$ is a complete discrete valuation ring for a perfect field $k$ of characteristic $p$, and that $W(\mathbb{F}_p) \cong \mathbb{Z}_p$.

This section treats the machinery between these two points. The sum, the product and the other ring operations are given by universal polynomials with integer coefficients, the *structure polynomials*. A ring map $R \to S$ gives a ring map $W(R) \to W(S)$, because integer polynomials commute with ring maps. And the isomorphism $W(\mathbb{F}_p) \cong \mathbb{Z}_p$ is built from a compatible family of ring maps $W(\mathbb{F}_p) \to \mathbb{Z}/p^k$.

The results fit together as follows. The structure polynomials define the operations. Functoriality lets each identity between Witt vectors be checked over a universal polynomial ring over $\mathbb{Z}$. Over that ring, $p$ is not a zero divisor, so the ghost map is injective and each identity reduces to an identity of ghost components. This is the method of proof of all the results below.

Throughout, $p$ is a prime number and all rings are commutative.

### Definitions

The structure polynomials come from one theorem, which Mathlib proves in the module `Mathlib.RingTheory.WittVector.StructurePolynomial`.

**Theorem (Witt).** Let $\Phi \in \mathbb{Z}[X_j : j \in J]$ be a polynomial. There is a unique sequence $(\varphi_n)_{n \ge 0}$ of polynomials in $\mathbb{Z}[X_{j,i} : j \in J, i \ge 0]$ such that, for each $n$,
$$w_n(\varphi_0, \varphi_1, \dots, \varphi_n) = \Phi\big(w_n(X_{j,0}, \dots, X_{j,n}) : j \in J\big).$$

*Proof idea.* Over $\mathbb{Q}$, the equation for $n$ reads $p^n \varphi_n + \sum_{i<n} p^i \varphi_i^{p^{n-i}} = \Phi(\dots)$, so it determines $\varphi_n$ from $\varphi_0, \dots, \varphi_{n-1}$. This gives `wittStructureRat`. The integrality of the coefficients is proved by induction on $n$, with the fact that $a \equiv b \pmod{p^k}$ implies $a^p \equiv b^p \pmod{p^{k+1}}$. The result is `wittStructureInt`, with the defining property `wittStructureInt_prop`. Chapter 13 treats this construction in detail. $\square$

**Definition (Structure polynomials of the ring operations).** The structure polynomials of $W$ are the sequences $\varphi_n$ of the theorem for the following polynomials $\Phi$:

| Operation | $\Phi$ | Lean name |
|---|---|---|
| zero | $0$ | `WittVector.wittZero` |
| one | $1$ | `WittVector.wittOne` |
| addition | $X_0 + X_1$ | `WittVector.wittAdd` |
| subtraction | $X_0 - X_1$ | `WittVector.wittSub` |
| multiplication | $X_0 X_1$ | `WittVector.wittMul` |
| negation | $-X_0$ | `WittVector.wittNeg` |

The ring operations of $W(R)$ are defined by these polynomials: for example, the $n$-th coordinate of $a + b$ is $S_n(a_0, \dots, a_n, b_0, \dots, b_n)$, where $S_n$ is the $n$-th addition polynomial. The polynomial $\varphi_n$ involves only the variables $X_{j,i}$ with $i \le n$. So the first $n + 1$ coordinates of a sum or a product depend only on the first $n + 1$ coordinates of the arguments. This is the carry of the addition of $p$-adic digits.

::: mathlib
`WittVector.wittAdd` · `Mathlib.RingTheory.WittVector.Defs`

`WittVector.wittAdd p n : MvPolynomial (Fin 2 × ℕ) ℤ` is `wittStructureInt p (X 0 + X 1) n`. The variable `(0, i)` is the $i$-th coordinate of the first argument, and `(1, i)` that of the second. The other five definitions have the same form, with `Fin 1` for negation and `Fin 0` for the constants. The function `WittVector.peval` evaluates such a polynomial at a family of Witt vectors. The first values are `WittVector.wittAdd_zero`, `WittVector.wittSub_zero`, `WittVector.wittMul_zero` and `WittVector.wittNeg_zero`.

<?decl WittVector.wittAdd?>
:::

**Definition (Functoriality).** Let $f : R \to S$ be a ring map. The map $W(f) : W(R) \to W(S)$ applies $f$ to each coordinate: $W(f)(a_0, a_1, \dots) = (f(a_0), f(a_1), \dots)$.

The map $W(f)$ is the tool that moves an identity from a universal ring to an arbitrary ring. The proposition below shows that it is a ring map.

**Definition (Reduction modulo $p^k$).** For $k \ge 0$, the map $W(\mathbb{F}_p) \to \mathbb{Z}/p^k$ is the composite of the truncation $W(\mathbb{F}_p) \to W_k(\mathbb{F}_p)$, which keeps the coordinates $a_0, \dots, a_{k-1}$, and the inverse of the isomorphism $\mathbb{Z}/p^k \cong W_k(\mathbb{F}_p)$.

These maps are the finite levels of the isomorphism $W(\mathbb{F}_p) \cong \mathbb{Z}_p$ of Section 2.

### Theorems and proofs

#### The first structure polynomials

**Proposition.** Write $S_n$, $D_n$, $P_n$, $N_n$ for the structure polynomials of addition, subtraction, multiplication and negation, with $X_i$ for the coordinates of the first argument and $Y_i$ for those of the second. Then the structure polynomials of zero are all $0$, those of one are $1, 0, 0, \dots$, and
$$S_0 = X_0 + Y_0, \quad D_0 = X_0 - Y_0, \quad P_0 = X_0 Y_0, \quad N_0 = -X_0,$$
$$S_1 = X_1 + Y_1 - \sum_{i=1}^{p-1} \frac{1}{p}\binom{p}{i} X_0^i Y_0^{p-i}, \qquad P_1 = X_0^p Y_1 + Y_0^p X_1 + p X_1 Y_1.$$

*Proof.* For $n = 0$, $w_0(\varphi_0) = \varphi_0$, so $\varphi_0 = \Phi(X_{j,0})$. This gives the four polynomials of index $0$. For zero, $\varphi_n = 0$ solves all the equations, and for one, $w_n(1, 0, 0, \dots) = 1$ for each $n$. For $S_1$, the equation $S_0^p + pS_1 = (X_0^p + pX_1) + (Y_0^p + pY_1)$ gives $pS_1 = pX_1 + pY_1 - \big((X_0 + Y_0)^p - X_0^p - Y_0^p\big)$, and the binomial theorem gives the formula. The coefficients $\frac{1}{p}\binom{p}{i}$ are integers for $0 < i < p$. For $P_1$, the equation is $X_0^p Y_0^p + pP_1 = (X_0^p + pX_1)(Y_0^p + pY_1)$. $\square$

In Mathlib, the values for the constants are `WittVector.wittZero_eq_zero`, `WittVector.wittOne_zero_eq_one` and `WittVector.wittOne_pos_eq_zero`. For an odd prime $p$, $N_n = -X_n$ for each $n$, since $(-x)^{p^{k}} = -x^{p^k}$ and so $w_n(-X_0, -X_1, \dots) = -w_n(X_0, X_1, \dots)$. For $p = 2$ this fails: $N_1 = -X_1 - X_0^2$.

#### Functoriality

**Proposition.** Let $f : R \to S$ be a ring map. Then $W(f) : W(R) \to W(S)$ is a ring map, and $w_n(W(f)(a)) = f(w_n(a))$ for each $n$. If $f$ is injective, then $W(f)$ is injective, and if $f$ is surjective, then $W(f)$ is surjective (`WittVector.map`, `WittVector.map_injective`, `WittVector.map_surjective`).

*Proof.* Each coordinate of $a + b$, $ab$, $-a$, $0$ and $1$ is an integer polynomial in the coordinates of $a$ and $b$. A ring map commutes with the evaluation of integer polynomials: $f(\varphi(a_0, \dots, a_n)) = \varphi(f(a_0), \dots, f(a_n))$. So $W(f)$ respects the ring operations. The ghost components are integer polynomials too, which gives the second claim. The map $W(f)$ acts on each coordinate separately, so it is injective or surjective when $f$ is. $\square$

#### The coordinates of a difference

**Proposition.** For $a, b \in W(R)$, the $n$-th coordinate of $a - b$ is $D_n(a_0, \dots, a_n, b_0, \dots, b_n)$ (`WittVector.sub_coeff`).

*Proof.* Let $\Lambda = \mathbb{Z}[X_i, Y_i : i \ge 0]$ and let $X, Y \in W(\Lambda)$ be the Witt vectors with coordinates $X_i$ and $Y_i$. Let $Z \in W(\Lambda)$ be the vector with coordinates $D_n(X, Y)$. By Witt's theorem, $w_n(Z) = w_n(X) - w_n(Y) = w_n(X - Y)$ for each $n$. Since $p$ is not a zero divisor in $\Lambda$, the ghost map of $W(\Lambda)$ is injective: if $w_n(c) = 0$ for each $n$, then $p^n c_n = 0$ by induction, so $c_n = 0$. So $Z = X - Y$. Now apply the ring map $W(g)$, where $g : \Lambda \to R$ sends $X_i$ to $a_i$ and $Y_i$ to $b_i$. It sends $X - Y$ to $a - b$ and $Z$ to the vector with coordinates $D_n(a, b)$. $\square$

In Mathlib, the subtraction of `WittVector p R` is defined by `WittVector.wittSub`, so `WittVector.sub_coeff` holds by definition. The argument above is then the proof that this subtraction is the subtraction of the ring structure. The lemmas `WittVector.add_coeff`, `WittVector.mul_coeff` and `WittVector.neg_coeff` are the same statements for the other operations.

#### Reduction modulo powers of $p$

**Proposition.** For each $k$, the reduction $W(\mathbb{F}_p) \to \mathbb{Z}/p^k$ is a ring map. For $m \le n$, its composite with the projection $\mathbb{Z}/p^n \to \mathbb{Z}/p^m$ is the reduction for $m$ (`WittVector.toZModPow`, `WittVector.toZModPow_compat`).

*Proof idea.* The truncation $W(R) \to W_k(R)$ is a ring map, because the first $k$ coordinates of a sum or a product depend only on the first $k$ coordinates of the arguments. The ring $W_k(\mathbb{F}_p)$ has $p^k$ elements (`TruncatedWittVector.card`) and characteristic $p^k$, so the map $\mathbb{Z} \to W_k(\mathbb{F}_p)$ induces an isomorphism $\mathbb{Z}/p^k \cong W_k(\mathbb{F}_p)$, `TruncatedWittVector.zmodEquivTrunc`. The truncations to $W_n$ and to $W_m$ are compatible, and the isomorphisms with $\mathbb{Z}/p^n$ and $\mathbb{Z}/p^m$ are compatible because each one is the unique ring map from $\mathbb{Z}$. $\square$

A compatible family of ring maps to $\mathbb{Z}/p^k$ is the same as one ring map to $\mathbb{Z}_p = \varprojlim \mathbb{Z}/p^k$. This map is `WittVector.toPadicInt`, and `WittVector.equiv` is the isomorphism $W(\mathbb{F}_p) \cong \mathbb{Z}_p$ of Section 2.

### Examples

**Example (Addition for $p = 3$).** The proposition gives $S_1 = X_1 + Y_1 - X_0^2 Y_0 - X_0 Y_0^2$. In $W(\mathbb{F}_3)$, take $a = b = (1, 0, 0, \dots)$, the element $1$. Then $a + a$ has coordinates $S_0 = 2$ and $S_1 = 0 + 0 - 1 - 1 = -2 = 1$. So $2 = (2, 1, \dots)$ in $W(\mathbb{F}_3)$. This is not the digit expansion $2 = 2 + 0 \cdot 3$ of $\mathbb{Z}_3$: the coordinates of a Witt vector are not the $p$-adic digits.

**Example (The element $-1$ for $p = 2$).** By the formula for $N_1$, the vector $-1 = -(1, 0, 0, \dots)$ in $W(\mathbb{F}_2)$ has $N_0 = -1 = 1$ and $N_1 = -0 - 1 = 1$. In fact all its coordinates are $1$. For a perfect field $k$, a Witt vector $(a_0, a_1, \dots)$ corresponds to $\sum_i [a_i^{1/p^i}]\,p^i$, where $[x]$ is the Teichmüller lift of $x$. Over $\mathbb{F}_2$, the lifts of $0$ and $1$ are $0$ and $1$, and $-1 = \sum_{i \ge 0} 2^i$ in $\mathbb{Z}_2$.

**Example (Reduction modulo $9$).** Let $p = 3$ and $a = (2, 0, 0, \dots) \in W(\mathbb{F}_3)$. This is the Teichmüller lift of $2$: the unique root of $x^3 = x$ in $\mathbb{Z}_3$ that is congruent to $2$ modulo $3$. That root is $-1$. So the reduction modulo $9$ sends $a$ to $8$. Its ghost components are consistent with this: $w_1(a) = 2^3 = 8$ in $\mathbb{F}_3$ is $2$, the image of $-1$.

**Example (Functoriality).** The quotient map $\mathbb{Z} \to \mathbb{F}_p$ is surjective, so $W(\mathbb{Z}) \to W(\mathbb{F}_p)$ is surjective. The inclusion $\mathbb{Z} \to \mathbb{Q}$ is injective, so $W(\mathbb{Z}) \to W(\mathbb{Q})$ is injective. Since $p$ is invertible in $\mathbb{Q}$, the ghost map $W(\mathbb{Q}) \to \mathbb{Q}^{\mathbb{N}}$ is a bijection. So $W(\mathbb{Z})$ is a subring of a product of copies of $\mathbb{Q}$, and an identity of Witt vectors over $\mathbb{Z}$ can be checked on ghost components.

### The library around it

The definitions of the operations are in `Mathlib.RingTheory.WittVector.Defs`, the ring structure and functoriality in `Mathlib.RingTheory.WittVector.Basic`, and the comparison with $\mathbb{Z}_p$ in `Mathlib.RingTheory.WittVector.Compare`.

- `WittVector.wittZero`: the structure polynomials of $0$, all equal to $0$ by `WittVector.wittZero_eq_zero`.
- `WittVector.wittOne`: the structure polynomials of $1$, equal to $1$ in index $0$ and to $0$ in positive index.
- `WittVector.wittAdd`: the addition polynomials, `wittStructureInt p (X 0 + X 1)`.
- `WittVector.wittSub`: the subtraction polynomials, `wittStructureInt p (X 0 - X 1)`.
- `WittVector.wittMul`: the multiplication polynomials, `wittStructureInt p (X 0 * X 1)`.
- `WittVector.wittNeg`: the negation polynomials, `wittStructureInt p (-X 0)`.
- `WittVector.sub_coeff`: the $n$-th coordinate of `x - y` is `WittVector.peval (WittVector.wittSub p n) ![x.coeff, y.coeff]`.
- `WittVector.map`: for a ring map `f : R →+* S`, the ring map `WittVector p R →+* WittVector p S` that applies `f` to each coordinate, with `WittVector.map_coeff`.
- `WittVector.toZModPow`: for each `k`, the ring map from `WittVector p (ZMod p)` to `ZMod (p ^ k)`, defined as the composite of `WittVector.truncate k` and the inverse of `TruncatedWittVector.zmodEquivTrunc p k`.

The ghost map is `WittVector.ghostMap`, with components `WittVector.ghostComponent` and the formula `WittVector.ghostComponent_apply`. When $p$ is invertible in $R$, `WittVector.ghostEquiv` is the ring isomorphism $W(R) \cong R^{\mathbb{N}}$. The operations of scalar multiplication by a natural number or an integer and the powers have their own structure polynomials, `WittVector.wittNSMul`, `WittVector.wittZSMul` and `WittVector.wittPow`, so that `WittVector p R` gets the exact instances of a commutative ring.

### Exercises

1. (A) Compute $S_1$ for $p = 2$, and check that $(1, 0, \dots) + (1, 0, \dots) = (0, 1, \dots)$ in $W(\mathbb{F}_2)$.
2. (A) Check the formula for $P_1$ by an expansion of $(X_0^p + pX_1)(Y_0^p + pY_1)$.
3. (B) Show that $D_1 = X_1 - Y_1 + \frac{1}{p}\big(X_0^p - Y_0^p - (X_0 - Y_0)^p\big)$ for each prime $p$, and simplify it for $p = 2$.
4. (B) Let $p$ be odd. Show that $N_n = -X_n$ for each $n$, by the uniqueness in Witt's theorem.
5. (B) Let $f, g : R \to S$ be ring maps. Show that $W(g \circ f) = W(g) \circ W(f)$ and that $W(\mathrm{id}_R) = \mathrm{id}_{W(R)}$.
6. (B) Compute the image of $(1, 1, 0, 0, \dots) \in W(\mathbb{F}_2)$ in $\mathbb{Z}/4$ and in $\mathbb{Z}/8$.
7. (C) Let $R$ be a ring in which $p$ is not a zero divisor. Show that the ghost map of $W(R)$ is injective, and deduce that a ring map $W(R) \to W(S)$ that commutes with the ghost maps is determined by its ghost components.

### Notes and history

The structure polynomials and the ring $W(R)$ are in Serre, *Local Fields*, Chapter II, Section 6, in Hazewinkel, *Witt vectors*, and in Bourbaki, *Commutative Algebra*, Chapter IX. The integrality step of Witt's theorem is often proved with the lemma of Dwork on $p$-th powers. The method of reduction to a universal ring over $\mathbb{Z}$, followed by a check on ghost components, is the standard method for all identities between Witt vectors.

Mathlib follows the article of Commelin and Lewis on the formalization of Witt vectors. The operations are defined directly by the structure polynomials, and the ring axioms are proved in `Mathlib.RingTheory.WittVector.Basic` by the reduction to the universal ring. Chapter 13 of this volume continues the theory with the Frobenius, the Verschiebung, the Teichmüller map and truncated Witt vectors.

### Reference

<?reference?>
