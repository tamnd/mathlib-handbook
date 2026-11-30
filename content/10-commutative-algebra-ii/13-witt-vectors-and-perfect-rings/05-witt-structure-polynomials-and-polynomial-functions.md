---
title: Witt structure polynomials and polynomial functions
kind: theory
modules:
  - Mathlib.RingTheory.WittVector.StructurePolynomial
  - Mathlib.RingTheory.WittVector.IsPoly
  - Mathlib.RingTheory.WittVector.MulP
  - Mathlib.RingTheory.WittVector.Identities
  - Mathlib.RingTheory.WittVector.Truncated
explains:
  E3: [wittStructureInt, WittVector.IsPoly.ext]
  E2: [wittStructureRat, wittStructureRat_prop, wittStructureInt_prop, map_wittStructureInt, WittVector.IsPoly.comp, WittVector.IsPoly₂, WittVector.IsPoly₂.ext, WittVector.addIsPoly₂, WittVector.idIsPoly, WittVector.mulIsPoly₂, WittVector.negIsPoly, WittVector.mulN_isPoly, WittVector.verschiebung_mul_frobenius, TruncatedWittVector.instCommRing, TruncatedWittVector.truncate]
  E1: auto
lower:
  wittStructureRat: "the rational step of the construction of wittStructureInt; over the rationals the polynomials come from a triangular recursion with no content beyond the definition"
  wittStructureRat_prop: "the defining property of wittStructureRat, proved by unfolding the recursion"
  wittStructureInt_prop: "the defining property of wittStructureInt, a consequence of map_wittStructureInt and wittStructureRat_prop by injectivity of the map from integer to rational polynomials"
  map_wittStructureInt: "the integrality statement for wittStructureInt in the form used by Mathlib; the section proves it as the main theorem on wittStructureInt"
  WittVector.IsPoly.comp: "the closure of WittVector.IsPoly under composition, by substitution of polynomials"
  WittVector.IsPoly₂: "the form of WittVector.IsPoly for functions of two Witt vectors"
  WittVector.IsPoly₂.ext: "the form of WittVector.IsPoly.ext for functions of two Witt vectors, with the same proof"
  WittVector.addIsPoly₂: "the instance that addition is polynomial, true by the definition of addition through WittVector.wittAdd"
  WittVector.idIsPoly: "the instance that the identity is polynomial, with the polynomials X n"
  WittVector.mulIsPoly₂: "the instance that multiplication is polynomial, true by the definition of multiplication through WittVector.wittMul"
  WittVector.negIsPoly: "the instance that negation is polynomial, true by the definition of negation through WittVector.wittNeg"
  WittVector.mulN_isPoly: "an instance of WittVector.IsPoly for multiplication by a natural number, built by induction from WittVector.addIsPoly₂"
  WittVector.verschiebung_mul_frobenius: "an identity between operations that follows in three lines from WittVector.IsPoly₂.ext"
  TruncatedWittVector.instCommRing: "the ring structure on TruncatedWittVector, transported from WittVector along a surjection; the content is that the structure polynomials use only lower coordinates"
  TruncatedWittVector.truncate: "the transition map between the levels of TruncatedWittVector, the companion of WittVector.truncate"
families: []
requires: [V10.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Witt structure polynomials and polynomial functions

### Overview

The ring operations of $W(R)$ are given by integer polynomials in the coordinates. Chapter 8, Section 12 lists these polynomials and computes the first ones. This section proves the theorem that makes them exist: the structure polynomials of an integer polynomial $\Phi$ have integer coefficients. The proof is a careful induction on congruences modulo powers of $p$.

The second half of the section turns this theorem into a method of proof. A function on Witt vectors is polynomial if its coordinates are given by integer polynomials, for all rings at once. The main result is the ghost principle: two polynomial functions are equal if they have the same ghost components. Most identities of Section 1, such as $F(V(x)) = px$, follow from this principle in a few lines.

The results fit together as follows. Over $\mathbb{Q}$, the structure polynomials exist for a trivial reason, since the Witt polynomials form a triangular change of variables. The integrality theorem moves them to $\mathbb{Z}$. Integer polynomials make sense over each ring, so they give polynomial functions. The ghost principle then compares two polynomial functions over a universal ring without $p$-torsion. The last part shows that the truncated Witt vectors $W_n(R)$ form a ring, because the structure polynomials of index less than $n$ use only the first $n$ coordinates.

Throughout, $p$ is a prime number, all rings are commutative, and $w_n = \sum_{i=0}^n p^i X_i^{p^{n-i}}$ is the $n$-th Witt polynomial.

### Definitions

Let $I$ be a set. For $\Phi \in \mathbb{Z}[X_i : i \in I]$, the variables of the structure polynomials are $X_{i,k}$ for $i \in I$ and $k \in \mathbb{N}$. The variable $X_{i,k}$ stands for the coordinate $k$ of the Witt vector number $i$. For each $n$, write $\Phi(w_n)$ for the polynomial $\Phi(w_n(X_{i,0}, \dots, X_{i,n}) : i \in I)$.

**Definition (Witt structure polynomials).** Let $\Phi \in \mathbb{Z}[X_i : i \in I]$. The Witt structure polynomials of $\Phi$ are the polynomials $\varphi_n \in \mathbb{Q}[X_{i,k}]$ defined by the recursion
$$p^n\varphi_n = \Phi(w_n) - \sum_{k<n} p^k\varphi_k^{p^{n-k}}.$$
Equivalently, they are the unique family with $w_n(\varphi_0, \dots, \varphi_n) = \Phi(w_n)$ for each $n$.

The two forms agree, since $w_n(\varphi_0, \dots, \varphi_n) = \sum_{k<n} p^k\varphi_k^{p^{n-k}} + p^n\varphi_n$. The recursion determines $\varphi_n$ from $\varphi_0, \dots, \varphi_{n-1}$, which gives the uniqueness. Over $\mathbb{Q}$, the same recursion makes sense for each $\Phi$ with rational coefficients. Mathlib calls this rational family `wittStructureRat p Φ`, and its defining property is `wittStructureRat_prop`.

::: mathlib
`wittStructureInt` · `Mathlib.RingTheory.WittVector.StructurePolynomial`

`wittStructureInt p Φ n : MvPolynomial (idx × ℕ) ℤ` is the polynomial $\varphi_n$ for `Φ : MvPolynomial idx ℤ`. The variable `(i, k)` is $X_{i,k}$. Mathlib defines it by a map of coefficients from `wittStructureRat`, and the theorem below shows that this map loses nothing.

<?decl wittStructureInt?>
:::

**Definition (Polynomial function of two variables).** A family of functions $f : W(R) \times W(R) \to W(R)$, one for each ring $R$, is polynomial if there are integer polynomials $\varphi_n$ in variables $X_{0,k}$ and $X_{1,k}$ with $f(x, y)_n = \varphi_n(x_0, x_1, \dots, y_0, y_1, \dots)$ for all $R$, $x$ and $y$.

This is `WittVector.IsPoly₂`. The form for one variable is `WittVector.IsPoly` of Section 1. In Mathlib the function is a dependent function `⦃R : Type u⦄ → [CommRing R] → 𝕎 R → 𝕎 R`, so one term gives the function for all rings in one universe.

**Definition (Truncated Witt vectors).** The ring $W_n(R)$ of Section 2 is the set of lists $(x_0, \dots, x_{n-1})$. For $n \le m$, the transition map $W_m(R) \to W_n(R)$ forgets the coordinates $x_n, \dots, x_{m-1}$.

The transition map is `TruncatedWittVector.truncate`, and the map from $W(R)$ is `WittVector.truncate` of Section 2.

### Theorems and proofs

#### Two congruences

The proof of integrality uses two facts about congruences modulo powers of $p$. In a ring $A$, write $a \equiv b \pmod{p^k}$ when $a - b \in p^kA$.

**Lemma.** Let $A$ be a ring and $a, b \in A$. If $a \equiv b \pmod{p^{k+1}}$, then $a^p \equiv b^p \pmod{p^{k+2}}$. So if $a \equiv b \pmod{p}$, then $a^{p^k} \equiv b^{p^k} \pmod{p^{k+1}}$ for each $k$.

*Proof.* Write $a = b + p^{k+1}c$. By the binomial theorem,
$$a^p = b^p + p \cdot b^{p-1}p^{k+1}c + \sum_{j=2}^{p} \binom{p}{j} b^{p-j}p^{j(k+1)}c^j.$$
The second term is divisible by $p^{k+2}$. For $j \ge 2$, the exponent $j(k+1)$ is at least $2k + 2 \ge k + 2$. This proves the first claim. The second claim follows by induction on $k$. $\square$

In Mathlib this is `dvd_sub_pow_of_dvd_sub`.

**Lemma.** Let $f \in \mathbb{Z}[X_j : j \in J]$, and let $f^{(p)}$ be the polynomial $f(X_j^p : j \in J)$. Then $f^p \equiv f^{(p)} \pmod{p}$.

*Proof.* Modulo $p$, the polynomial ring becomes $\mathbb{F}_p[X_j]$, a ring of characteristic $p$. There the map $g \mapsto g^p$ is a ring map. It fixes the constants, since $c^p = c$ in $\mathbb{F}_p$, and it sends $X_j$ to $X_j^p$. So it sends $f$ to $f^{(p)}$. $\square$

#### Integrality

**Theorem (Integrality of the structure polynomials).** Let $\Phi \in \mathbb{Z}[X_i : i \in I]$. Then each structure polynomial $\varphi_n$ of $\Phi$ has integer coefficients.

*Proof.* The proof is by strong induction on $n$. For $n = 0$, the recursion gives $\varphi_0 = \Phi(X_{i,0} : i \in I)$, which has integer coefficients.

Let $n \ge 1$ and assume that $\varphi_0, \dots, \varphi_{n-1}$ have integer coefficients. By the recursion, it is enough to show that
$$\Phi(w_n) \equiv \sum_{k<n} p^k\varphi_k^{p^{n-k}} \pmod{p^n}$$
in $\mathbb{Z}[X_{i,k}]$. Then $p^n\varphi_n$ is $p^n$ times an integer polynomial, and $\varphi_n$ is that integer polynomial.

For a polynomial $g$ in the variables $X_{i,k}$, write $g^{(p)}$ for the polynomial with each $X_{i,k}$ replaced by $X_{i,k}^p$.

Step 1. From the definition of the Witt polynomials,
$$w_n(X_0, \dots, X_n) = w_{n-1}(X_0^p, \dots, X_{n-1}^p) + p^nX_n.$$
So $\Phi(w_n)$ is $\Phi$ applied to arguments $w_{n-1}^{(p)} + p^nX_{i,n}$. An integer polynomial changes by a multiple of $p^n$ when its arguments change by multiples of $p^n$. So $\Phi(w_n) \equiv \Phi(w_{n-1})^{(p)} \pmod{p^n}$.

Step 2. The equation for $n - 1$ is $\Phi(w_{n-1}) = \sum_{k<n} p^k\varphi_k^{p^{n-1-k}}$. It is an identity of polynomials, so it stays true after the substitution $X_{i,k} \mapsto X_{i,k}^p$. This gives
$$\Phi(w_{n-1})^{(p)} = \sum_{k<n} p^k\big(\varphi_k^{(p)}\big)^{p^{n-1-k}}.$$

Step 3. Let $k < n$. By the induction hypothesis, $\varphi_k$ has integer coefficients. The second lemma gives $\varphi_k^{(p)} \equiv \varphi_k^p \pmod{p}$. The first lemma, with the exponent $p^{n-1-k}$, gives
$$\big(\varphi_k^{(p)}\big)^{p^{n-1-k}} \equiv \varphi_k^{p^{n-k}} \pmod{p^{n-k}}.$$
After multiplication by $p^k$, the two terms are congruent modulo $p^n$.

Steps 1 to 3 together give the congruence, and the induction is complete. $\square$

**Corollary.** The integer polynomials $\varphi_n$ satisfy $w_n(\varphi_0, \dots, \varphi_n) = \Phi(w_n)$ in $\mathbb{Z}[X_{i,k}]$, and they are the only integer polynomials with this property.

*Proof.* The map $\mathbb{Z}[X_{i,k}] \to \mathbb{Q}[X_{i,k}]$ is an injective ring map. The equation holds over $\mathbb{Q}$, so it holds over $\mathbb{Z}$. Uniqueness holds over $\mathbb{Q}$, so it holds over $\mathbb{Z}$. $\square$

In Mathlib, the theorem is `map_wittStructureInt`: the image of `wittStructureInt p Φ n` in the rational polynomials is `wittStructureRat p Φ n`. The proof uses the congruence of Steps 1 to 3 in the form `C_p_pow_dvd_aeval_rename_wittPolynomial_sub_sum`. The corollary is `wittStructureInt_prop` and `wittStructureInt_existsUnique` of Section 1.

#### The ghost principle

**Theorem (Ghost principle).** Let $f$ and $g$ be polynomial functions $W(R) \to W(R)$. Assume that $w_n(f(x)) = w_n(g(x))$ for each ring $R$, each $x \in W(R)$ and each $n$. Then $f(x) = g(x)$ for each ring $R$ and each $x \in W(R)$.

::: mathlib
`WittVector.IsPoly.ext` · `Mathlib.RingTheory.WittVector.IsPoly`

The hypotheses are two instances of `WittVector.IsPoly p` and the equality of `WittVector.ghostComponent n` for all rings in the universe of the functions. Mathlib tests the hypothesis on the ring `ULift ℤ` at each integer point and uses `WittVector.poly_eq_of_wittPolynomial_aeval_eq`. The tactic ghost_calc applies this theorem.

<?decl WittVector.IsPoly.ext?>
:::

*Proof.* Let $\varphi_n$ and $\psi_n$ be the integer polynomials of $f$ and $g$. Let $\Lambda = \mathbb{Z}[X_0, X_1, \dots]$ and let $X \in W(\Lambda)$ be the Witt vector with coordinates $X_0, X_1, \dots$. Then $f(X)$ has coordinates $\varphi_n$ and $g(X)$ has coordinates $\psi_n$.

The ghost map of $W(\Lambda)$ is injective. Indeed, let $a, b \in W(\Lambda)$ with $w_n(a) = w_n(b)$ for each $n$. Assume that $a_k = b_k$ for $k < n$. Then $w_n(a) - w_n(b) = p^n(a_n - b_n)$, and this is $0$. Since $p$ is not a zero divisor in $\Lambda$, $a_n = b_n$. By induction, $a = b$.

The hypothesis for $R = \Lambda$ and $x = X$ gives $w_n(f(X)) = w_n(g(X))$ for each $n$. So $f(X) = g(X)$, which means $\varphi_n = \psi_n$ for each $n$.

Now let $R$ be a ring and $x \in W(R)$. Then $f(x)_n = \varphi_n(x_0, x_1, \dots) = \psi_n(x_0, x_1, \dots) = g(x)_n$ for each $n$. $\square$

The same proof, with two families of variables, gives the form for two arguments, `WittVector.IsPoly₂.ext`.

#### Closure properties

**Proposition.** The following functions are polynomial: the identity, negation, multiplication by a natural number $m$, and the composite of two polynomial functions. Addition and multiplication are polynomial functions of two arguments.

*Proof.* The identity has the polynomials $X_n$. Negation, addition and multiplication are defined in Mathlib by their structure polynomials, so they are polynomial by definition. For a composite $g \circ f$, substitute the polynomials of $f$ for the variables of the polynomials of $g$. For multiplication by $m$, use induction on $m$: $x \cdot 0 = 0$, and the polynomials of $x \cdot (m+1)$ are the addition polynomials evaluated at the polynomials of $x \cdot m$ and at $X$. $\square$

These are the instances `WittVector.idIsPoly`, `WittVector.negIsPoly`, `WittVector.mulN_isPoly`, `WittVector.IsPoly.comp`, `WittVector.addIsPoly₂` and `WittVector.mulIsPoly₂`.

**Proposition.** For $x, y \in W(R)$, $V(x \cdot F(y)) = V(x) \cdot y$.

*Proof.* Both sides are polynomial functions of $(x, y)$, so the ghost principle applies. The ghost components of $V$ and $F$ are $w_0(Vz) = 0$, $w_{n+1}(Vz) = p\,w_n(z)$ and $w_n(Fz) = w_{n+1}(z)$. So both sides have $w_0 = 0$, and
$$w_{n+1}(V(x F(y))) = p\,w_n(x)w_{n+1}(y) = w_{n+1}(V(x))\,w_{n+1}(y).$$
$\square$

This is `WittVector.verschiebung_mul_frobenius`. The identity $F(V(x)) = px$ of Section 1 has the same proof.

#### The truncated Witt vectors form a ring

**Lemma.** The structure polynomial $\varphi_n$ of $\Phi$ uses only the variables $X_{i,k}$ with $k \le n$.

*Proof.* By induction on $n$, from the recursion: $\Phi(w_n)$ uses only $X_{i,0}, \dots, X_{i,n}$, and so do the polynomials $\varphi_k$ with $k < n$. $\square$

This is `wittStructureInt_vars`.

**Proposition.** There is a unique ring structure on $W_n(R)$ for which the truncation $W(R) \to W_n(R)$ is a ring map. For $n \le m$, the transition map $W_m(R) \to W_n(R)$ is a ring map.

*Proof.* By the lemma, the coordinates $0, \dots, n-1$ of $x + y$, $xy$ and $-x$ depend only on the coordinates $0, \dots, n-1$ of $x$ and $y$. So the operations of $W(R)$ pass to $W_n(R)$, and the truncation is surjective and respects them. A surjection that respects the operations carries the ring axioms from its source to its target. The transition map respects the operations for the same reason. $\square$

In Mathlib this is `TruncatedWittVector.instCommRing`, built with `Function.Surjective.commRing`. The transition map is `TruncatedWittVector.truncate`, defined with `RingHom.liftOfRightInverse` from the kernel of `WittVector.truncate`.

### Examples

**Example (The identity).** Let $I$ have one element and $\Phi = X$. Then $\Phi(w_n) = w_n(X_0, \dots, X_n)$, and $\varphi_n = X_n$ solves the equations. So the structure polynomials of $X$ are the coordinates themselves. This is the content of `WittVector.idIsPoly`.

**Example (Multiplication by $p$).** Let $\Phi = pX$. Then $\varphi_0 = pX_0$, and the recursion gives
$$p\varphi_1 = p(X_0^p + pX_1) - p^pX_0^p, \qquad \varphi_1 = (1 - p^{p-1})X_0^p + pX_1.$$
The coefficients are integers, as the theorem predicts, although the recursion divides by $p$. In characteristic $p$, the first two coordinates of $px$ are $0$ and $x_0^p$. This agrees with $px = (0, x_0^p, x_1^p, \dots)$ of Section 1.

**Example (Squaring).** Let $\Phi = X^2$. Then $\varphi_0 = X_0^2$, and
$$p\varphi_1 = (X_0^p + pX_1)^2 - X_0^{2p} = 2pX_0^pX_1 + p^2X_1^2, \qquad \varphi_1 = 2X_0^pX_1 + pX_1^2.$$
This is the product polynomial $P_1$ of Chapter 8, Section 12, with the two arguments equal.

**Example (A proof by the ghost principle).** Let $m \in \mathbb{N}$ and $x \in W(R)$. Both $x \mapsto F(x \cdot m)$ and $x \mapsto F(x) \cdot m$ are polynomial, by `WittVector.frobenius_isPoly`, `WittVector.mulN_isPoly` and `WittVector.IsPoly.comp`. Their ghost components are $m\,w_{n+1}(x)$ for both. So $F(x \cdot m) = F(x) \cdot m$ for every ring $R$. No computation with coordinates is needed.

### The library around it

- `wittStructureRat`: the structure polynomials over $\mathbb{Q}$, for $\Phi$ with rational coefficients. Mathlib defines them by substitution into `xInTermsOfW`, the inverse change of variables of the Witt polynomials. The recursion of the definition is `wittStructureRat_rec`.
- `wittStructureRat_prop`: $w_n(\varphi_0, \dots, \varphi_n) = \Phi(w_n)$ over $\mathbb{Q}$.
- `map_wittStructureInt`: the integrality theorem, in the form that the image of `wittStructureInt p Φ n` over $\mathbb{Q}$ is `wittStructureRat p Φ n`.
- `wittStructureInt_prop`: $w_n(\varphi_0, \dots, \varphi_n) = \Phi(w_n)$ over $\mathbb{Z}$.
- `WittVector.IsPoly₂`: the class of polynomial functions of two Witt vectors.
- `WittVector.IsPoly₂.ext`: the ghost principle for two arguments.
- `WittVector.IsPoly.comp`: a composite of polynomial functions is polynomial. The forms with two arguments are `WittVector.IsPoly₂.comp` and its companions.
- `WittVector.idIsPoly`, `WittVector.negIsPoly`: the identity and negation are polynomial.
- `WittVector.addIsPoly₂`, `WittVector.mulIsPoly₂`: addition and multiplication are polynomial.
- `WittVector.mulN_isPoly`: $x \mapsto x \cdot m$ is polynomial, with polynomials `WittVector.wittMulN p m` and coordinates `WittVector.mulN_coeff`.
- `WittVector.verschiebung_mul_frobenius`: $V(x \cdot F(y)) = V(x) \cdot y$. The ghost principle uses `WittVector.verschiebung_isPoly` and `WittVector.frobenius_isPoly`.
- `TruncatedWittVector.instCommRing`: the ring structure on $W_n(R)$.
- `TruncatedWittVector.truncate`: the transition ring map $W_m(R) \to W_n(R)$ for $n \le m$.

A polynomial function commutes with $W(g)$ for each ring map $g$, `WittVector.IsPoly.map`. If $p$ is invertible in $R$, the ghost map is a ring isomorphism `WittVector.ghostEquiv`, so for such rings the ghost principle is immediate. The theorem says that this case controls all rings.

### Exercises

1. (A) Let $p = 2$ and $\Phi = X_0 - X_1$. Compute $\varphi_0$ and $\varphi_1$, and check that they have integer coefficients.
2. (A) Show that the structure polynomials of the constant $\Phi = 1$ are $1, 0, 0, \dots$.
3. (A) Show that $a \equiv b \pmod{2}$ does not imply $a^2 \equiv b^2 \pmod{8}$. So the exponent $k + 1$ in the first lemma cannot be raised.
4. (B) Show that $x \mapsto (x_0, 0, 0, \dots)$ is a polynomial function with ghost components $x_0^{p^n}$. Deduce from the ghost principle for two arguments that $(x_0, 0, \dots)(y_0, 0, \dots) = (x_0y_0, 0, \dots)$, so the Teichmüller lift is multiplicative.
5. (B) Use the ghost principle for two arguments to show $V(x) \cdot V(y) = p \cdot V(xy)$.
6. (B) Show by the lemma on variables that the first $n$ coordinates of $x \cdot m$ depend only on the first $n$ coordinates of $x$.
7. (C) Let $\ell \ne p$ be a prime and $\Phi = X/\ell$. Show that the structure polynomials of $\Phi$ have coefficients in the ring $\mathbb{Z}_{(p)}$ of fractions with denominator prime to $p$, and compute $\varphi_1$. Explain why the proof of the theorem works over $\mathbb{Z}_{(p)}$.
8. (C) Show that the hypothesis of the ghost principle cannot be asked only for rings of characteristic $p$. Use $f(x) = x$ and $g(x) = (x_0, 0, 0, \dots)$, and compute their ghost components in characteristic $p$.

### Notes and history

The Mathlib docstring notes that the polynomials $\varphi_n$ do not have a standard name in the literature, and it calls them the Witt structure polynomials. The proof of integrality above is the standard one. It appears for example in the book of Hazewinkel on Witt vectors. The ghost principle is the formal version of the classical remark that an identity between Witt vector operations needs to be checked only over rings without $p$-torsion. In Mathlib, the tactics ghost_calc and ghost_simp make this remark a proof method, and Sections 1 and 2 use it many times.

### Reference

<?reference?>
