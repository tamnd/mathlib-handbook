---
title: Separable contractions and the Wronskian
kind: theory
modules:
  - Mathlib.RingTheory.Polynomial.SeparableDegree
  - Mathlib.RingTheory.Polynomial.Wronskian
explains:
  E3: [Polynomial.IsSeparableContraction, Irreducible.hasSeparableContraction]
  E2: [Polynomial.HasSeparableContraction, Polynomial.HasSeparableContraction.degree, Polynomial.HasSeparableContraction.dvd_degree, "Polynomial.HasSeparableContraction.dvd_degree'", Polynomial.IsSeparableContraction.degree_eq, Polynomial.wronskian_eq_of_sum_zero, Polynomial.degree_wronskian_lt_add, Polynomial.natDegree_wronskian_lt_add]
  E1: auto
lower:
  Polynomial.HasSeparableContraction: "the existence statement for the E3 definition Polynomial.IsSeparableContraction, the conclusion of the E3 theorem Irreducible.hasSeparableContraction"
  Polynomial.HasSeparableContraction.degree: "the separable degree, the degree of the contraction that the existence statement chooses"
  Polynomial.HasSeparableContraction.dvd_degree: "a corollary of Polynomial.HasSeparableContraction.dvd_degree' on the degree of an expanded polynomial"
  "Polynomial.HasSeparableContraction.dvd_degree'": "the degree of the E3 definition Polynomial.IsSeparableContraction under the substitution of a power of X"
  Polynomial.IsSeparableContraction.degree_eq: "the uniqueness of the degree of a separable contraction, a check that Polynomial.HasSeparableContraction.degree does not depend on the choice"
  Polynomial.wronskian_eq_of_sum_zero: "a computation with the definition Polynomial.wronskian, a step of the theorem of Mason and Stothers"
  Polynomial.degree_wronskian_lt_add: "the degree bound for Polynomial.wronskian, a step of the theorem of Mason and Stothers"
  Polynomial.natDegree_wronskian_lt_add: "the form of Polynomial.degree_wronskian_lt_add with natDegree, which needs a nonzero Wronskian"
families: []
requires: [V06.C05, V06.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Separable contractions and the Wronskian

### Overview

Section 3 used the derivative to detect multiple roots: over a field $K$, a polynomial $f$ with $\gcd(f, f') = 1$ has no multiple root in any extension. In characteristic $0$ every irreducible polynomial has this property. In characteristic $p$ it can fail, since $f' = 0$ for $f = X^p - t$ over $\mathbb{F}_p(t)$. This section shows that the failure has a simple form. Each irreducible polynomial $f$ in characteristic $p$ is $g(X^{p^m})$ for a polynomial $g$ that has no multiple roots and an integer $m \ge 0$. The polynomial $g$ is a separable contraction of $f$, and its degree, the separable degree of $f$, does not depend on the choice of $g$. The separable degree divides $\deg f$, and the quotient is a power of $p$. In field theory, this degree counts the distinct roots of $f$ in an algebraic closure.

The second half of the section treats the Wronskian $W(a, b) = a b' - a' b$ of two polynomials. Its two main properties are an identity for three polynomials with sum $0$ and a bound on its degree. These are the first steps of the theorem of Mason and Stothers, the analogue of the abc conjecture for polynomials, which a later volume proves.

### Definitions

Let $K$ be a field. Section 3 defines the derivative $f'$ of $f \in K[X]$.

**Definition (Separable polynomial).** A polynomial $f \in K[X]$ is separable if $f$ and $f'$ are coprime, that is, $a f + b f' = 1$ for some $a, b \in K[X]$.

By the theorem of Section 3 on square factors, a separable polynomial has no multiple root in any extension field. The library predicate is `Polynomial.Separable`, and its full theory is in Volume 11. A nonzero constant is separable, and $0$ is not.

**Definition (Exponential characteristic).** The exponential characteristic of $K$ is $q = 1$ if $K$ has characteristic $0$, and $q = p$ if $K$ has characteristic $p > 0$. In the library this is the class `ExpChar K q`.

**Definition (Expansion).** For $n \ge 1$ and $g = \sum_i b_i X^i \in K[X]$, the expansion of $g$ by $n$ is $g(X^n) = \sum_i b_i X^{i n}$. In the library this is `Polynomial.expand K n g`. The map $g \mapsto g(X^n)$ is an injective ring homomorphism (`Polynomial.expand_injective`), and it multiplies the degree by $n$ (`Polynomial.natDegree_expand`).

**Definition (Separable contraction).** Let $q$ be the exponential characteristic of $K$ and $f \in K[X]$. A separable contraction of $f$ is a separable polynomial $g \in K[X]$ with $g(X^{q^m}) = f$ for some $m \ge 0$. The polynomial $f$ has a separable contraction if such a $g$ exists. Then the separable degree of $f$ is the degree of a chosen separable contraction.

::: mathlib
`Polynomial.IsSeparableContraction` · `Mathlib.RingTheory.Polynomial.SeparableDegree`

The predicate `IsSeparableContraction q f g` says `g.Separable` and that `expand F (q ^ m) g = f` for some `m`. It is defined over a commutative semiring and for any natural number `q`, so the theorems that need a field add `[ExpChar F q]`. The existence predicate is `Polynomial.HasSeparableContraction q f`, the chosen contraction is `Polynomial.HasSeparableContraction.contraction`, and its degree is `Polynomial.HasSeparableContraction.degree`.

<?decl Polynomial.IsSeparableContraction?>
:::

**Definition (Wronskian).** Let $R$ be a commutative ring and $a, b \in R[X]$. The Wronskian of $a$ and $b$ is $W(a, b) = a b' - a' b$. In the library this is `Polynomial.wronskian a b`.

The Wronskian is bilinear and alternating: $W(a, a) = 0$ (`Polynomial.wronskian_self_eq_zero`), and so $W(b, a) = -W(a, b)$ (`Polynomial.wronskian_neg_eq`). Over a field and for $a \ne 0$, $W(a, b) = a^2 (b/a)'$ in the field of rational functions, so the Wronskian measures how far $b/a$ is from a constant.

### Theorems and proofs

#### Two lemmas on derivatives

Let $K$ be a field of characteristic $p > 0$.

**Lemma (Polynomials with zero derivative).** Let $f \in K[X]$. Then $f' = 0$ if and only if $f = g(X^p)$ for some $g \in K[X]$.

*Proof.* Write $f = \sum_i a_i X^i$. The coefficient of $X^{i-1}$ in $f'$ is $i a_i$. In $K$, $i a_i = 0$ if and only if $a_i = 0$ or $p \mid i$. So $f' = 0$ if and only if $a_i = 0$ for each $i$ not divisible by $p$, that is, $f = \sum_j a_{jp} X^{jp} = g(X^p)$ with $g = \sum_j a_{jp} X^j$. $\square$

In the library the polynomial $g$ is `Polynomial.contract p f`, and `Polynomial.expand_contract` says that $g(X^p) = f$ when $f' = 0$.

**Lemma (Irreducible polynomials with nonzero derivative).** Let $K$ be any field and $f \in K[X]$ irreducible. If $f' \ne 0$, then $f$ is separable.

*Proof.* Let $d = \gcd(f, f')$. Then $d \mid f$, and $f$ is irreducible, so $d$ is $1$ or $f$ up to a unit. If $d = f$, then $f \mid f'$. But $f' \ne 0$ and $\deg f' < \deg f$, so this is false. So $d = 1$. The ring $K[X]$ is a principal ideal domain, so $a f + b f' = 1$ for some $a, b$. $\square$

The library has the equivalence `Polynomial.separable_iff_derivative_ne_zero` for an irreducible $f$.

#### Existence of a separable contraction

**Theorem (Separable contractions of irreducible polynomials).** Let $K$ be a field of exponential characteristic $q$ and $f \in K[X]$ irreducible. Then $f$ has a separable contraction: there are $m \ge 0$ and a separable $g \in K[X]$ with $f = g(X^{q^m})$.

*Proof.* Suppose first that $K$ has characteristic $0$, so $q = 1$. The polynomial $f$ has degree $n \ge 1$, and the coefficient of $X^{n-1}$ in $f'$ is $n a_n \ne 0$. So $f' \ne 0$, and $f$ is separable by the second lemma. Take $g = f$ and $m = 0$.

Now let $K$ have characteristic $p$, so $q = p$. Use strong induction on $\deg f$. If $f' \ne 0$, then $f$ is separable by the second lemma, and again $g = f$ and $m = 0$. If $f' = 0$, then $f = f_1(X^p)$ by the first lemma, and $\deg f_1 = \deg f / p < \deg f$. The polynomial $f_1$ is irreducible. Indeed, $f_1$ is not a unit, since $f$ is not. If $f_1 = u v$, then $f = u(X^p) \, v(X^p)$, so one factor, say $u(X^p)$, is a unit, that is, a nonzero constant. Then $u$ is the same constant, a unit. By induction, $f_1 = g(X^{p^m})$ with $g$ separable. Then $f = g(X^{p^m})(X^p) = g(X^{p^{m+1}})$. $\square$

::: mathlib
`Irreducible.hasSeparableContraction` · `Mathlib.RingTheory.Polynomial.SeparableDegree`

For a field `F` with `[ExpChar F q]` and `f : F[X]` with `Irreducible f`, it gives `HasSeparableContraction q f`. The library proof splits into the cases of characteristic `0` and of a prime characteristic, as the proof here does. The case of characteristic `p` is the strong induction on the degree with `Polynomial.contract`.

<?decl Irreducible.hasSeparableContraction?>
:::

#### The separable degree

**Proposition (The degree of a separable contraction).** Let $K$ be a field of exponential characteristic $q$, and let $g$ and $h$ be separable contractions of $f \in K[X]$. Then $\deg g = \deg h$.

*Proof.* Let $f = g(X^{q^m}) = h(X^{q^k})$, and suppose $m \le k$. The map $u \mapsto u(X^{q^m})$ is injective, and $h(X^{q^k}) = h(X^{q^{k-m}})(X^{q^m})$, so $g = h(X^{q^{k-m}})$. If $k = m$, then $g = h$. If $k > m$, then $q = p > 1$, and $g' = 0$ by the first lemma. A separable $g$ with $g' = 0$ satisfies $a g = 1$, so $g$ is a nonzero constant. Then $0 = \deg g = q^{k-m} \deg h$, so $\deg h = 0 = \deg g$. $\square$

In the library this is `Polynomial.IsSeparableContraction.degree_eq`: each separable contraction has the degree `Polynomial.HasSeparableContraction.degree` of the chosen one. The two equal expansions are compared in `Polynomial.contraction_degree_eq_or_insep`.

**Corollary (The separable degree divides the degree).** Let $f$ have a separable contraction, of degree $d$. Then $\deg f = d \, q^m$ for some $m \ge 0$. In particular $d \mid \deg f$.

*Proof.* If $f = g(X^{q^m})$, then $\deg f = q^m \deg g$, since expansion by $q^m$ multiplies the degree by $q^m$. $\square$

In the library these are `Polynomial.HasSeparableContraction.dvd_degree'` and `Polynomial.HasSeparableContraction.dvd_degree`. They hold over any commutative semiring and for any $q$, because the proof uses only the degree of an expansion.

#### The Wronskian

Let $R$ be a commutative ring and $a, b, c \in R[X]$.

**Proposition (Wronskian of a sum zero triple).** If $a + b + c = 0$, then $W(a, b) = W(b, c) = W(c, a)$.

*Proof.* Put $c = -a - b$. By bilinearity, $W(b, c) = -W(b, a) - W(b, b) = W(a, b) - 0$. The same computation with $a = -b - c$ gives $W(c, a) = W(b, c)$. $\square$

In the library this is `Polynomial.wronskian_eq_of_sum_zero`, in the form $W(a, b) = W(b, c)$.

**Proposition (Degree of the Wronskian).** Let $a, b \in R[X]$ be nonzero. Then $\deg W(a, b) < \deg a + \deg b$, where $\deg 0 = -\infty$. If $W(a, b) \ne 0$, the same bound holds for the natural number degree.

*Proof.* The derivative lowers the degree by at least $1$: $\deg b' \le \deg b - 1$, and $b' = 0$ when $b$ is constant. So $\deg(a b') \le \deg a + \deg b - 1$, and in the same way $\deg(a' b) \le \deg a + \deg b - 1$. The degree of a difference is at most the larger degree. If $a$ and $b$ are both constants, then $W(a, b) = 0$, whose degree is $-\infty$. $\square$

In the library these are `Polynomial.degree_wronskian_lt_add` and `Polynomial.natDegree_wronskian_lt_add`. The second needs $W(a, b) \ne 0$: for $a = b = 1$ the natural number degree of $W = 0$ is $0$, which is not less than $0 + 0$.

In the theorem of Mason and Stothers, $a + b + c = 0$ with $a, b, c$ coprime over a field $K$. The Wronskian $W = W(a, b)$ is then nonzero unless $a' = b' = 0$ (`IsCoprime.wronskian_eq_zero_iff`). Each multiple root of $a$, $b$ or $c$ is a root of $W$ of multiplicity at least one less, and the degree bound of the proposition compares these counts with the radical of $a b c$, defined in Section 8.

### Examples

**Example (A purely inseparable polynomial).** Let $p$ be prime, $K = \mathbb{F}_p(t)$ and $f = X^{p^2} - t$. The polynomial $f$ is Eisenstein at the prime $t$ of $\mathbb{F}_p[t]$, so it is irreducible over $K$ by Section 2. Its derivative is $p^2 X^{p^2 - 1} = 0$. The proof of the theorem gives $f_1 = X^p - t$, again with $f_1' = 0$, and then $g = X - t$, which is separable. So $f = g(X^{p^2})$, the separable degree of $f$ is $1$, and $\deg f = 1 \cdot p^2$. In an algebraic closure, $f = (X - \tau)^{p^2}$ with $\tau^{p^2} = t$, so $f$ has exactly one distinct root.

**Example (A mixed case).** Let $p$ be an odd prime, $K = \mathbb{F}_p(t)$ and $f = X^{2p} - t$. It is irreducible by the criterion of Eisenstein at $t$, and $f' = 2p X^{2p-1} = 0$. Then $f = g(X^p)$ with $g = X^2 - t$. Here $g' = 2X \ne 0$, and $g$ is irreducible, so $g$ is separable by the second lemma. So the separable degree of $f$ is $2$, and $\deg f = 2 \cdot p$. The polynomial $f$ has $2$ distinct roots $\pm \sigma$ in an algebraic closure, where $\sigma^2 = \tau$ and $\tau^p = t$, each of multiplicity $p$.

**Example (Characteristic $0$).** Over $\mathbb{Q}$ the exponential characteristic is $1$. Each irreducible $f$ is its own separable contraction, with $m = 0$, and its separable degree is $\deg f$. For example $X^4 + 1$, which is irreducible over $\mathbb{Q}$ by Section 2, has separable degree $4$.

**Counterexample (Irreducibility is needed).** Over $\mathbb{F}_p$, the polynomial $f = X^p \cdot (X + 1) = X^{p+1} + X^p$ has no separable contraction. Indeed $f' = X^p \ne 0$, so $f$ is not $g(X^{p^m})$ for $m \ge 1$, and $f$ itself is not separable, since $X$ divides both $f$ and $f'$.

**Example (A Wronskian).** Over $\mathbb{Q}$, let $a = X^2$ and $b = X + 1$. Then $W(a, b) = X^2 \cdot 1 - 2X (X + 1) = -X^2 - 2X$. Its degree is $2 < 2 + 1$, as the proposition says. With $c = -X^2 - X - 1$, so that $a + b + c = 0$, $W(b, c) = (X + 1)(-2X - 1) - 1 \cdot (-X^2 - X - 1) = -X^2 - 2X$, which agrees with $W(a, b)$.

### The library around it

- `Mathlib.RingTheory.Polynomial.SeparableDegree` defines `Polynomial.IsSeparableContraction`, `Polynomial.HasSeparableContraction`, `Polynomial.HasSeparableContraction.contraction` and `Polynomial.HasSeparableContraction.degree`. It proves `Irreducible.hasSeparableContraction`, the uniqueness `Polynomial.IsSeparableContraction.degree_eq`, and the divisibility `Polynomial.HasSeparableContraction.dvd_degree` with the exact form `Polynomial.HasSeparableContraction.dvd_degree'`.
- `Mathlib.Algebra.Polynomial.Expand` has `Polynomial.expand`, `Polynomial.contract`, `Polynomial.expand_contract`, `Polynomial.expand_injective` and `Polynomial.natDegree_expand`.
- `Mathlib.RingTheory.Polynomial.Wronskian` defines `Polynomial.wronskian` and the bilinear form `Polynomial.wronskianBilin`, and proves `Polynomial.wronskian_eq_of_sum_zero`, `Polynomial.degree_wronskian_lt_add`, `Polynomial.natDegree_wronskian_lt_add` and `IsCoprime.wronskian_eq_zero_iff`.
- The theorem of Mason and Stothers is `Polynomial.abc`, with its home in Volume 12. It uses the radical `UniqueFactorizationMonoid.radical` of Section 8.

The separable degree of the library is defined for polynomials. The separable degree of a field extension, which counts embeddings into an algebraic closure, is a different definition in the field theory of Volume 11. For a simple extension $K(\alpha)$ with minimal polynomial $f$, the two agree.

### Exercises

1. (A) Find a separable contraction of $X^{9} - t$ and of $X^{6} - t$ over $\mathbb{F}_3(t)$, and give their separable degrees.
2. (A) Compute $W(X^3, X^2 + 1)$ over $\mathbb{Q}$ and check `Polynomial.degree_wronskian_lt_add`.
3. (A) Prove that $W(a, b c) = c \, W(a, b) + b \, W(a, c) + a' b c$ for all $a, b, c \in R[X]$.
4. (B) Let $K$ be a finite field. Prove that every irreducible $f \in K[X]$ is separable. Hint: every element of $K$ is a $p$-th power, so $g(X^p)$ is the $p$-th power of a polynomial.
5. (B) Let $f$ be irreducible with separable contraction $g$ and $f = g(X^{q^m})$. Prove that $m$ is unique, and that $g$ is irreducible.
6. (B) Prove that $W(a, b) = 0$ in $\mathbb{Q}[X]$ for nonzero $a, b$ if and only if $a$ and $b$ are proportional over $\mathbb{Q}$.
7. (C) Let $a, b, c \in \mathbb{C}[X]$ be coprime with $a + b + c = 0$, not all constant, and let $W = W(a, b) = W(b, c)$. Prove that $W \ne 0$ and that $a / \operatorname{rad}(a)$, $b / \operatorname{rad}(b)$ and $c / \operatorname{rad}(c)$ divide $W$. Then use the degree bound for $W(b, c)$ to show $\deg a < \deg \operatorname{rad}(a b c)$. This is one third of the theorem of Mason and Stothers.

### Notes and history

The separable contraction gives the factorization of the degree of an irreducible polynomial into a separable part and a power of $p$. In field theory this is the factorization $[K(\alpha) : K] = [K(\alpha) : K]_s \, [K(\alpha) : K]_i$ of the degree into the separable degree and the inseparable degree. The Wronskian of two functions comes from the theory of linear differential equations. Its use for polynomials gives the short proof of the theorem of Mason and Stothers, and from there a proof of the theorem of Fermat for polynomials. See Lang, *Algebra*, Chapter IV and Chapter V.

### Reference

<?reference?>
