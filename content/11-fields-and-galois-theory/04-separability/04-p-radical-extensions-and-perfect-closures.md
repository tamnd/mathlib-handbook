---
title: p-radical extensions and perfect closures
kind: theory
modules:
  - Mathlib.FieldTheory.IsPerfectClosure
explains:
  E3: [IsPRadical, IsPerfectClosure, PerfectRing.lift]
  E2: [pNilradical, mem_pNilradical, pNilradical_eq_bot', pNilradical_eq_nilradical, IsPRadical.trans, IsPerfectClosure.equiv, PerfectRing.liftEquiv, PerfectClosure.isPRadical, IsPRadical.isPurelyInseparable, IsPurelyInseparable.isPRadical]
  E1: auto
lower:
  pNilradical: "A helper ideal for the kernel condition, with a definition and a lemma here"
  mem_pNilradical: "A short lemma about the helper ideal, proved in a few lines here"
  pNilradical_eq_bot': "One case of the definition of the helper ideal, part of a short lemma here"
  pNilradical_eq_nilradical: "One case of the definition of the helper ideal, part of a short lemma here"
  IsPRadical.trans: "A short closure property of p-radical maps, with a proof of a few lines"
  IsPerfectClosure.equiv: "A direct corollary of the lifting theorem, which has the full treatment here"
  PerfectRing.liftEquiv: "A repackaging of the lifting theorem as a bijection, with a two sentence proof"
  PerfectClosure.isPRadical: "An instance that links the construction of Section 2 to the predicate, with a short proof"
  IsPRadical.isPurelyInseparable: "One half of a short comparison with the definition of Section 2"
  IsPurelyInseparable.isPRadical: "One half of a short comparison with the definition of Section 2, used as an instance"
families: []
requires: [V11.C03, V06.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## p-radical extensions and perfect closures

### Overview

Section 2 builds the perfect closure $K^{\mathrm{perf}}$ of a field $K$ of characteristic $p$ from pairs $[n, x]$, and proves its universal property. This section gives the same object a characterization that does not depend on the construction. A ring homomorphism $i \colon K \to L$ is $p$-radical if each element of $L$ has a $p^n$th power in the image of $i$, and the kernel of $i$ contains only elements that a power $p^m$ sends to $0$. A perfect closure of $K$ is a $p$-radical homomorphism into a perfect ring.

The main result is a lifting theorem. If $i \colon K \to L$ is $p$-radical and $M$ is perfect, then each ring homomorphism $K \to M$ extends in exactly one way to $L$. One consequence is that any two perfect closures of $K$ are isomorphic by a unique isomorphism over $K$. The construction of Section 2 is one of them. For fields, $p$-radical means purely inseparable, so the relative perfect closure inside a perfect field is also a perfect closure.

Mathlib states all of this for commutative rings and for the exponential characteristic $p$: the characteristic if it is positive, and $1$ in characteristic $0$. A ring can have nilpotent elements, and this is why the kernel condition uses the $p$-nilradical.

### Definitions

**Definition (The p-nilradical).** Let $R$ be a commutative semiring and $p$ a natural number. The $p$-nilradical $N_p(R)$ is the nilradical of $R$ if $p > 1$, and the zero ideal if $p \le 1$.

The case $p \le 1$ is for the exponential characteristic $1$ of a field of characteristic $0$, where no nonzero element must be removed. The next lemma gives a description that is the same in the two cases.

**Lemma (Elements of the p-nilradical).** Let $R$ be a commutative semiring and $p$ a natural number.

(a) If $p > 1$, then $N_p(R)$ is the nilradical of $R$.

(b) If $p \le 1$, then $N_p(R) = 0$.

(c) An element $x$ lies in $N_p(R)$ if and only if $x^{p^n} = 0$ for some $n \in \mathbb{N}$.

*Proof.* Parts (a) and (b) are the definition. For (c) with $p > 1$, an element with $x^m = 0$ has $x^{p^m} = 0$, since $p^m > m$, and the converse is clear. For $p = 1$, $x^{p^n} = x$, so the condition says $x = 0$. For $p = 0$, the case $n = 0$ gives $x = 0$, and for $n > 0$ the condition $x^0 = 1 = 0$ makes $R$ the zero ring, so again $x = 0$. $\square$

::: mathlib
`mem_pNilradical` · `Mathlib.FieldTheory.IsPerfectClosure`

`pNilradical R p : Ideal R` is defined by an `if` on `1 < p`. The two branches are `pNilradical_eq_nilradical` and `pNilradical_eq_bot'`, and `mem_pNilradical` is part (c). For a perfect ring the ideal is zero (`PerfectRing.pNilradical_eq_bot`), since the Frobenius map is injective.

<?decl mem_pNilradical?>
:::

**Definition (p-radical homomorphism).** Let $K$ and $L$ be commutative semirings, $p$ a natural number and $i \colon K \to L$ a ring homomorphism. Then $i$ is $p$-radical if these two conditions hold.

1. For each $x \in L$ there are $n \in \mathbb{N}$ and $y \in K$ with $i(y) = x^{p^n}$.
2. The kernel of $i$ is contained in $N_p(K)$.

Condition 1 says that $L$ is radical over the image of $K$: a power $p^n$ moves each element into $i(K)$. Condition 2 says that $i$ kills only elements that a power $p^m$ also kills. For a homomorphism of fields, condition 2 is automatic, because $i$ is injective. For fields, the definition is thus a form of the purely inseparable condition of Section 2, and the theorems below prove that the two notions agree.

**Example (The identity and the Frobenius map).** The identity of $K$ is $p$-radical, with $n = 0$ and $y = x$, and with kernel $0$. Let $K$ be a commutative ring of prime characteristic $p$, and $F(x) = x^p$ its Frobenius map. Then $F$ is $p$-radical: each $x$ satisfies $F(x) = x^{p^1}$, and the kernel is the set of the $x$ with $x^p = 0$, which is in $N_p(K)$ by part (c) of the lemma.

**Example (A quotient by nilpotents).** Let $K = \mathbb{F}_p[X]/(X^p)$ and let $i \colon K \to \mathbb{F}_p$ send $X$ to $0$. Then $i$ is surjective, so condition 1 holds with $n = 0$. Its kernel is the ideal generated by the class $x$ of $X$, and each element $xg$ of it satisfies $(xg)^p = x^p g^p = 0$. So $i$ is $p$-radical. A $p$-radical homomorphism can thus fail to be injective.

::: mathlib
`IsPRadical` · `Mathlib.FieldTheory.IsPerfectClosure`

The class `IsPRadical i p` has the two fields `pow_mem'` and `ker_le'`, read through `IsPRadical.pow_mem` and `IsPRadical.ker_le`. The instance `IsPRadical.of_id` covers the identity. The lemma `IsPRadical.comap_pNilradical` says that the preimage of $N_p(L)$ is $N_p(K)$.

<?decl IsPRadical?>
:::

**Definition (Perfect closure).** Let $K$ and $L$ be commutative semirings, and let $L$ be perfect of exponential characteristic $p$, that is, the map $x \mapsto x^p$ of $L$ is bijective. A ring homomorphism $i \colon K \to L$ is a perfect closure of $K$ if it is $p$-radical.

So a perfect closure is perfect, and each element of it is a $p^n$th root of an element of $K$. The theorems below prove that it is unique up to a unique isomorphism, and that the field $K^{\mathrm{perf}}$ of Section 2 is one.

**Example (A perfect field).** Let $K$ be perfect of exponential characteristic $p$, for example a finite field or $\mathbb{Q}$. The identity of $K$ is $p$-radical, so it is a perfect closure of $K$. In characteristic $p > 0$ the Frobenius map of $K$ is also one, by the first example.

**Example (Characteristic 0).** Let $K$ and $L$ be commutative rings of exponential characteristic $1$. Each such ring is perfect, since $x \mapsto x^1$ is the identity. A homomorphism $i \colon K \to L$ is $1$-radical if and only if it is bijective: condition 1 says $i(y) = x$ for some $y$, and condition 2 says that the kernel is in $N_1(K) = 0$. So in characteristic $0$ a perfect closure of $K$ is an isomorphism.

**Example (A ring with nilpotents).** In the example of the quotient $K = \mathbb{F}_p[X]/(X^p)$, the field $\mathbb{F}_p$ is perfect, so $i \colon K \to \mathbb{F}_p$ is a perfect closure of $K$. A perfect closure kills all the nilpotent elements, as the theorems below prove in general.

::: mathlib
`IsPerfectClosure` · `Mathlib.FieldTheory.IsPerfectClosure`

`IsPerfectClosure i p` is an abbreviation for `IsPRadical i p` under the hypotheses `[ExpChar L p]` and `[PerfectRing L p]`. So the hypotheses must come in the order `[PerfectRing L p] [IsPerfectClosure i p]`. The kernel of a perfect closure is exactly $N_p(K)$ (`IsPerfectClosure.ker_eq`).

<?decl IsPerfectClosure?>
:::

### Theorems and proofs

In this part $K$, $L$ and $M$ are commutative rings of exponential characteristic $p$, and $i \colon K \to L$ is a ring homomorphism. In a perfect ring $M$ the map $x \mapsto x^{p^n}$ is a ring automorphism, and $a^{1/p^n}$ is the image of $a$ under its inverse. The identity $(a + b)^{p^n} = a^{p^n} + b^{p^n}$ holds in each ring of exponential characteristic $p$, and so does the same identity with $a - b$.

**Proposition (Composition).** Let $i \colon K \to L$ and $f \colon L \to M$ be $p$-radical. Then $f \circ i$ is $p$-radical.

*Proof.* Let $x \in M$, and choose $n$ and $y \in L$ with $f(y) = x^{p^n}$, then $m$ and $z \in K$ with $i(z) = y^{p^m}$. Then $f(i(z)) = f(y)^{p^m} = x^{p^{n+m}}$. Next let $f(i(x)) = 0$. Then $i(x) \in N_p(L)$, so $i(x^{p^n}) = i(x)^{p^n} = 0$ for some $n$, and condition 2 for $i$ gives $m$ with $(x^{p^n})^{p^m} = 0$. So $x^{p^{n+m}} = 0$. $\square$

::: mathlib
`IsPRadical.trans` · `Mathlib.FieldTheory.IsPerfectClosure`

The theorem gives `IsPRadical (f.comp i) p` from the instances `[IsPRadical i p]` and `[IsPRadical f p]`. It is a theorem, not an instance.

<?decl IsPRadical.trans?>
:::

**Lemma (Uniqueness of extensions).** Let $i$ be $p$-radical, $M$ perfect, and $f, g \colon L \to M$ ring homomorphisms with $f \circ i = g \circ i$. Then $f = g$.

*Proof.* Let $x \in L$, and choose $n$ and $y$ with $i(y) = x^{p^n}$. Then $f(x)^{p^n} = f(i(y)) = g(i(y)) = g(x)^{p^n}$. The map $a \mapsto a^{p^n}$ of $M$ is injective, so $f(x) = g(x)$. $\square$

In Mathlib this is `IsPRadical.injective_comp_of_perfect`. The proof uses only that $N_p(M) = 0$, so it also holds for a reduced ring $M$ (`IsPRadical.injective_comp`).

**Theorem (Lifting to a perfect ring).** Let $i \colon K \to L$ be $p$-radical, $M$ perfect, and $j \colon K \to M$ a ring homomorphism. Then there is exactly one ring homomorphism $\psi \colon L \to M$ with $\psi \circ i = j$. If $i(y) = x^{p^n}$, then $\psi(x) = j(y)^{1/p^n}$.

*Proof.* Uniqueness is the lemma. For existence, define $\psi(x) = j(y)^{1/p^n}$ for a choice of $n$ and $y$ with $i(y) = x^{p^n}$.

The value does not depend on the choice. Let also $i(y') = x^{p^{n'}}$. Then $i(y^{p^{n'}}) = x^{p^{n + n'}} = i(y'^{p^n})$, so $y^{p^{n'}} - y'^{p^n}$ is in the kernel of $i$. By condition 2 there is $m$ with $(y^{p^{n'}} - y'^{p^n})^{p^m} = 0$, that is, $y^{p^{n'+m}} = y'^{p^{n+m}}$. Apply $j$, and put $a = j(y)^{1/p^n}$ and $a' = j(y')^{1/p^{n'}}$. Then
$$a^{p^{n+n'+m}} = j(y)^{p^{n'+m}} = j(y')^{p^{n+m}} = a'^{p^{n+n'+m}}.$$
The map $b \mapsto b^{p^{n+n'+m}}$ of $M$ is injective, so $a = a'$.

The map $\psi$ is additive. Let $i(y_1) = x_1^{p^{n_1}}$ and $i(y_2) = x_2^{p^{n_2}}$, and put $N = n_1 + n_2$. Then
$$i\bigl(y_1^{p^{n_2}} + y_2^{p^{n_1}}\bigr) = x_1^{p^N} + x_2^{p^N} = (x_1 + x_2)^{p^N}.$$
So $\psi(x_1 + x_2) = \bigl(j(y_1)^{p^{n_2}} + j(y_2)^{p^{n_1}}\bigr)^{1/p^N}$. The map $b \mapsto b^{1/p^N}$ is additive, and it sends $j(y_1)^{p^{n_2}}$ to $j(y_1)^{1/p^{n_1}}$. So $\psi(x_1 + x_2) = \psi(x_1) + \psi(x_2)$. The same computation with products shows that $\psi$ is multiplicative. With $n = 0$, $\psi(1) = j(1) = 1$, $\psi(0) = 0$ and $\psi(i(y)) = j(y)$. $\square$

The proof does not use that $L$ is perfect. Only the target $M$ must have $p^n$th roots.

::: mathlib
`PerfectRing.lift` · `Mathlib.FieldTheory.IsPerfectClosure`

`PerfectRing.lift i j p : L →+* M` needs `[IsPRadical i p]` and `[PerfectRing M p]`, with the exponential characteristic `p` on the three rings. The formula of the theorem is `PerfectRing.lift_apply`, with the inverse of `iterateFrobeniusEquiv M p n` for $b \mapsto b^{1/p^n}$, and `PerfectRing.lift_comp` is $\psi \circ i = j$. The file describes it as the analogue of `IsAlgClosed.lift` and `IsSepClosed.lift`.

<?decl PerfectRing.lift?>
:::

**Corollary (The universal property).** Let $i \colon K \to L$ be $p$-radical and $M$ perfect. Then $j \mapsto \psi$ of the theorem is a bijection from the ring homomorphisms $K \to M$ to the ring homomorphisms $L \to M$, and its inverse is $f \mapsto f \circ i$.

*Proof.* The theorem gives $\psi \circ i = j$. Conversely, for $f \colon L \to M$ the lift of $f \circ i$ and $f$ agree on $i(K)$, so they are equal by the lemma. $\square$

::: mathlib
`PerfectRing.liftEquiv` · `Mathlib.FieldTheory.IsPerfectClosure`

`PerfectRing.liftEquiv M i p : (K →+* M) ≃ (L →+* M)`. It generalizes the equivalence `PerfectClosure.lift` of Section 2, which is the case of the map `PerfectClosure.of`.

<?decl PerfectRing.liftEquiv?>
:::

**Corollary (Uniqueness of the perfect closure).** Let $i \colon K \to L$ and $j \colon K \to M$ be perfect closures of $K$. Then there is exactly one ring isomorphism $\varphi \colon L \to M$ with $\varphi \circ i = j$.

*Proof.* Let $\varphi$ be the lift of $j$ along $i$, and $\varphi'$ the lift of $i$ along $j$. Then $\varphi' \circ \varphi$ is a ring homomorphism $L \to L$ with $\varphi' \circ \varphi \circ i = i$, and the identity has the same property. By the lemma, $\varphi' \circ \varphi$ is the identity, and in the same way $\varphi \circ \varphi'$ is the identity. Uniqueness is the lemma. $\square$

::: mathlib
`IsPerfectClosure.equiv` · `Mathlib.FieldTheory.IsPerfectClosure`

`IsPerfectClosure.equiv i j p : L ≃+* M`, with `IsPerfectClosure.equiv_comp` for $\varphi \circ i = j$. Its underlying homomorphism is `PerfectRing.lift i j p`.

<?decl IsPerfectClosure.equiv?>
:::

**Proposition (The construction is a perfect closure).** Let $K$ be a commutative ring of prime characteristic $p$, and $\iota \colon K \to K^{\mathrm{perf}}$ the map of Section 2, with the same construction for a ring. Then $\iota$ is $p$-radical, so it is a perfect closure of $K$.

*Proof.* Property 4 of Section 2 gives $[n, x]^{p^n} = \iota(x)$, and this is condition 1. Let $\iota(x) = [0, x] = [0, 0]$. For a ring, the equality test of Section 2 gives $m$ with $x^{p^m} = 0^{p^m} = 0$, which is condition 2. The ring $K^{\mathrm{perf}}$ is perfect by property 3. $\square$

::: mathlib
`PerfectClosure.isPRadical` · `Mathlib.FieldTheory.IsPerfectClosure`

The instance `IsPRadical (PerfectClosure.of K p) p`, for `[Fact p.Prime]` and `[CharP K p]`. With `PerfectClosure.instPerfectRing` it gives `IsPerfectClosure (PerfectClosure.of K p) p`. The second part of the proof reads `PerfectClosure.mk_eq_iff`.

<?decl PerfectClosure.isPRadical?>
:::

**Proposition (Fields).** Let $L/K$ be an extension of fields of exponential characteristic $p$. Then the map $K \to L$ is $p$-radical if and only if $L/K$ is purely inseparable.

*Proof.* The map $K \to L$ is injective, so condition 2 holds. In characteristic $p > 0$, condition 1 is the definition of Section 2: each $\alpha \in L$ has $\alpha^{p^n} \in K$ for some $n$. In characteristic $0$, condition 1 with $p = 1$ says $L = K$, and this is the definition of Section 2 in that case. $\square$

::: mathlib
`IsPRadical.isPurelyInseparable` · `Mathlib.FieldTheory.IsPerfectClosure`

The theorem gives `IsPurelyInseparable K L` from `[IsPRadical (algebraMap K L) p]`. The converse is the instance `IsPurelyInseparable.isPRadical`. Both directions rest on `isPurelyInseparable_iff_pow_mem`.

<?decl IsPRadical.isPurelyInseparable?>
:::

**Corollary (The relative perfect closure).** Let $E/F$ be an extension of fields of exponential characteristic $p$, with $E$ perfect. Then the map from $F$ to the relative perfect closure $\{\alpha \in E : \alpha^{p^n} \in F \text{ for some } n\}$ is a perfect closure of $F$.

*Proof.* The relative perfect closure is purely inseparable over $F$, so the map is $p$-radical by the proposition on fields. It is perfect: if $\alpha^{p^n} \in F$ and $\beta$ is the $p$th root of $\alpha$ in $E$, then $\beta^{p^{n+1}} \in F$, so $\beta$ is in it. $\square$

In Mathlib, Lean finds `IsPerfectClosure (algebraMap F (perfectClosure F E)) p` by itself, from `IsPurelyInseparable.isPRadical` and the instance `perfectClosure.perfectRing`.

### Examples

**Example (The perfect closure of $\mathbb{F}_p(t)$ in an algebraic closure).** Let $K = \mathbb{F}_p(t)$ and $\Omega$ an algebraic closure of $K$. The field $\Omega$ is perfect. Let $u_n \in \Omega$ be the unique root of $X^{p^n} - t$. The relative perfect closure of $K$ in $\Omega$ is $L = \bigcup_n K(u_n)$, since an element $\alpha$ with $\alpha^{p^n} = g(t)/h(t)$ is $g(u_n)/h(u_n)$, by the computation of Section 2. By the corollary on the relative perfect closure, $K \to L$ is a perfect closure. The uniqueness corollary gives an isomorphism $K^{\mathrm{perf}} \to L$ over $K$. The lifting formula, with $\iota(t) = [n, t]^{p^n}$, shows that it sends $[n, t]$ to $u_n$, and in general $[n, x]$ to the root $x^{1/p^n}$ in $\Omega$.

**Example (Frobenius as a perfect closure).** Let $K$ be a perfect field of characteristic $p > 0$, and $F$ its Frobenius map. The identity and $F$ are two perfect closures of $K$. The uniqueness corollary gives an isomorphism $\varphi \colon K \to K$ with $\varphi \circ \mathrm{id} = F$, so $\varphi = F$. In the other direction, the lift of the identity along $F$ is the map $\psi$ with $\psi(x^p) = x$, that is, $\psi = F^{-1}$. So the lifting formula $\psi(x) = j(y)^{1/p^n}$ with $n = 0$ and $F(y) = x$ gives $\psi(x) = y = x^{1/p}$.

**Example (Embeddings of a purely inseparable extension).** Let $L/K$ be purely inseparable and $M$ an algebraically closed field that contains $K$. The field $M$ is perfect. By the proposition on fields and the universal property, the inclusion $K \to M$ has exactly one extension to an embedding $L \to M$. This is the fact that a purely inseparable extension has separable degree $1$ (Section 2). For $L = K(u)$ with $u^p = t$ and $K = \mathbb{F}_p(t)$, the extension sends $u$ to the only root of $X^p - t$ in $M$.

**Example (A non-reduced ring).** Let $K = \mathbb{F}_p[X]/(X^p)$, with $x$ the class of $X$, as in the definitions. The construction of Section 2 for a ring gives $K^{\mathrm{perf}}$, and the map $i \colon K \to \mathbb{F}_p$ with $i(x) = 0$ is a second perfect closure. By the uniqueness corollary, $K^{\mathrm{perf}}$ is isomorphic to $\mathbb{F}_p$. In particular $\iota(x) = 0$, as the equality test confirms: $x^p = 0$.

### The library around it

The file `Mathlib.FieldTheory.IsPerfectClosure` treats $p$-radical maps of commutative semirings, and moves to commutative rings for the lifting results, because the proof of well definedness above subtracts two elements. The declarations of the section are these.

- `pNilradical`: the ideal $N_p(R)$, the nilradical for $p > 1$ and the zero ideal otherwise, defined by an `if` so that the definition needs no hypothesis on `p`.
- `pNilradical_eq_nilradical`: for `1 < p`, the $p$-nilradical is `nilradical R`, part (a) of the lemma.
- `pNilradical_eq_bot'`: for `p ≤ 1`, the $p$-nilradical is `⊥`, part (b) of the lemma. The variant `pNilradical_eq_bot` takes the hypothesis `¬ 1 < p`.
- `IsPurelyInseparable.isPRadical`: a purely inseparable extension of fields is $p$-radical, the converse half of the proposition on fields. Lean uses it as an instance.
- `IsPRadical.isPurelyInseparable`: the direct half of the proposition on fields.

The lemma `RingHom.pNilradical_le_ker_of_perfectRing` says that each homomorphism into a perfect ring kills $N_p(K)$, and `sub_mem_pNilradical_iff_pow_expChar_pow_eq` restates condition 2 for a difference. Composition with the lifts gives `PerfectRing.lift_comp_lift` and `IsPerfectClosure.equiv_comp_equiv`. The absolute separable closure has the same pattern in `Mathlib.FieldTheory.IsSepClosed`, with `IsSepClosed.lift` for the lift, and Section 5 treats it.

### Exercises

1. (A) Show that $N_p(R)$ is an ideal of $R$ for $p > 1$, without the name nilradical: use the identity $(a + b)^{p^n} = a^{p^n} + b^{p^n}$ when $R$ has characteristic $p$.
2. (A) Let $i \colon K \to L$ be surjective with kernel in $N_p(K)$. Show that $i$ is $p$-radical. Deduce that $K \to K/N_p(K)$ is $p$-radical.
3. (A) Show that the inclusion $\mathbb{F}_p(t^p) \to \mathbb{F}_p(t)$ is $p$-radical, and that it is not a perfect closure.
4. (B) Let $f \circ i$ and $i$ be $p$-radical, and $i$ surjective. Show that $f$ is $p$-radical. Give an example where $f \circ i$ is $p$-radical but $i$ is not.
5. (B) Let $i \colon K \to L$ be a perfect closure. Show that the kernel of $i$ is $N_p(K)$.
6. (C) Let $i \colon K \to L$ be a perfect closure and $L$ a field. Show that $K$ has only one prime ideal, $N_p(K)$, when $p > 1$.
7. (B) Let $K = \mathbb{F}_p(s, t)$. Describe a perfect closure of $K$ as a union of subfields of an algebraic closure, and compute the degree of the subfield generated by $s^{1/p^n}$ and $t^{1/p^n}$ over $K$.
8. (B) Let $i \colon K \to L$ be $p$-radical, with $K$ and $L$ fields. Show that each ring homomorphism $L \to L$ that is the identity on $i(K)$ is the identity of $L$, without the assumption that $L$ is perfect.
9. (C) Let $i \colon K \to L$ be $p$-radical. Show that the map $\mathrm{Spec}\, L \to \mathrm{Spec}\, K$, $\mathfrak{q} \mapsto i^{-1}(\mathfrak{q})$, is a bijection.

### Notes and history

The perfect closure of a field is classical, and the radical condition goes back to the study of inseparable extensions. The ring version, with a kernel condition, is the form that algebraic geometry in characteristic $p$ uses for the perfection of a ring. The use of the exponential characteristic lets the same statements cover characteristic $0$, where all the objects are trivial.

### Reference

<?reference?>
