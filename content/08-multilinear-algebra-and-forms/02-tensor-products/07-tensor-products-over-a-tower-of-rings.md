---
title: Tensor products over a tower of rings
kind: theory
modules:
  - Mathlib.LinearAlgebra.TensorProduct.Tower
  - Mathlib.RingTheory.IsTensorProduct
explains:
  E3: [TensorProduct.AlgebraTensorModule.lift]
  E2: [TensorProduct.AlgebraTensorModule.curry, TensorProduct.AlgebraTensorModule.uncurry, TensorProduct.AlgebraTensorModule.lcurry, TensorProduct.AlgebraTensorModule.lift.equiv, TensorProduct.AlgebraTensorModule.mk, TensorProduct.AlgebraTensorModule.map, TensorProduct.AlgebraTensorModule.congr, TensorProduct.AlgebraTensorModule.mapBilinear, TensorProduct.AlgebraTensorModule.homTensorHomMap, TensorProduct.AlgebraTensorModule.rid, TensorProduct.AlgebraTensorModule.assoc, TensorProduct.AlgebraTensorModule.leftComm, TensorProduct.AlgebraTensorModule.rightComm, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm, IsTensorProduct, Algebra.IsPushout]
  E1: auto
lower:
  TensorProduct.AlgebraTensorModule.curry: "the inverse of TensorProduct.AlgebraTensorModule.lift"
  TensorProduct.AlgebraTensorModule.uncurry: "TensorProduct.AlgebraTensorModule.lift as a B-linear map"
  TensorProduct.AlgebraTensorModule.lcurry: "TensorProduct.AlgebraTensorModule.curry as a B-linear map"
  TensorProduct.AlgebraTensorModule.lift.equiv: "TensorProduct.AlgebraTensorModule.lift as a linear equivalence"
  TensorProduct.AlgebraTensorModule.mk: "the A-linear form of TensorProduct.mk"
  TensorProduct.AlgebraTensorModule.map: "the A-linear form of TensorProduct.map"
  TensorProduct.AlgebraTensorModule.congr: "TensorProduct.AlgebraTensorModule.map for equivalences"
  TensorProduct.AlgebraTensorModule.mapBilinear: "the A-linear form of TensorProduct.mapBilinear"
  TensorProduct.AlgebraTensorModule.homTensorHomMap: "the A-linear form of TensorProduct.homTensorHomMap"
  TensorProduct.AlgebraTensorModule.rid: "the A-linear form of TensorProduct.rid"
  TensorProduct.AlgebraTensorModule.assoc: "the form of TensorProduct.assoc over two rings"
  TensorProduct.AlgebraTensorModule.leftComm: "a composite of TensorProduct.AlgebraTensorModule.assoc and TensorProduct.comm"
  TensorProduct.AlgebraTensorModule.rightComm: "the form of TensorProduct.rightComm over two rings"
  TensorProduct.AlgebraTensorModule.tensorTensorTensorComm: "a composite of AlgebraTensorModule.assoc and AlgebraTensorModule.rightComm"
  IsTensorProduct: "the general predicate behind IsBaseChange"
  Algebra.IsPushout: "the form of IsBaseChange for a square of commutative rings"
families: []
requires: [V08.C01, V07.C01, V06.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Tensor products over a tower of rings

### Overview

Section 4 made $S \otimes_R M$ an $S$-module. The same idea works for each module $M$ over an $R$-algebra $A$: the tensor product $M \otimes_R N$ with an $R$-module $N$ is an $A$-module, with $a \cdot (m \otimes n) = (a m) \otimes n$. The universal property over a tower of rings makes many maps of Sections 1 and 2 $A$-linear: the maps $f \otimes g$, the unit isomorphism and the associativity isomorphism. Associativity over two rings proves that base change in two steps is base change in one step. The section then gives two predicates that recognize a tensor product without its construction: a bilinear map that is a tensor product, and a square of commutative rings that is a pushout. The section uses Sections 1, 2 and 4 of this chapter.

### Definitions

In this section, $R$ is a commutative ring and $A$ is an $R$-algebra. The ring $A$ need not be commutative. An $A$-module $M$ is an $R$-module by $r m = (r \cdot 1) m$, a scalar tower $R \to A \to M$. The letters $M$ and $P$ are $A$-modules with this $R$-action, and $N$ and $Q$ are $R$-modules. An unmarked tensor product is over $R$.

**Definition ($A$-module structure on $M \otimes N$).** For $a \in A$, the map $\mu_a : M \to M$, $m \mapsto a m$, is $R$-linear, since $r \cdot 1$ is central in $A$. The module $M \otimes N$ is an $A$-module with $a \cdot x = (\mu_a \otimes \mathrm{id}_N)(x)$, so $a \cdot (m \otimes n) = (a m) \otimes n$. The module rules follow from $\mu_{a b} = \mu_a \circ \mu_b$ and from functoriality in Section 2.

**Definition (Pure tensors as an $A$-linear map).** The map $\iota : M \to \operatorname{Hom}_R(N, M \otimes N)$, $\iota(m)(n) = m \otimes n$, is $A$-linear, by the formula for the action. The theorem below sends it to the identity of $M \otimes N$.

The module $\operatorname{Hom}_R(N, P)$ is an $A$-module with $(a h)(n) = a h(n)$. So an $A$-linear map $f : M \to \operatorname{Hom}_R(N, P)$ is $A$-linear in $m$ and $R$-linear in $n$.

**Definition (Tensor product of maps over a tower).** Let $f : M \to P$ be $A$-linear and $g : N \to Q$ be $R$-linear. The map $f \otimes g : M \otimes N \to P \otimes Q$ of Section 2 is $A$-linear, by the theorem below applied to $m \mapsto (n \mapsto f(m) \otimes g(n))$. For isomorphisms, the inverse is $f^{-1} \otimes g^{-1}$.

**Definition (The bilinear map $(f, g) \mapsto f \otimes g$).** Let an $R$-algebra $B$ act on $P$, with an action that commutes with the action of $A$. Then $\operatorname{Hom}_A(M, P)$ is a $B$-module, and the map $(f, g) \mapsto f \otimes g$ is $B$-linear in $f$ and $R$-linear in $g$. By the theorem below, it gives a $B$-linear map
$$\operatorname{Hom}_A(M, P) \otimes \operatorname{Hom}_R(N, Q) \to \operatorname{Hom}_A(M \otimes N, P \otimes Q), \quad f \otimes g \mapsto f \otimes g.$$

**Definition (Tensor product, abstract form).** Let $M_1$, $M_2$ and $L$ be $R$-modules. An $R$-bilinear map $\beta : M_1 \times M_2 \to L$ is a tensor product if the induced linear map $M_1 \otimes M_2 \to L$, $m_1 \otimes m_2 \mapsto \beta(m_1, m_2)$, is bijective. This names $L$ as the tensor product without the construction of Section 1.

::: mathlib
`IsTensorProduct` · `Mathlib.RingTheory.IsTensorProduct`

For `f : M₁ →ₗ[R] M₂ →ₗ[R] M`, the proposition `IsTensorProduct f` is `Function.Bijective (TensorProduct.lift f)`. The predicate `IsBaseChange` of Section 4 is defined through it.

<?decl IsTensorProduct?>
:::

**Definition (Pushout square of commutative rings).** Let $R$, $S$, $R'$ and $S'$ be commutative rings with ring maps $R \to S$, $R \to R'$, $S \to S'$ and $R' \to S'$, such that the two composites $R \to S'$ are equal. The square is a pushout if $R' \to S'$ is a base change of $R'$ to $S$ in the sense of Section 4, that is, if the $S$-linear map $S \otimes R' \to S'$, $s \otimes r' \mapsto s r'$, is bijective. This lets a statement treat a ring such as $S[x]$ as $S \otimes R[x]$.

::: mathlib
`Algebra.IsPushout` · `Mathlib.RingTheory.IsTensorProduct`

The class `Algebra.IsPushout R S R' S'` has one field `out : IsBaseChange S (IsScalarTower.toAlgHom R R' S').toLinearMap`. The instances `IsScalarTower R R' S'` and `IsScalarTower R S S'` make the square commute.

<?decl Algebra.IsPushout?>
:::

### Theorems and proofs

**Theorem (Universal property over a tower).** Let $f : M \to \operatorname{Hom}_R(N, P)$ be $A$-linear. There is a unique $A$-linear map $\tilde f : M \otimes N \to P$ with $\tilde f(m \otimes n) = f(m)(n)$. The map $f \mapsto \tilde f$ is a bijection from $\operatorname{Hom}_A(M, \operatorname{Hom}_R(N, P))$ to $\operatorname{Hom}_A(M \otimes N, P)$. Its inverse sends $g$ to the map $m \mapsto (n \mapsto g(m \otimes n))$.

*Proof.* Step 1. The map $(m, n) \mapsto f(m)(n)$ is $R$-bilinear. It is $R$-linear in $n$ since $f(m)$ is $R$-linear. It is $R$-linear in $m$ since $f(r m) = f((r \cdot 1) m) = (r \cdot 1) f(m) = r f(m)$. By the universal property of Section 1, there is a unique $R$-linear map $\tilde f$ with $\tilde f(m \otimes n) = f(m)(n)$.

Step 2. The map $\tilde f$ is $A$-linear. Fix $a \in A$. The maps $x \mapsto \tilde f(a x)$ and $x \mapsto a \tilde f(x)$ are $R$-linear maps $M \otimes N \to P$, since the action of $a$ is $R$-linear on both modules. On a pure tensor, $\tilde f(a (m \otimes n)) = \tilde f((a m) \otimes n) = f(a m)(n) = (a f(m))(n) = a \tilde f(m \otimes n)$. Pure tensors span $M \otimes N$, so $\tilde f(a x) = a \tilde f(x)$ for each $x$.

Step 3. Uniqueness. An $A$-linear map with the same values on pure tensors is also $R$-linear. So it is equal to $\tilde f$ by the uniqueness in Step 1.

Step 4. The inverse. For an $A$-linear $g : M \otimes N \to P$, let $c(g)(m)(n) = g(m \otimes n)$. This is $R$-linear in $n$. It is $A$-linear in $m$, since $g((a m) \otimes n) = g(a (m \otimes n)) = a g(m \otimes n)$. So $c(g)$ is in $\operatorname{Hom}_A(M, \operatorname{Hom}_R(N, P))$. The formula of Step 1 gives $c(\tilde f) = f$. Let $h = c(g)$. The maps $\tilde h$ and $g$ agree on pure tensors, so they are equal by Step 3. So $f \mapsto \tilde f$ and $c$ are inverse bijections. $\square$

::: mathlib
`TensorProduct.AlgebraTensorModule.lift` · `Mathlib.LinearAlgebra.TensorProduct.Tower`

For `f : M →ₗ[A] N →ₗ[R] P`, the map `lift f : M ⊗[R] N →ₗ[A] P`, with `TensorProduct.AlgebraTensorModule.lift_tmul` for the value on pure tensors. The hypotheses are `Algebra R A`, `IsScalarTower R A M` and `IsScalarTower R A P`. The inverse is `TensorProduct.AlgebraTensorModule.curry`, and `TensorProduct.AlgebraTensorModule.ext` is the uniqueness of Step 3.

<?decl TensorProduct.AlgebraTensorModule.lift?>
:::

**Corollary (The bijection is linear).** Let $B$ be an $R$-algebra that acts on $P$, with an action that commutes with the action of $A$. Then both sets of the theorem are $B$-modules, and $f \mapsto \tilde f$ is a $B$-linear isomorphism.

*Proof.* For $b \in B$, let $g = b f$. The maps $\tilde g$ and $b \tilde f$ are $A$-linear and both send $m \otimes n$ to $b f(m)(n)$. So they are equal by uniqueness. $\square$

**Proposition (Unit over a tower).** The map $M \otimes R \to M$, $m \otimes r \mapsto r m$, is an $A$-linear isomorphism, with the inverse $m \mapsto m \otimes 1$.

*Proof.* The map is the unit isomorphism of Section 2, so it is an $R$-linear bijection. It is $A$-linear by the theorem, since $(m, r) \mapsto r m$ is $A$-linear in $m$. $\square$

**Theorem (Associativity over a tower).** Let $A$ be commutative, and let $B$ be an $A$-algebra. Let $M$ be a $B$-module. Let $P$ be an $A$-module and $Q$ an $R$-module. There is a $B$-linear isomorphism
$$(M \otimes_A P) \otimes_R Q \cong M \otimes_A (P \otimes_R Q), \quad (m \otimes p) \otimes q \mapsto m \otimes (p \otimes q).$$

*Proof.* For $q \in Q$, the map $\iota_q : P \to P \otimes_R Q$, $p \mapsto p \otimes q$, is $A$-linear. The map $x \mapsto (\mathrm{id}_M \otimes \iota_q)(x)$ is $B$-linear in $x \in M \otimes_A P$ and $R$-linear in $q$. The theorem over the tower $R \to B$ gives a $B$-linear $\varphi$ with $\varphi((m \otimes p) \otimes q) = m \otimes (p \otimes q)$. In the other direction, fix $m \in M$. The map $(p, q) \mapsto (m \otimes p) \otimes q$ is $A$-linear in $p$, since $(m \otimes a p) \otimes q = a ((m \otimes p) \otimes q)$. The theorem over $R \to A$ gives an $A$-linear map $\psi_m$ on $P \otimes_R Q$. The map $m \mapsto \psi_m$ is $B$-linear, so the theorem over $A \to B$ gives $\psi$ with $\psi(m \otimes (p \otimes q)) = (m \otimes p) \otimes q$. The composites $\psi \circ \varphi$ and $\varphi \circ \psi$ fix spanning sets, so they are the identities. $\square$

::: mathlib
`TensorProduct.AlgebraTensorModule.assoc` · `Mathlib.LinearAlgebra.TensorProduct.Tower`

The `B`-linear equivalence `(M ⊗[A] P) ⊗[R] Q ≃ₗ[B] M ⊗[A] (P ⊗[R] Q)`, with `TensorProduct.AlgebraTensorModule.assoc_tmul` for the value on pure tensors. For `A = B = R` it is `TensorProduct.assoc` by `TensorProduct.AlgebraTensorModule.assoc_eq`.

<?decl TensorProduct.AlgebraTensorModule.assoc?>
:::

**Corollary (Base change in two steps).** Let $R \to S \to T$ be commutative rings, and let $N$ be an $R$-module. Then $T \otimes_S (S \otimes_R N) \cong T \otimes_R N$ as $T$-modules, with $t \otimes (s \otimes n) \mapsto (s t) \otimes n$.

*Proof.* Apply the theorem with $A = S$, $B = T$, $M = T$ and $P = S$. It gives $(T \otimes_S S) \otimes_R N \cong T \otimes_S (S \otimes_R N)$. The unit isomorphism over the tower $S \to T$ gives $T \otimes_S S \cong T$, $t \otimes s \mapsto s t$. Tensor it with $\mathrm{id}_N$ and compose. $\square$

**Proposition (Exchange of factors over a tower).** Let $A$ be commutative.

1. For $A$-modules $M$ and $P$ and an $R$-module $Q$, there is an $A$-linear isomorphism $M \otimes_A (P \otimes_R Q) \cong P \otimes_A (M \otimes_R Q)$, with $m \otimes (p \otimes q) \mapsto p \otimes (m \otimes q)$.
2. Let $S$ be a commutative ring, and let $B$ be an algebra over $R$ and over $S$. For a $B$-module $M$ on which $R$ and $S$ act with commuting actions, an $S$-module $P$ and an $R$-module $Q$, there is a $B$-linear isomorphism $(M \otimes_S P) \otimes_R Q \cong (M \otimes_R Q) \otimes_S P$, with $(m \otimes p) \otimes q \mapsto (m \otimes q) \otimes p$.
3. Let $R \to S \to B$ and $R \to A \to B$ be towers of commutative rings over $R$. For a $B$-module $M$, an $S$-module $N$, an $A$-module $P$ and an $R$-module $Q$, there is a $B$-linear isomorphism $(M \otimes_S N) \otimes_A (P \otimes_R Q) \cong (M \otimes_A P) \otimes_S (N \otimes_R Q)$, with $(m \otimes n) \otimes (p \otimes q) \mapsto (m \otimes p) \otimes (n \otimes q)$.

*Proof.* For 1, compose the inverse of the associativity isomorphism, the symmetry $M \otimes_A P \cong P \otimes_A M$ of Section 1 tensored with $\mathrm{id}_Q$, and the associativity isomorphism. For 2, the theorem applied twice gives $B$-linear maps in the two directions with the stated formulas. Their composites fix a spanning set, so they are the identities. For 3, compose the inverse of the associativity isomorphism, the isomorphism of 2 tensored with $\mathrm{id}_Q$, and the associativity isomorphism. $\square$

**Proposition (Tensor products are unique).** The map $(m_1, m_2) \mapsto m_1 \otimes m_2$ is a tensor product. If $\beta : M_1 \times M_2 \to L$ is a tensor product, then $M_1 \otimes M_2 \cong L$ by $m_1 \otimes m_2 \mapsto \beta(m_1, m_2)$. Each bilinear $\gamma : M_1 \times M_2 \to L'$ is then $h \circ \beta$ for a unique linear $h : L \to L'$.

*Proof.* The induced map of the first bilinear map is the identity. For a tensor product $\beta$, the induced map is a linear bijection $e$. Let $\tilde\gamma$ be the induced map of $\gamma$, and let $h = \tilde\gamma \circ e^{-1}$. Then $h(\beta(m_1, m_2)) = \tilde\gamma(m_1 \otimes m_2) = \gamma(m_1, m_2)$. The values $\beta(m_1, m_2)$ span $L$, so $h$ is unique. $\square$

**Proposition (Pushout squares).** Consider a commutative square of commutative rings as in the definition.

1. For two $R$-algebras $S$ and $T$, the square with $S' = S \otimes T$ and the two inclusions of Section 4 is a pushout.
2. The square is a pushout if and only if the square with $S$ and $R'$ exchanged is a pushout.
3. If the square is a pushout, then $S \otimes R' \cong S'$ as $S$-algebras, with $s \otimes r' \mapsto s r'$.
4. If the square is a pushout, then for $R$-algebra maps $f : S \to C$ and $g : R' \to C$ with $f(x) g(y) = g(y) f(x)$ for all $x$ and $y$, there is a unique $R$-algebra map $S' \to C$ that restricts to $f$ and to $g$.

*Proof.* For 1, the map $S \otimes T \to S \otimes T$ of the definition sends $s \otimes t$ to $s (1 \otimes t) = s \otimes t$. So it is the identity. For 3, the bijection $\theta(s \otimes r') = s r'$ sends $1 \otimes 1$ to $1$. Since $S'$ is commutative, $\theta(s s' \otimes r' r'') = \theta(s \otimes r') \theta(s' \otimes r'')$, and $\theta$ is multiplicative by biadditivity. For 2, the symmetry $S \otimes R' \cong R' \otimes S$ of Section 1 turns $s \otimes r' \mapsto s r'$ into $r' \otimes s \mapsto r' s$. So one map is bijective if and only if the other one is. For 4, compose the inverse of the isomorphism of 3 with the algebra map of Section 4 that restricts to $f$ and $g$. It is unique, since the images of $S$ and $R'$ generate $S'$ as a ring. $\square$

### Examples

**Example (A complex-linear map from a real tensor product).** Take $R = \mathbb{R}$, $A = M = P = \mathbb{C}$ and $N = \mathbb{R}^2$. Let $h : \mathbb{R}^2 \to \mathbb{C}$, $h(a, b) = a + b i$, a real-linear bijection. The map $f(z)(v) = z h(v)$ is complex-linear in $z$ and real-linear in $v$. The theorem gives a complex-linear $\tilde f : \mathbb{C} \otimes \mathbb{R}^2 \to \mathbb{C}$, $\tilde f(z \otimes v) = z h(v)$. By Section 3, $\mathbb{C} \otimes \mathbb{R}^2$ has the complex basis $1 \otimes e_1$, $1 \otimes e_2$. The map $\tilde f$ sends $z_1 (1 \otimes e_1) + z_2 (1 \otimes e_2)$ to $z_1 + i z_2$. Its kernel is the complex line spanned by $i \otimes e_1 - 1 \otimes e_2$. So $h$ is bijective, but $\tilde f$ is not injective.

**Example (The pure tensors map for $\mathbb{C} \otimes \mathbb{R}^n$).** Take $A = M = \mathbb{C}$, $N = \mathbb{R}^n$ and $P = \mathbb{C}^n$. Let $f(z)(v) = z v$, where $v$ is a real vector seen in $\mathbb{C}^n$. The theorem gives a complex-linear $\tilde f : \mathbb{C} \otimes \mathbb{R}^n \to \mathbb{C}^n$ with $\tilde f(z \otimes v) = z v$. It sends the complex basis $1 \otimes e_k$ to the standard basis $e_k$ of $\mathbb{C}^n$. So $\tilde f$ is an isomorphism of complex vector spaces.

**Example (Polynomial rings form a pushout).** Let $S$ be a commutative $R$-algebra, and take the square $R \to S$, $R \to R[x]$, $S \to S[x]$, $R[x] \to S[x]$. The map $S \otimes R[x] \to S[x]$ sends $s \otimes x^k$ to $s x^k$. The ring $R[x]$ is free with basis $x^k$, so by Section 3 the elements $1 \otimes x^k$ are an $S$-basis of $S \otimes R[x]$. They map to the $S$-basis $x^k$ of $S[x]$. So the map is bijective, and the square is a pushout. By part 3 of the proposition, it is an isomorphism of $S$-algebras.

**Counterexample (A commutative square that is not a pushout).** Take $R = \mathbb{Z}$, $S = \mathbb{Z}[x]$, $R' = \mathbb{Z}[y]$ and $S' = \mathbb{Z}[x]$, with $x \mapsto x$ and $y \mapsto x$. The map $\mathbb{Z}[x] \otimes \mathbb{Z}[y] \to \mathbb{Z}[x]$ sends $x \otimes 1 - 1 \otimes y$ to $x - x = 0$. By Section 3, $\mathbb{Z}[x] \otimes \mathbb{Z}[y]$ is free with basis $x^i \otimes y^j$, so $x \otimes 1 - 1 \otimes y \neq 0$. The map is not injective, and the square is not a pushout.

### The library around it

Mathlib calls the maps of this section heterobasic: they are linear over $A$ in one factor and over $R$ in the other. For `A = R`, lemmas such as `TensorProduct.AlgebraTensorModule.mk_eq` and `TensorProduct.AlgebraTensorModule.leftComm_eq` identify them with the maps of Sections 1 and 2.

- `TensorProduct.AlgebraTensorModule.curry`: the inverse of `lift`, from `M ⊗[R] N →ₗ[A] P` to `M →ₗ[A] N →ₗ[R] P`.
- `TensorProduct.AlgebraTensorModule.uncurry`: `lift` as a `B`-linear map, for `[Module B P] [SMulCommClass A B P]`.
- `TensorProduct.AlgebraTensorModule.lcurry`: `curry` as a `B`-linear map.
- `TensorProduct.AlgebraTensorModule.lift.equiv`: the `B`-linear equivalence of the corollary.
- `TensorProduct.AlgebraTensorModule.mk`: the map `M →ₗ[A] N →ₗ[R] M ⊗[R] N` of pure tensors.
- `TensorProduct.AlgebraTensorModule.map`: for `f : M →ₗ[A] P` and `g : N →ₗ[R] Q`, the map `M ⊗[R] N →ₗ[A] P ⊗[R] Q`.
- `TensorProduct.AlgebraTensorModule.congr`: the same for `f : M ≃ₗ[A] P` and `g : N ≃ₗ[R] Q`.
- `TensorProduct.AlgebraTensorModule.mapBilinear`: the map `(f, g) ↦ map f g`, `B`-linear in `f` and `R`-linear in `g`.
- `TensorProduct.AlgebraTensorModule.homTensorHomMap`: the `B`-linear map `(M →ₗ[A] P) ⊗[R] (N →ₗ[R] Q) →ₗ[B] M ⊗[R] N →ₗ[A] P ⊗[R] Q`.
- `TensorProduct.AlgebraTensorModule.rid`: the equivalence `M ⊗[R] R ≃ₗ[A] M`.
- `TensorProduct.AlgebraTensorModule.leftComm`: part 1 of the exchange proposition.
- `TensorProduct.AlgebraTensorModule.rightComm`: part 2, `(M ⊗[S] P) ⊗[R] Q ≃ₗ[B] (M ⊗[R] Q) ⊗[S] P`.
- `TensorProduct.AlgebraTensorModule.tensorTensorTensorComm`: part 3.

The corollary on base change in two steps is `TensorProduct.AlgebraTensorModule.cancelBaseChange` of Section 4. For the abstract forms, `TensorProduct.isTensorProduct` says that `TensorProduct.mk R M N` is a tensor product, and `IsTensorProduct.equiv` and `IsTensorProduct.lift` are the maps of the proposition. For pushouts, `TensorProduct.isPushout` is part 1, `Algebra.IsPushout.symm` is part 2, `Algebra.IsPushout.equiv` is the isomorphism `S ⊗[R] R' ≃ₐ[S] S'` of part 3, and `Algebra.pushoutDesc` is the map of part 4.

### Exercises

1. (A) Let $A$ be an $R$-algebra and $M$ an $A$-module. Show that $(a b) \cdot x = a \cdot (b \cdot x)$ on $M \otimes N$. Hint: $\mu_{a b} = \mu_a \circ \mu_b$.
2. (A) Use the unit proposition to show that $\mathbb{C}^n \otimes_{\mathbb{R}} \mathbb{R} \cong \mathbb{C}^n$ as complex vector spaces. Give the image of $(1, i) \otimes 3$ for $n = 2$.
3. (B) Prove part 2 of the exchange proposition in full: write the two maps with the theorem, and check that they are inverse on pure tensors.
4. (B) Let $I$ be an ideal of $R$ and $S$ a commutative $R$-algebra. Show that the square $R \to S$, $R \to R/I$, $S \to S/IS$, $R/I \to S/IS$ is a pushout. Hint: $S \otimes R/I \cong S/IS$ by Section 2.
5. (B) Assume that a square is a pushout and that $R'$ is free over $R$ with basis $(b_i)$. Show that $S'$ is free over $S$ with basis the images of the $b_i$. Hint: part 3 and Section 4.
6. (B) Let $\beta : M_1 \times M_2 \to L$ and $\gamma : M_1 \times M_2 \to L'$ be tensor products. Show that there is a unique linear isomorphism $h : L \to L'$ with $h \circ \beta = \gamma$.
7. (C) Show that pushout squares compose: if the square $R \to S$, $R \to R'$, $S \to S'$, $R' \to S'$ and the square $S \to T$, $S \to S'$, $T \to T'$, $S' \to T'$ are pushouts, then the square $R \to T$, $R \to R'$, $T \to T'$, $R' \to T'$ is a pushout. Hint: the corollary on base change in two steps.

### Notes and history

The name pushout comes from category theory. In the category of commutative rings, $S \otimes_R R'$ with its two inclusions is the pushout of $R \to S$ and $R \to R'$, and part 4 of the proposition is its universal property.

### Reference

<?reference?>
