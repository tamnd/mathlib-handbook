---
title: Functoriality and exactness
kind: theory
modules:
  - Mathlib.LinearAlgebra.TensorProduct.Map
  - Mathlib.LinearAlgebra.TensorProduct.Associator
  - Mathlib.LinearAlgebra.TensorProduct.RightExactness
  - Mathlib.LinearAlgebra.TensorProduct.Quotient
  - Mathlib.LinearAlgebra.TensorProduct.Prod
  - Mathlib.LinearAlgebra.TensorProduct.Pi
  - Mathlib.LinearAlgebra.DirectSum.TensorProduct
  - Mathlib.RingTheory.TensorProduct.DirectLimitFG
explains:
  E3: [TensorProduct.map, rTensor_exact, TensorProduct.quotTensorEquivQuotSMul, TensorProduct.assoc]
  E2: [TensorProduct.map_tmul, TensorProduct.map_comp, LinearMap.lTensor, LinearMap.rTensor, TensorProduct.congr, TensorProduct.lid, TensorProduct.rid, TensorProduct.prodRight, TensorProduct.piRight, TensorProduct.directSum, lTensor_exact, LinearMap.rTensor_surjective, TensorProduct.tensorQuotEquivQuotSMul, TensorProduct.mapIncl, TensorProduct.quotientTensorEquiv, TensorProduct.tensorQuotientEquiv, TensorProduct.quotientTensorQuotientEquiv, DirectedSystem.rTensor, DirectedSystem.lTensor, Submodule.FG.directedSystem, Submodule.FG.directLimit, Submodule.FG.rTensor.directLimit, Submodule.FG.lTensor.directLimit]
  E1: auto
lower:
  TensorProduct.lid: "the unit isomorphism, proved in the theorem of TensorProduct.assoc"
  TensorProduct.tensorQuotEquivQuotSMul: "the form of TensorProduct.quotTensorEquivQuotSMul with the quotient ring as the right factor"
  TensorProduct.mapIncl: "the case of TensorProduct.map for two inclusions of submodules"
  TensorProduct.quotientTensorEquiv: "a consequence of rTensor_exact for the exact sequence of a submodule and its quotient"
  TensorProduct.tensorQuotientEquiv: "the form of TensorProduct.quotientTensorEquiv for the right factor"
  TensorProduct.quotientTensorQuotientEquiv: "the combination of TensorProduct.quotientTensorEquiv and TensorProduct.tensorQuotientEquiv"
  DirectedSystem.rTensor: "the functoriality of LinearMap.rTensor on a directed system, a step of Submodule.FG.rTensor.directLimit"
  DirectedSystem.lTensor: "the form of DirectedSystem.rTensor with the module on the left"
  Submodule.FG.directedSystem: "the index system of Submodule.FG.directLimit"
  Submodule.FG.directLimit: "a step of Submodule.FG.rTensor.directLimit"
  Submodule.FG.rTensor.directLimit: "the case of TensorProduct.directLimitLeft for the system of finitely generated submodules"
  Submodule.FG.lTensor.directLimit: "the form of Submodule.FG.rTensor.directLimit for the right factor"
families: []
requires: [V08.C01, V07.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Functoriality and exactness

### Overview

This section uses Section 1 of this chapter. A pair of linear maps $f : M \to M'$ and $g : N \to N'$ gives a linear map $f \otimes g$. The tensor product is associative and has $R$ as a unit, up to canonical isomorphisms, and it commutes with direct sums. The main theorem says that the tensor product is right exact: it keeps the exactness of $M' \to M \to M'' \to 0$. From this follows $(R / I) \otimes_R M \cong M / I M$. The tensor product is not left exact. The section ends with the quotients of the two factors and with the description of $M \otimes N$ as a direct limit of tensor products of finitely generated submodules.

### Definitions

Fix a commutative ring $R$. All tensor products are over $R$.

**Definition (Tensor product of maps).** Let $f : M \to M'$ and $g : N \to N'$ be linear. The map $(m, n) \mapsto f(m) \otimes g(n)$ is bilinear, so by the universal property there is exactly one linear map
$$f \otimes g : M \otimes N \to M' \otimes N', \qquad (f \otimes g)(m \otimes n) = f(m) \otimes g(n).$$
Write $Q \otimes g$ for $\mathrm{id}_Q \otimes g$ and $f \otimes Q$ for $f \otimes \mathrm{id}_Q$.

**Proposition (Functoriality).** $\mathrm{id}_M \otimes \mathrm{id}_N = \mathrm{id}$, and $(f' \circ f) \otimes (g' \circ g) = (f' \otimes g') \circ (f \otimes g)$. The map $g \mapsto Q \otimes g$ is linear. If $f$ and $g$ are isomorphisms, so is $f \otimes g$.

*Proof.* In each identity both sides are linear and agree on the pure tensors: for example both sides of the second send $m \otimes n$ to $f'(f(m)) \otimes g'(g(n))$. Pure tensors generate (Section 1), so the two sides are equal. For linearity, $Q \otimes (g + h)$ and $Q \otimes g + Q \otimes h$ both send $q \otimes n$ to $q \otimes g(n) + q \otimes h(n)$. If $f$ and $g$ have inverses, then $f^{-1} \otimes g^{-1}$ is an inverse of $f \otimes g$ by the second identity. $\square$

::: mathlib
`TensorProduct.map` · `Mathlib.LinearAlgebra.TensorProduct.Map`

The map `TensorProduct.map f g : M ⊗[R] N →ₗ[R] M' ⊗[R] N'`, with `TensorProduct.map_tmul` for its value on pure tensors and `TensorProduct.map_comp` for the composition. The one-sided forms are `LinearMap.lTensor Q g : Q ⊗ N → Q ⊗ N'` and `LinearMap.rTensor Q f : M ⊗ Q → M' ⊗ Q`; the letter says on which side the module `Q` stands. For linear equivalences it is `TensorProduct.congr`.

<?decl TensorProduct.map?>
:::

**Definition (Tensor product of two inclusions).** Let $p \subseteq P$ and $q \subseteq Q$ be submodules with the inclusions $\iota_p$ and $\iota_q$. The map $\iota_p \otimes \iota_q : p \otimes q \to P \otimes Q$ sends $x \otimes y$ to the same pure tensor, now read in $P \otimes Q$. Its image is the span of the pure tensors $x \otimes y$ with $x \in p$ and $y \in q$. The map need not be injective (see the examples).

::: mathlib
`TensorProduct.mapIncl` · `Mathlib.LinearAlgebra.TensorProduct.Map`

The map `TensorProduct.mapIncl p q : ↥p ⊗[R] ↥q →ₗ[R] P ⊗[R] Q`, an abbreviation for `TensorProduct.map p.subtype q.subtype`. The lemma `TensorProduct.range_mapIncl` says that its range is `Submodule.map₂ (TensorProduct.mk R P Q) p q`, the span of the pure tensors.

<?decl TensorProduct.mapIncl?>
:::

### Theorems and proofs

**Theorem (Associativity and unit).** There are unique linear isomorphisms
$$(M \otimes N) \otimes P \cong M \otimes (N \otimes P), \quad (m \otimes n) \otimes p \mapsto m \otimes (n \otimes p), \qquad R \otimes M \cong M, \quad c \otimes m \mapsto c m.$$

*Proof.* Associativity. For a fixed $p$, the map $(m, n) \mapsto m \otimes (n \otimes p)$ is bilinear, so it gives a linear map $\varphi_p : M \otimes N \to M \otimes (N \otimes P)$. The map $p \mapsto \varphi_p$ is linear, by a check on pure tensors. So $(x, p) \mapsto \varphi_p(x)$ is bilinear and gives a linear $\alpha$ with $\alpha((m \otimes n) \otimes p) = m \otimes (n \otimes p)$. The same construction gives $\alpha'$ in the other direction. The elements $(m \otimes n) \otimes p$ generate $(M \otimes N) \otimes P$: each element is a sum of $x \otimes p$, and each $x$ is a sum of pure tensors, so $x \otimes p$ is a sum of $(m \otimes n) \otimes p$. The map $\alpha' \circ \alpha$ fixes these generators, so it is the identity; in the same way $\alpha \circ \alpha' = \mathrm{id}$. Uniqueness holds because the elements named generate.

Unit. The scalar multiplication $(c, m) \mapsto c m$ is bilinear, so it gives $\lambda : R \otimes M \to M$. Let $\mu(m) = 1 \otimes m$, a linear map. Then $\lambda(\mu(m)) = m$, and $\mu(\lambda(c \otimes m)) = 1 \otimes c m = c \otimes m$. So $\mu \circ \lambda$ fixes the pure tensors and is the identity. $\square$

::: mathlib
`TensorProduct.assoc` · `Mathlib.LinearAlgebra.TensorProduct.Associator`

The linear equivalence `TensorProduct.assoc R M N P : (M ⊗[R] N) ⊗[R] P ≃ₗ[R] M ⊗[R] (N ⊗[R] P)`. The units are `TensorProduct.lid R M : R ⊗[R] M ≃ₗ[R] M` and `TensorProduct.rid R M : M ⊗[R] R ≃ₗ[R] M`. A proof that moves brackets must apply `assoc` explicitly.

<?decl TensorProduct.assoc?>
<?decl TensorProduct.lid?>
:::

**Theorem (Direct sums).** There is an isomorphism $M \otimes (N_1 \oplus N_2) \cong (M \otimes N_1) \oplus (M \otimes N_2)$ with $m \otimes (n_1, n_2) \mapsto (m \otimes n_1, m \otimes n_2)$. In particular $M \otimes R^k \cong M^k$.

*Proof.* Let $\iota_j : N_j \to N_1 \oplus N_2$ and $\pi_j : N_1 \oplus N_2 \to N_j$ be the inclusions and projections, so $\pi_j \iota_k$ is $\mathrm{id}$ for $j = k$ and $0$ otherwise, and $\iota_1 \pi_1 + \iota_2 \pi_2 = \mathrm{id}$. Put $\Phi = (M \otimes \pi_1, M \otimes \pi_2)$ and $\Psi(x_1, x_2) = (M \otimes \iota_1)(x_1) + (M \otimes \iota_2)(x_2)$. By functoriality and the linearity of $g \mapsto M \otimes g$,
$$\Psi \circ \Phi = M \otimes (\iota_1 \pi_1 + \iota_2 \pi_2) = \mathrm{id}, \qquad (M \otimes \pi_j) \circ (M \otimes \iota_k) = M \otimes (\pi_j \iota_k).$$
The second identity gives $\Phi \circ \Psi = \mathrm{id}$. For $R^k$, use induction on $k$ and $M \otimes R \cong M$. $\square$

::: mathlib
`TensorProduct.directSum` · `Mathlib.LinearAlgebra.DirectSum.TensorProduct`

The isomorphism `(⨁ i₁, M₁ i₁) ⊗[R] (⨁ i₂, M₂ i₂) ≃ₗ (⨁ i : ι₁ × ι₂, M₁ i.1 ⊗[R] M₂ i.2)` for direct sums over arbitrary index types. The finite forms are `TensorProduct.prodRight` for a product of two modules and `TensorProduct.piRight` for a finite product `∀ i, M i`.

<?decl TensorProduct.directSum?>
<?decl TensorProduct.prodRight?>
:::

**Theorem (Right exactness).** Let $M' \xrightarrow{f} M \xrightarrow{g} M'' \to 0$ be exact, so $g$ is surjective and $\ker g = \operatorname{im} f$. For each module $Q$ the sequence
$$M' \otimes Q \xrightarrow{f \otimes Q} M \otimes Q \xrightarrow{g \otimes Q} M'' \otimes Q \to 0$$
is exact.

*Proof.* Surjectivity. Each pure tensor $m'' \otimes q$ equals $(g \otimes Q)(m \otimes q)$ for an $m$ with $g(m) = m''$. The image of $g \otimes Q$ is a submodule that contains a generating set, so it is everything.

The composition. $(g \otimes Q) \circ (f \otimes Q) = (g f) \otimes Q = 0$, so $E = \operatorname{im}(f \otimes Q)$ lies in $\ker(g \otimes Q)$.

The kernel. The map $g \otimes Q$ vanishes on $E$, so it induces a linear map $\bar g : (M \otimes Q) / E \to M'' \otimes Q$. It suffices to show that $\bar g$ is injective, and for this an inverse is built. Define $\beta : M'' \times Q \to (M \otimes Q) / E$ by $\beta(m'', q) = [m \otimes q]$, where $m$ is any element with $g(m) = m''$. This does not depend on the choice: if $g(m) = g(m_1)$, then $m - m_1 \in \ker g = \operatorname{im} f$, say $m - m_1 = f(m')$, and $(m - m_1) \otimes q = (f \otimes Q)(m' \otimes q) \in E$. The map $\beta$ is bilinear: if $m_1, m_2$ lift $m_1'', m_2''$, then $m_1 + m_2$ lifts $m_1'' + m_2''$ and $c m_1$ lifts $c m_1''$, and the rules of $\otimes$ give the four identities. Let $\bar\beta : M'' \otimes Q \to (M \otimes Q) / E$ be the induced linear map. For a pure tensor, $\bar\beta(\bar g([m \otimes q])) = \beta(g(m), q) = [m \otimes q]$. The classes $[m \otimes q]$ generate the quotient, so $\bar\beta \circ \bar g = \mathrm{id}$, and $\bar g$ is injective. Hence $\ker(g \otimes Q) = E$. $\square$

By the symmetry $M \otimes Q \cong Q \otimes M$ of Section 1, the same holds with $Q$ on the left.

::: mathlib
`rTensor_exact` · `Mathlib.LinearAlgebra.TensorProduct.RightExactness`

The statement `Function.Exact (rTensor Q f) (rTensor Q g)` from the hypotheses `Function.Exact f g` and `Function.Surjective g`, over a commutative ring. The left form is `lTensor_exact`, and the surjectivity is `LinearMap.rTensor_surjective`. The Mathlib proof builds the inverse as above.

<?decl rTensor_exact?>
<?decl lTensor_exact?>
:::

**Corollary (Quotients of the ring).** For an ideal $I$ of $R$ and a module $M$, there is an isomorphism $(R / I) \otimes M \cong M / I M$ with $\bar c \otimes m \mapsto [c m]$.

*Proof.* The sequence $I \to R \to R / I \to 0$ is exact. Tensor it with $M$ on the right and use $R \otimes M \cong M$, $c \otimes m \mapsto c m$:
$$I \otimes M \to M \to (R / I) \otimes M \to 0.$$
The image of $I \otimes M$ in $M$ is spanned by the elements $a m$ with $a \in I$, so it is $I M$. By right exactness, $(R / I) \otimes M$ is the cokernel $M / I M$. $\square$

::: mathlib
`TensorProduct.quotTensorEquivQuotSMul` · `Mathlib.LinearAlgebra.TensorProduct.Quotient`

The equivalence `((R ⧸ I) ⊗[R] M) ≃ₗ[R] M ⧸ (I • ⊤)`, where `I • ⊤` is the submodule $I M$. The version with $R / I$ on the right is `TensorProduct.tensorQuotEquivQuotSMul`.

<?decl TensorProduct.quotTensorEquivQuotSMul?>
:::

**Corollary.** For an ideal $I$ of $R$ and a module $M$, there is an isomorphism $M \otimes (R / I) \cong M / I M$ with $m \otimes \bar c \mapsto [c m]$.

*Proof.* Compose the symmetry $M \otimes (R / I) \cong (R / I) \otimes M$ of Section 1 with the corollary above. The composite sends $m \otimes \bar c$ to $[c m]$. $\square$

This is `TensorProduct.tensorQuotEquivQuotSMul`.

**Theorem (Quotients of the factors).** Let $R$ be a commutative ring, and let $m \subseteq M$ and $n \subseteq N$ be submodules. Write $E_m$ for the image of $m \otimes N$ in $M \otimes N$ and $E_n$ for the image of $M \otimes n$. Then there are isomorphisms
$$(M / m) \otimes N \cong (M \otimes N) / E_m, \qquad M \otimes (N / n) \cong (M \otimes N) / E_n, \qquad (M / m) \otimes (N / n) \cong (M \otimes N) / (E_m + E_n),$$
and each sends a tensor of classes $[x] \otimes [y]$ to the class $[x \otimes y]$.

*Proof.* The sequence $m \to M \to M / m \to 0$ is exact. By right exactness, $M \otimes N \to (M / m) \otimes N$ is surjective with the kernel $E_m$. The first isomorphism theorem gives the first isomorphism. The second follows in the same way from the form of right exactness with the module on the left. For the third, apply the second isomorphism to $M / m$ in place of $M$: the module $(M / m) \otimes (N / n)$ is the quotient of $(M / m) \otimes N$ by the image of $(M / m) \otimes n$. Under the first isomorphism this image is $(E_m + E_n) / E_m$, because $[x] \otimes y$ with $y \in n$ corresponds to the class of $x \otimes y \in E_n$. The third isomorphism theorem gives the result. $\square$

::: mathlib
`TensorProduct.quotientTensorQuotientEquiv` · `Mathlib.LinearAlgebra.TensorProduct.Quotient`

The three maps are `TensorProduct.quotientTensorEquiv`, `TensorProduct.tensorQuotientEquiv` and `TensorProduct.quotientTensorQuotientEquiv`. Mathlib writes $E_m$ as the range of `TensorProduct.map m.subtype LinearMap.id`. The quotients need a `CommRing` and `AddCommGroup`s.

<?decl TensorProduct.quotientTensorQuotientEquiv?>
<?decl TensorProduct.quotientTensorEquiv?>
<?decl TensorProduct.tensorQuotientEquiv?>
:::

A directed system of modules is a family $(F_i)_{i \in I}$ over a preorder with maps $f_{i j} : F_i \to F_j$ for $i \le j$, such that $f_{i i} = \mathrm{id}$ and $f_{j k} \circ f_{i j} = f_{i k}$.

**Lemma (Tensoring a directed system).** If $(F_i, f_{i j})$ is a directed system, then so are $(F_i \otimes N, f_{i j} \otimes N)$ and $(N \otimes F_i, N \otimes f_{i j})$.

*Proof.* By functoriality, $f_{i i} \otimes N = \mathrm{id} \otimes N = \mathrm{id}$ and $(f_{j k} \otimes N) \circ (f_{i j} \otimes N) = (f_{j k} \circ f_{i j}) \otimes N = f_{i k} \otimes N$. The other side is the same. $\square$

**Proposition (A module is the limit of its finitely generated submodules).** The finitely generated submodules $P$ of $M$, ordered by inclusion and with the inclusion maps, form a directed system, and the maps $P \to M$ induce an isomorphism $\varinjlim P \cong M$.

*Proof.* Inclusions compose. The index set is directed, since $P + P'$ is finitely generated. The inclusions are compatible, so they induce a map $\varphi : \varinjlim P \to M$. It is surjective, since $x$ is the image of $x \in R x$. Over a directed index set, each element of the limit is the image of one element $u$ of one $P$. If $\varphi$ sends it to $0$, then $u = 0$ in $P$, because $P \to M$ is injective. So $\varphi$ is injective. $\square$

**Proposition (A tensor product is a limit of finitely generated pieces).** For modules $M$ and $N$,
$$\varinjlim_{P} \, (P \otimes N) \cong M \otimes N \quad \text{and} \quad \varinjlim_{Q} \, (M \otimes Q) \cong M \otimes N,$$
where $P$ runs over the finitely generated submodules of $M$ and $Q$ over those of $N$. The class of $u \in P \otimes N$ goes to the image of $u$ under $P \otimes N \to M \otimes N$.

*Proof idea.* The tensor product commutes with direct limits, by the theorem on direct limits of Section 5 of this chapter. Apply it to the system of the proposition above, and then apply $- \otimes N$ to the isomorphism $\varinjlim P \cong M$. The other side is the same with $M \otimes -$. $\square$

::: mathlib
`Submodule.FG.rTensor.directLimit` · `Mathlib.RingTheory.TensorProduct.DirectLimitFG`

The lemma is `DirectedSystem.rTensor` and `DirectedSystem.lTensor`. The system of finitely generated submodules is the instance `Submodule.FG.directedSystem`, indexed by the subtype `{P : Submodule R M // P.FG}`, and `Submodule.FG.directLimit` is the isomorphism with $M$. The isomorphisms of the last proposition are `Submodule.FG.rTensor.directLimit` and `Submodule.FG.lTensor.directLimit`, with `Submodule.FG.rTensor.directLimit_apply` for the value on a class.

<?decl Submodule.FG.rTensor.directLimit?>
<?decl Submodule.FG.lTensor.directLimit?>
<?decl Submodule.FG.directLimit?>
<?decl DirectedSystem.rTensor?>
:::

### Examples

**Example ($\mathbb{Z}/m \otimes \mathbb{Z}/n$ again).** Take $R = \mathbb{Z}$, $I = m \mathbb{Z}$ and $M = \mathbb{Z}/n$. Then $I M = m (\mathbb{Z}/n)$ is the subgroup generated by $\bar m$, which is the subgroup generated by $\bar d$ for $d = \gcd(m, n)$, since $d = u m + v n$. So $\mathbb{Z}/m \otimes \mathbb{Z}/n \cong (\mathbb{Z}/n) / (d \mathbb{Z}/n \mathbb{Z}) \cong \mathbb{Z}/d$. For $m = 6$, $n = 4$: the multiples of $6$ in $\mathbb{Z}/4$ are $\{0, 2\}$, and the quotient is $\mathbb{Z}/2$.

**Example (A presentation).** Let $M$ be the cokernel of the map $\mathbb{Z}^2 \to \mathbb{Z}^2$ with the matrix $A = \begin{pmatrix} 2 & 0 \\ 0 & 3 \end{pmatrix}$, so $M \cong \mathbb{Z}/2 \oplus \mathbb{Z}/3$. Tensor with $\mathbb{Z}/3$. By right exactness and $\mathbb{Z}^2 \otimes \mathbb{Z}/3 \cong (\mathbb{Z}/3)^2$, the module $M \otimes \mathbb{Z}/3$ is the cokernel of $A$ read modulo $3$, that is $\operatorname{diag}(2, 0)$ on $(\mathbb{Z}/3)^2$. Since $2$ is a unit modulo $3$, only the second coordinate survives. So $M \otimes \mathbb{Z}/3 \cong \mathbb{Z}/3$.

**Counterexample (The tensor product is not left exact).** The map $f : \mathbb{Z} \to \mathbb{Z}$, $x \mapsto 2 x$, is injective. Tensor with $\mathbb{Z}/2$ and identify $\mathbb{Z} \otimes \mathbb{Z}/2 \cong \mathbb{Z}/2$ by the unit isomorphism. The map $f \otimes \mathbb{Z}/2$ becomes $\bar a \mapsto 2 \bar a = 0$ on $\mathbb{Z}/2$. It is zero, so it is not injective.

**Counterexample (A tensor product of submodules is not a submodule).** Take $R = \mathbb{Z}$, $p = 2 \mathbb{Z} \subseteq \mathbb{Z}$ and $q = \mathbb{Z}/2 \subseteq \mathbb{Z}/2$. The map $\mathbb{Z} \to 2 \mathbb{Z}$, $x \mapsto 2 x$, is an isomorphism, so $p \otimes q \cong \mathbb{Z} \otimes \mathbb{Z}/2 \cong \mathbb{Z}/2$, and the generator $2 \otimes \bar 1$ is not zero in $p \otimes q$. In $\mathbb{Z} \otimes \mathbb{Z}/2$, the same pure tensor is $2 \otimes \bar 1 = 1 \otimes \bar 2 = 0$. So the tensor product of the two inclusions is the zero map on a nonzero module.

**Example (The middle swap).** Associativity and symmetry together give an isomorphism
$$\sigma : (M \otimes N) \otimes (P \otimes Q) \to (M \otimes P) \otimes (N \otimes Q), \qquad (m \otimes n) \otimes (p \otimes q) \mapsto (m \otimes p) \otimes (n \otimes q).$$
Build it in five steps. The associator gives $m \otimes (n \otimes (p \otimes q))$. The map $M \otimes \alpha^{-1}$ gives $m \otimes ((n \otimes p) \otimes q)$. The map $M \otimes (\tau \otimes Q)$, with the symmetry $\tau(n \otimes p) = p \otimes n$, gives $m \otimes ((p \otimes n) \otimes q)$. The map $M \otimes \alpha$ gives $m \otimes (p \otimes (n \otimes q))$, and $\alpha^{-1}$ gives $(m \otimes p) \otimes (n \otimes q)$. Each step is an isomorphism, so $\sigma$ is one. For $M = N = P = Q = R^2$, the map $\sigma$ permutes the $16$ basis vectors: $(e_1 \otimes e_2) \otimes (e_1 \otimes e_2)$ goes to $(e_1 \otimes e_1) \otimes (e_2 \otimes e_2)$. Chapter 9 uses $\sigma$ to define the comultiplication of a tensor product of coalgebras.

### The library around it

A module $Q$ for which $Q \otimes -$ keeps all injective maps is flat, the class `Module.Flat` of `Mathlib.RingTheory.Flat.Basic`. Free modules are flat, and $\mathbb{Z}/2$ is not flat over $\mathbb{Z}$ by the counterexample.

The middle swap of the example is `TensorProduct.tensorTensorTensorComm`.

### Exercises

1. (A) Show that $(f \otimes g) = (f \otimes N') \circ (M \otimes g)$. Hint: functoriality.
2. (A) Compute $\mathbb{Z}/12 \otimes \mathbb{Z}/18$ with the corollary on quotients. Hint: $\gcd(12, 18) = 6$.
3. (A) Show that $R^m \otimes R^n \cong R^{m n}$. Hint: the theorem on direct sums, twice.
4. (B) Show that $(R / I) \otimes (R / J) \cong R / (I + J)$. Hint: apply the corollary to $M = R / J$; then $I M = (I + J) / J$.
5. (B) Let $M = \mathbb{Z}^2 / \operatorname{im}(A)$ for $A = \begin{pmatrix} 4 & 2 \\ 0 & 6 \end{pmatrix}$. Compute $M \otimes \mathbb{Z}/2$. Hint: $A$ modulo $2$ is $0$.
6. (B) Show that $\mathbb{Q} \otimes_{\mathbb{Z}} -$ keeps the injectivity of $x \mapsto 2 x$ on $\mathbb{Z}$. Hint: $\mathbb{Q} \otimes \mathbb{Z} \cong \mathbb{Q}$, and $2$ is invertible in $\mathbb{Q}$.
7. (C) Show that $M \otimes \bigoplus_{i} N_i \cong \bigoplus_i (M \otimes N_i)$ for an arbitrary family. Hint: build the inverse from the inclusions of the summands.
8. (A) Let $\alpha$ be the associator. Show that the two isomorphisms $((M \otimes N) \otimes P) \otimes Q \to M \otimes (N \otimes (P \otimes Q))$ given by $\alpha \circ \alpha$ and by $(M \otimes \alpha) \circ \alpha \circ (\alpha \otimes Q)$ are equal. Hint: pure tensors.
9. (B) Compute $\mathbb{Z}/4 \otimes \mathbb{Z}/6$ with the theorem on quotients of the factors. Hint: $E_m + E_n$ is $4 \mathbb{Z} + 6 \mathbb{Z}$ in $\mathbb{Z} \otimes \mathbb{Z} \cong \mathbb{Z}$.

### Notes and history

Right exactness and the failure of left exactness are the starting point of homological algebra, where the groups $\operatorname{Tor}_n$ measure the failure; Cartan and Eilenberg made this systematic in their book of 1956.

### Reference

<?reference?>
