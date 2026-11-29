---
title: Images of submodules and equivalences of subalgebras
kind: theory
modules:
  - Mathlib.Algebra.Lie.Submodule
  - Mathlib.Algebra.Lie.Subalgebra
  - Mathlib.Algebra.Lie.SkewAdjoint
explains:
  E3: []
  E2: [LieSubmodule.map, LieSubmodule.comap, LieEquiv.ofEq, LieEquiv.ofInjective, LieEquiv.ofSubalgebras, skewAdjointLieSubalgebraEquiv, skewAdjointMatricesLieSubalgebraEquiv]
  E1: auto
lower:
  LieSubmodule.map: "the image of a Lie submodule, the module form of LieSubalgebra.map, with the Galois connection LieSubmodule.gc_map_comap"
  LieSubmodule.comap: "the preimage of a Lie submodule, the right adjoint in LieSubmodule.map_le_iff_le_comap"
  LieEquiv.ofEq: "a transport along an equality of subalgebras, with the identity on elements by LieEquiv.ofEq_apply"
  LieEquiv.ofInjective: "the corestriction of an injective morphism to LieHom.range, the case of LieHom.quotKerEquivRange with zero kernel"
  LieEquiv.ofSubalgebras: "the restriction of an equivalence to a subalgebra and its image, the tool behind skewAdjointLieSubalgebraEquiv"
  skewAdjointLieSubalgebraEquiv: "a case of LieEquiv.ofSubalgebras for the conjugation LinearEquiv.lieConj, the change of module for skewAdjointLieSubalgebra"
  skewAdjointMatricesLieSubalgebraEquiv: "the matrix form of skewAdjointLieSubalgebraEquiv, used by LieAlgebra.Orthogonal.soIndefiniteEquiv and LieAlgebra.Orthogonal.typeDEquivSo'"
families: []
requires: [V07.C01, V07.C03, V08.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Images of submodules and equivalences of subalgebras

### Overview

This section collects the supporting constructions that move substructures along maps. Section 2 defines the image of a subalgebra, the kernel and the range of a morphism, and the first isomorphism theorem. The same constructions exist for Lie modules: a morphism of Lie modules $f \colon M \to M'$ sends a Lie submodule $N$ of $M$ to a Lie submodule $f(N)$ of $M'$, and it pulls a Lie submodule $N'$ of $M'$ back to a Lie submodule $f^{-1}(N')$ of $M$. The two operations form a Galois connection, and an equivalence of Lie modules makes them inverse bijections of the lattices of Lie submodules.

The second part is about equivalences between subalgebras. Three constructions give them. An equality of two subalgebras gives an equivalence that is the identity on elements. An injective morphism gives an equivalence of its source with its range. An equivalence $e \colon L_1 \to L_2$ that sends a subalgebra $H_1$ onto a subalgebra $H_2$ restricts to an equivalence $H_1 \to H_2$. The last construction is the one that the library uses to compare the Lie algebras of skew-adjoint maps for two forms. If two bilinear forms correspond under a change of module, or two matrices $J$ and $P^{T} J P$ correspond under an invertible matrix $P$, then the two skew-adjoint Lie algebras are equivalent by conjugation. Section 4 uses the matrix form to identify the models of the orthogonal algebras.

In the whole section $R$ is a commutative ring, $L$, $L_1$ and $L_2$ are Lie algebras over $R$, and $M$, $M'$ and $M''$ are Lie modules over $L$.

### Definitions

**Definition (Image and preimage of a Lie submodule).** Let $f \colon M \to M'$ be a morphism of Lie modules, $N$ a Lie submodule of $M$ and $N'$ a Lie submodule of $M'$. The image is $f(N) = \{f(n) : n \in N\}$, and the preimage is $f^{-1}(N') = \{m \in M : f(m) \in N'\}$.

**Definition (Equivalence from an equality).** Let $H$ and $H'$ be subalgebras of $L$ with the same underlying set. The equivalence $H \to H'$ from the equality sends $x \in H$ to the same element $x \in H'$.

**Definition (Equivalence onto the range).** Let $f \colon L_1 \to L_2$ be an injective morphism. The equivalence onto the range is the map $L_1 \to f(L_1)$, $x \mapsto f(x)$.

**Definition (Restriction of an equivalence).** Let $e \colon L_1 \to L_2$ be an equivalence, $H_1$ a subalgebra of $L_1$ and $H_2$ a subalgebra of $L_2$ with $e(H_1) = H_2$. The restriction of $e$ is the map $H_1 \to H_2$, $x \mapsto e(x)$.

**Definition (Skew-adjoint Lie algebras).** Let $B$ be a bilinear form on an $R$-module $V$. An endomorphism $f$ of $V$ is $B$-skew-adjoint if $B(f u, v) = -B(u, f v)$ for all $u, v \in V$. Section 1 shows that the $B$-skew-adjoint endomorphisms form a Lie subalgebra $\mathfrak{so}(B)$ of $\mathfrak{gl}(V)$. For a matrix $J \in M_n(R)$, a matrix $A$ is $J$-skew-adjoint if $A^{T} J + J A = 0$, and these matrices form a Lie subalgebra $\mathfrak{so}(J)$ of $\mathfrak{gl}_n(R)$.

For a linear equivalence $e \colon W \to V$, the pulled back form on $W$ is $B_e(u, v) = B(e u, e v)$. Conjugation by $e$ is the map $f \mapsto e f e^{-1}$ from $\mathfrak{gl}(W)$ to $\mathfrak{gl}(V)$.

### Theorems and proofs

**Proposition (Images and preimages are Lie submodules).** Let $f \colon M \to M'$ be a morphism of Lie modules. For each Lie submodule $N$ of $M$, the image $f(N)$ is a Lie submodule of $M'$, and for each Lie submodule $N'$ of $M'$, the preimage $f^{-1}(N')$ is a Lie submodule of $M$. Also $f(M)$ is the range of $f$ and $f^{-1}(0)$ is the kernel of $f$.

*Proof.* The image and the preimage of a submodule under a linear map are submodules. For $x \in L$ and $n \in N$, $[x, f(n)] = f([x, n])$ and $[x, n] \in N$, so $[x, f(n)] \in f(N)$. For $m \in f^{-1}(N')$, $f([x, m]) = [x, f(m)] \in N'$ because $N'$ is a Lie submodule, so $[x, m] \in f^{-1}(N')$. The last two claims are the definitions of range and kernel. $\square$

**Proposition (Galois connection).** Let $f \colon M \to M'$ and $g \colon M' \to M''$ be morphisms of Lie modules. For Lie submodules $N$ of $M$ and $N'$ of $M'$,
$$f(N) \subseteq N' \iff N \subseteq f^{-1}(N').$$
Hence $f(N_1 + N_2) = f(N_1) + f(N_2)$ and $f^{-1}(N_1' \cap N_2') = f^{-1}(N_1') \cap f^{-1}(N_2')$. Also $(g \circ f)(N) = g(f(N))$ and $\operatorname{id}(N) = N$.

*Proof.* Both sides of the equivalence say that $f(n) \in N'$ for each $n \in N$. A left adjoint preserves joins and a right adjoint preserves meets, and the sum of two Lie submodules is their join. The last two equalities hold for the underlying sets. $\square$

**Proposition (Injective and surjective cases).** Let $f \colon M \to M'$ be a morphism of Lie modules. If $\ker f = 0$, then $f^{-1}(f(N)) = N$ for each Lie submodule $N$ of $M$, and $N \to f(N)$, $n \mapsto f(n)$, is an equivalence of Lie modules. If $N' \subseteq f(M)$, then $f(f^{-1}(N')) = N'$. If $f$ is an equivalence, then $N \mapsto f(N)$ is an order isomorphism from the Lie submodules of $M$ onto those of $M'$, with inverse $N' \mapsto f^{-1}(N')$.

*Proof.* Let $f(m) \in f(N)$, so $f(m) = f(n)$ with $n \in N$; then $m - n \in \ker f = 0$ and $m \in N$. The map $N \to f(N)$ is linear, bijective and commutes with the action, so it is an equivalence. For $m' \in N'$, the hypothesis gives $m' = f(m)$, and then $m \in f^{-1}(N')$. If $f$ is an equivalence, both identities hold, and $f(N_1) \subseteq f(N_2)$ if and only if $N_1 \subseteq N_2$ because $f$ is injective. $\square$

**Lemma (Equivalence from an equality).** If $H$ and $H'$ are subalgebras of $L$ with the same underlying set, then the identity on elements is an equivalence of Lie algebras $H \to H'$.

*Proof.* The bracket of $H$ and of $H'$ is the bracket of $L$ restricted to the same set, and the module structures agree. So the identity map preserves the bracket and has the identity as inverse. $\square$

**Proposition (An injective morphism is an equivalence onto its range).** Let $f \colon L_1 \to L_2$ be an injective morphism. Then $x \mapsto f(x)$ is an equivalence of Lie algebras $L_1 \to f(L_1)$.

*Proof.* The map is a surjective morphism onto the subalgebra $f(L_1)$, and it is injective by hypothesis. A bijective morphism is an equivalence, because the inverse of a bijective linear map that preserves the bracket also preserves the bracket. Equivalently, it is the first isomorphism theorem of Section 2 for $\ker f = 0$. $\square$

**Proposition (Restriction of an equivalence).** Let $e \colon L_1 \to L_2$ be an equivalence and let $H_1 \subseteq L_1$ and $H_2 \subseteq L_2$ be subalgebras with $e(H_1) = H_2$. Then $x \mapsto e(x)$ is an equivalence $H_1 \to H_2$, and its inverse is $y \mapsto e^{-1}(y)$.

*Proof.* The restriction of $e$ to $H_1$ is an injective morphism, so by the previous proposition it is an equivalence onto its range $e(H_1)$. By the lemma, the equality $e(H_1) = H_2$ gives an equivalence $e(H_1) \to H_2$ that is the identity on elements. The composite is $x \mapsto e(x)$, and for $y \in H_2$ the element $e^{-1}(y)$ lies in $H_1$ and is sent to $y$. $\square$

**Proposition (Change of module for skew-adjoint maps).** Let $B$ be a bilinear form on $V$ and $e \colon W \to V$ a linear equivalence. Conjugation $f \mapsto e f e^{-1}$ is an equivalence of Lie algebras $\mathfrak{so}(B_e) \to \mathfrak{so}(B)$.

*Proof.* Let $f \in \mathfrak{gl}(W)$, let $g = e f e^{-1}$, and write $u' = e u$ and $v' = e v$. Then $B(g u', v') = B(e f u, e v) = B_e(f u, v)$ and $B(u', g v') = B_e(u, f v)$. So $f$ is $B_e$-skew-adjoint if and only if $g$ is $B$-skew-adjoint, and conjugation sends $\mathfrak{so}(B_e)$ onto $\mathfrak{so}(B)$. Conjugation is an equivalence of associative algebras $\mathfrak{gl}(W) \to \mathfrak{gl}(V)$, so it preserves the commutator. The restriction of an equivalence then gives the claim. $\square$

**Proposition (Change of the matrix for skew-adjoint matrices).** Let $J \in M_n(R)$ and let $P \in M_n(R)$ be invertible. The map $A \mapsto P^{-1} A P$ is an equivalence of Lie algebras $\mathfrak{so}(J) \to \mathfrak{so}(P^{T} J P)$.

*Proof.* The lemma on the change of the form in Section 4 shows that $A^{T} J + J A = 0$ if and only if $B^{T} Q + Q B = 0$ for $B = P^{-1} A P$ and $Q = P^{T} J P$. So the conjugation by $P^{-1}$, which is an equivalence of $\mathfrak{gl}_n(R)$ with inverse $B \mapsto P B P^{-1}$, sends $\mathfrak{so}(J)$ onto $\mathfrak{so}(Q)$. The restriction of an equivalence gives the claim. $\square$

The matrix proposition is the case $V = W = R^n$, $B(u, v) = u^{T} J v$ and $e = P$ of the module proposition, read in the other direction: $B_P(u, v) = u^{T} P^{T} J P v$, so the pulled back form has the matrix $P^{T} J P$.

### Examples

**Example (The kernel and the range as preimage and image).** Let $f \colon M \to M'$ be a morphism of Lie modules. The proposition on images gives $\ker f = f^{-1}(0)$, and $f(M)$ is the range of $f$. The Galois connection with $N = M$ and $N' = 0$ says $f(M) = 0$ if and only if $\ker f = M$, that is, $f = 0$.

**Example (A quotient map and the lattice of submodules).** Let $N$ be a Lie submodule of $M$ and $\pi \colon M \to M / N$ the quotient map of Section 2. It is surjective, so $\pi(\pi^{-1}(N')) = N'$ for each Lie submodule $N'$ of $M / N$. The preimage $\pi^{-1}(N')$ contains $\pi^{-1}(0) = N$. On the other side, for a Lie submodule $N_1$ of $M$ with $N \subseteq N_1$, each $m \in \pi^{-1}(\pi(N_1))$ has $m - n_1 \in N$ for some $n_1 \in N_1$, so $m \in N_1$. So $N' \mapsto \pi^{-1}(N')$ is a bijection from the Lie submodules of $M / N$ onto the Lie submodules of $M$ that contain $N$.

**Example (The inclusion of a subalgebra).** Let $H$ be a subalgebra of $L$ and $\iota \colon H \to L$ the inclusion. It is injective, so $H$ is equivalent to its range $\iota(H)$, a subalgebra of $L$ with the same underlying set as $H$. The lemma on equalities then identifies $\iota(H)$ and $H$ as subalgebras of $L$. This is the way the library moves between a subalgebra and the range of its inclusion.

**Example (Two forms of $\mathfrak{so}_2$).** Let $R$ be a ring in which $2$ is invertible, let $J = I_2$ and $P = \operatorname{diag}(1, 2)$. Then $\mathfrak{so}(J)$ is the set of the matrices $A = \begin{pmatrix} 0 & -a \\ a & 0 \end{pmatrix}$, and $Q = P^{T} J P = \operatorname{diag}(1, 4)$. The matrix proposition gives
$$P^{-1} A P = \begin{pmatrix} 1 & 0 \\ 0 & \tfrac{1}{2} \end{pmatrix} \begin{pmatrix} 0 & -a \\ a & 0 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix} = \begin{pmatrix} 0 & -2a \\ \tfrac{a}{2} & 0 \end{pmatrix}.$$
For $B = P^{-1} A P$, the product $B^{T} Q$ is $\begin{pmatrix} 0 & 2a \\ -2a & 0 \end{pmatrix}$ and $Q B$ is $\begin{pmatrix} 0 & -2a \\ 2a & 0 \end{pmatrix}$, so $B^{T} Q + Q B = 0$, as the proposition states. Both algebras are abelian of rank $1$ over $R$.

### The library around it

::: mathlib
`LieSubmodule.map` · `Mathlib.Algebra.Lie.Submodule`

For `f : M →ₗ⁅R,L⁆ M'`, `LieSubmodule.map f N` is the image and `LieSubmodule.comap f N'` is the preimage, with `LieSubmodule.coe_map`, `LieSubmodule.mem_map` and `LieSubmodule.mem_comap`. The Galois connection is `LieSubmodule.gc_map_comap f`, in the form `LieSubmodule.map_le_iff_le_comap`, and the lemmas `LieSubmodule.map_sup`, `LieSubmodule.comap_inf`, `LieSubmodule.map_comp`, `LieSubmodule.map_id` and `LieModuleHom.map_top` are the other claims of the proposition.

<?decl LieSubmodule.map?>
:::

The injective and surjective cases are `LieSubmodule.comap_map_eq`, with the hypothesis `f.ker = ⊥`, and `LieSubmodule.map_comap_eq`, with `N₂ ≤ f.range`, both in `Mathlib.Algebra.Lie.IdealOperations`. The equivalence $N \to f(N)$ is `LieSubmodule.equivMapOfInjective`, and the order isomorphism for an equivalence `e` is `LieSubmodule.orderIsoMapComap e`.

::: mathlib
`LieEquiv.ofSubalgebras` · `Mathlib.Algebra.Lie.Subalgebra`

`LieEquiv.ofSubalgebras L₁' L₂' e h` takes an equivalence `e : L₁ ≃ₗ⁅R⁆ L₂` and a proof `h : LieSubalgebra.map e.toLieHom L₁' = L₂'`, and `LieEquiv.ofSubalgebras_apply` states that it acts as `e`. The other two constructions are `LieEquiv.ofEq L₁' L₁'' h` with `h : (L₁' : Set L₁) = L₁''`, and `LieEquiv.ofInjective f h : L₁ ≃ₗ⁅R⁆ f.range`, with `LieEquiv.ofEq_apply` and `LieEquiv.ofInjective_apply`.

<?decl LieEquiv.ofSubalgebras?>
:::

::: mathlib
`skewAdjointMatricesLieSubalgebraEquiv` · `Mathlib.Algebra.Lie.SkewAdjoint`

`skewAdjointMatricesLieSubalgebraEquiv J P h` is the equivalence `skewAdjointMatricesLieSubalgebra J ≃ₗ⁅R⁆ skewAdjointMatricesLieSubalgebra (Pᵀ * J * P)` for `h : Invertible P`, and `skewAdjointMatricesLieSubalgebraEquiv_apply` gives the value `P⁻¹ * A * P`. The module form is `skewAdjointLieSubalgebraEquiv B e`, from the skew-adjoint algebra of `B.compl₁₂ e e` to the one of `B`, and `skewAdjointLieSubalgebraEquiv_apply` states that it acts by the conjugation `LinearEquiv.lieConj`.

<?decl skewAdjointMatricesLieSubalgebraEquiv?>
:::

Both skew-adjoint equivalences are built with `LieEquiv.ofSubalgebras`: the module form from the conjugation `LinearEquiv.lieConj`, and the matrix form from the inverse of `Matrix.lieConj P h`. A third variant, `skewAdjointMatricesLieSubalgebraEquivTranspose`, uses an algebra equivalence of matrix algebras that commutes with the transpose.

Common errors of a learner: The first error is to read the order of the forms in `skewAdjointLieSubalgebraEquiv B e` in the wrong direction; the source is the algebra of the pulled back form `B.compl₁₂ e e` on the source of `e`, and the target is the algebra of `B`. The second error is to expect `LieEquiv.ofEq` to need an equality of subalgebras; it takes an equality of the underlying sets. The third error is to use `LieSubmodule.map` for an ideal under a morphism of Lie algebras; for ideals the library has `LieIdeal.map`, which is the ideal generated by the image.

### Exercises

1. (A) Let $f \colon M \to M'$ be a morphism of Lie modules. Show that $f(0) = 0$ and $f^{-1}(M') = M$ as Lie submodules.
2. (A) Show that $N \subseteq f^{-1}(f(N))$ and $f(f^{-1}(N')) \subseteq N'$ for each morphism $f$, with the Galois connection only.
3. (B) Give a morphism of Lie modules $f$ and Lie submodules $N_1, N_2$ with $f(N_1 \cap N_2) \neq f(N_1) \cap f(N_2)$. Hint: take a trivial algebra $L$, so that every submodule is a Lie submodule, and a projection $R^2 \to R$.
4. (B) Let $e \colon L_1 \to L_2$ be an equivalence and $H$ a subalgebra of $L_1$. Show that the restriction of $e$ to $H$ and $e(H)$ is the composite of the equivalence onto the range for $e \circ \iota$ and the identity of $e(H)$.
5. (B) Let $J \in M_n(R)$, $u$ a unit of $R$ and $P = u I_n$. Find $P^{T} J P$ and show that the equivalence $\mathfrak{so}(J) \to \mathfrak{so}(u^2 J)$ of the matrix proposition is the identity on matrices.
6. (B) Let $B$ be a bilinear form on $V$ and $e \colon V \to V$ a linear equivalence with $B(e u, e v) = B(u, v)$ for all $u, v$. Show that conjugation by $e$ is an automorphism of $\mathfrak{so}(B)$.
7. (C) Let $f \colon M \to M'$ be a surjective morphism of Lie modules. Show that $N \mapsto f(N)$ is a bijection from the Lie submodules of $M$ that contain $\ker f$ onto the Lie submodules of $M'$, and that it preserves the order.

### Notes and history

The correspondence between submodules of a quotient and submodules that contain the kernel is the Lie form of the correspondence theorem for modules, and it holds because a Lie submodule is a submodule with one more closure condition. The comparison of skew-adjoint algebras by conjugation is the reason why the classical Lie algebras depend only on the congruence class of the form, and Section 4 uses it for the orthogonal algebras of types $B$ and $D$.

The Mathlib files `Submodule`, `Subalgebra` and `SkewAdjoint` (all under `Mathlib.Algebra.Lie`) are by Oliver Nash, read from their headers.

### Reference

<?reference?>
