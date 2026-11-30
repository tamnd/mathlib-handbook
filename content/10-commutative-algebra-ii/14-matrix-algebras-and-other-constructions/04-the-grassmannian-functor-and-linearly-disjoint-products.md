---
title: The Grassmannian functor and linearly disjoint products
kind: theory
modules:
  - Mathlib.RingTheory.Grassmannian
  - Mathlib.RingTheory.LinearDisjoint
explains:
  E3: [Module.Grassmannian.functor, Subalgebra.LinearDisjoint.mulMap]
  E1: auto
families: []
requires: [V08, V10.C08, V10.C12]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Grassmannian functor and linearly disjoint products

### Overview

Section 2 of this chapter defines two objects that both come from a tensor product map. The Grassmannian $G(k, M; R)$ is the set of submodules of an $R$-module $M$ whose quotient is finitely generated, projective and of constant rank $k$. Two subalgebras $A$ and $B$ of an $R$-algebra $S$ are linearly disjoint if the multiplication map $A \otimes_R B \to S$ is injective. This section proves the two main constructions that rest on these definitions.

The first is the Grassmannian functor. An $R$-algebra $A$ gives the set $G(k, A \otimes_R M; A)$, and an algebra map $A \to B$ gives a map of sets by base change of the quotient. The theorem says that this base change keeps the three conditions on the quotient, and that it respects identities and composition. In algebraic geometry, this functor is the functor of points of the Grassmannian scheme.

The second is the product isomorphism. For linearly disjoint subalgebras of a commutative algebra, the multiplication map is an isomorphism of algebras $A \otimes_R B \cong A \sqcup B$ onto the subalgebra that $A$ and $B$ generate.

Both proofs use the same two facts about the tensor product. A tensor product of surjective maps is surjective. And a linear map out of a tensor product is determined by its values on the pure tensors $a \otimes b$.

Throughout, $R$ is a commutative ring and algebras are commutative.

### Definitions

**Definition (Base change of a quotient).** Let $f : A \to B$ be a map of $R$-algebras, let $M$ be an $R$-module and let $N$ be an $A$-submodule of $A \otimes_R M$, with quotient $P = (A \otimes_R M)/N$. The base change map of $N$ along $f$ is the $B$-linear map
$$\varphi_N : B \otimes_R M \xrightarrow{\ \cong\ } B \otimes_A (A \otimes_R M) \xrightarrow{\ 1 \otimes \pi\ } B \otimes_A P,$$
where the first map is the inverse of the cancellation isomorphism $b \otimes (a \otimes m) \mapsto ba \otimes m$ and $\pi$ is the quotient map. On pure tensors, $\varphi_N(b \otimes m) = b \otimes [1 \otimes m]$. The base change of $N$ along $f$ is the kernel $f_*N = \ker \varphi_N \subseteq B \otimes_R M$.

In Mathlib, $\varphi_N$ is `Module.Grassmannian.baseChangeMkQ B N`, built from `TensorProduct.AlgebraTensorModule.cancelBaseChange` and `Submodule.mkQ`. The base change is `Module.Grassmannian.map f N`, and `Module.Grassmannian.map_toSubmodule` says that its submodule is the kernel of `baseChangeMkQ`.

**Definition (Grassmannian functor).** Let $M$ be an $R$-module and $k \in \mathbb{N}$. The Grassmannian functor $G_k$ sends a commutative $R$-algebra $A$ to the set $G(k, A \otimes_R M; A)$, and a map $f : A \to B$ to the map $N \mapsto f_*N$.

The Lean form is `Module.Grassmannian.functor k : CommAlgCat R ⥤ Type _`. Its values on objects and maps are `Module.Grassmannian.functor_obj` and `Module.Grassmannian.functor_map`. That $f_*N$ is again in the Grassmannian, and that the rules of a functor hold, is the content of the theorem below.

**Definition (Product map of subalgebras).** Let $S$ be a commutative $R$-algebra and $A, B \subseteq S$ subalgebras. The product map is the $R$-algebra map $\mu : A \otimes_R B \to S$ with $\mu(a \otimes b) = ab$. When $A$ and $B$ are linearly disjoint, the product isomorphism is $\mu$ with its target cut down to $A \sqcup B$.

The product map is `Subalgebra.mulMap A B`, with `Subalgebra.mulMap_tmul`. The version with target $A \sqcup B$ is `Subalgebra.mulMap'`. The product isomorphism is `Subalgebra.LinearDisjoint.mulMap H`, for a proof `H` of linear disjointness.

### Theorems and proofs

#### Base change of a quotient

The first lemma identifies the quotient $(B \otimes_R M)/f_*N$. All three conditions of the Grassmannian are conditions on this quotient, so the lemma reduces the theorem to the behaviour of finite, projective modules under base change.

**Lemma.** In the setting of the definition of $\varphi_N$, the map $\varphi_N$ is surjective. So it induces an isomorphism of $B$-modules $(B \otimes_R M)/f_*N \cong B \otimes_A P$, with $[b \otimes m] \mapsto b \otimes [1 \otimes m]$.

*Proof.* The cancellation map is an isomorphism, so its inverse is surjective. The quotient map $\pi : A \otimes_R M \to P$ is surjective. The tensor product is right exact, so $1 \otimes \pi : B \otimes_A (A \otimes_R M) \to B \otimes_A P$ is surjective. Directly: each pure tensor $b \otimes \pi(x)$ of $B \otimes_A P$ is the image of $b \otimes x$, and the pure tensors span $B \otimes_A P$. The composite $\varphi_N$ of two surjective maps is surjective. By the first isomorphism theorem, $\varphi_N$ induces an isomorphism from $(B \otimes_R M)/\ker \varphi_N$ onto $B \otimes_A P$, and $\ker \varphi_N = f_*N$ by definition. $\square$

In Mathlib the surjectivity is `Module.Grassmannian.baseChangeMkQ_surjective`, from `LinearMap.baseChange_surjective`, and the isomorphism is `Module.Grassmannian.baseChangeMkQEquiv`.

**Lemma.** Let $A \to B$ be a map of commutative rings and let $P$ be a finitely generated projective $A$-module of rank $k$ at each prime of $A$. Then $B \otimes_A P$ is a finitely generated projective $B$-module of rank $k$ at each prime of $B$.

*Proof.* Let $x_1, \dots, x_n$ generate $P$. Each pure tensor $b \otimes x$ with $x = \sum_i a_ix_i$ equals $\sum_i (ba_i) \otimes x_i = \sum_i ba_i(1 \otimes x_i)$. So the elements $1 \otimes x_i$ generate $B \otimes_A P$.

Since $P$ is projective, there is a module $Q$ with $P \oplus Q \cong A^{(I)}$ for a set $I$. The tensor product commutes with direct sums, so $(B \otimes_A P) \oplus (B \otimes_A Q) \cong B^{(I)}$. Thus $B \otimes_A P$ is a direct summand of a free module, and it is projective.

Let $\mathfrak{q}$ be a prime of $B$ and let $\mathfrak{p}$ be its inverse image in $A$. An element of $A \setminus \mathfrak{p}$ maps to $B \setminus \mathfrak{q}$, so $B_{\mathfrak{q}}$ is an $A_{\mathfrak{p}}$-algebra. Localization commutes with the tensor product, so
$$(B \otimes_A P)_{\mathfrak{q}} \cong B_{\mathfrak{q}} \otimes_{A_{\mathfrak{p}}} P_{\mathfrak{p}}.$$
The module $P_{\mathfrak{p}}$ is finitely generated and projective over the local ring $A_{\mathfrak{p}}$. It is a direct summand of $A_{\mathfrak{p}}^n$, so it is finitely presented and flat. By the theorem on flat modules over a local ring in Chapter 8, Section 1, it is free, of rank $k$ by hypothesis. Then $B_{\mathfrak{q}} \otimes_{A_{\mathfrak{p}}} A_{\mathfrak{p}}^k \cong B_{\mathfrak{q}}^k$, which has rank $k$. $\square$

The rank statement is `Module.rankAtStalk_baseChange`, for a module that is flat and finite. The rank function `Module.rankAtStalk` is the one of Chapter 12, Section 2.

#### The Grassmannian functor

**Theorem (Grassmannian functor).** Let $M$ be an $R$-module and $k \in \mathbb{N}$. For each map $f : A \to B$ of commutative $R$-algebras and each $N \in G(k, A \otimes_R M; A)$, the base change $f_*N$ lies in $G(k, B \otimes_R M; B)$. Also $(\mathrm{id}_A)_*N = N$, and $(g \circ f)_*N = g_*(f_*N)$ for each further map $g : B \to C$. So $G_k$ is a functor from commutative $R$-algebras to sets.

::: mathlib
`Module.Grassmannian.functor` · `Mathlib.RingTheory.Grassmannian`

`Module.Grassmannian.functor k : CommAlgCat R ⥤ Type _` sends `A` to `G(k, A ⊗[R] M; A)` and a map `f` to `Module.Grassmannian.map f.hom`. The three conditions of the first part are checked inside the definition of `Module.Grassmannian.map`, and the two rules of a functor are `Module.Grassmannian.map_id` and `Module.Grassmannian.map_comp`. The ring $R$ is a commutative ring and $M$ is an additive group, as in the definition of `Module.Grassmannian`.

<?decl Module.Grassmannian.functor?>
:::

*Proof.* An element of a Grassmannian is a submodule with three properties. So two elements are equal when their submodules are equal, and it is enough to compare submodules.

Step 1: $f_*N$ is in the Grassmannian. Let $P = (A \otimes_R M)/N$. By the first lemma, $(B \otimes_R M)/f_*N \cong B \otimes_A P$. By the second lemma, $B \otimes_A P$ is finitely generated, projective and of rank $k$ at each prime of $B$. These three properties pass along an isomorphism of $B$-modules. So the quotient by $f_*N$ has them.

Step 2: identities. Take $B = A$ and $f = \mathrm{id}_A$. Let $\lambda : A \otimes_A P \to P$ be the isomorphism $a \otimes x \mapsto ax$. For a pure tensor,
$$\lambda(\varphi_N(a \otimes m)) = \lambda(a \otimes [1 \otimes m]) = [a \otimes m] = \pi(a \otimes m).$$
Both $\lambda \circ \varphi_N$ and $\pi$ are additive, and the pure tensors span $A \otimes_R M$. So $\lambda \circ \varphi_N = \pi$. Since $\lambda$ is injective, $\ker \varphi_N = \ker \pi = N$.

Step 3: composition. Write $N' = f_*N$ and $P' = (B \otimes_R M)/N'$. The first lemma gives an isomorphism $\alpha : P' \to B \otimes_A P$ with $\alpha[b \otimes m] = b \otimes [1 \otimes m]$. Let $e$ be the composite of isomorphisms of $C$-modules
$$C \otimes_B P' \xrightarrow{\ 1 \otimes \alpha\ } C \otimes_B (B \otimes_A P) \xrightarrow{\ \cong\ } C \otimes_A P,$$
where the second map is the cancellation $c \otimes (b \otimes x) \mapsto cb \otimes x$. Compare $e \circ \varphi_{N'}$ with $\varphi_N$ for the map $g \circ f : A \to C$. On a pure tensor $c \otimes m$ of $C \otimes_R M$,
$$e(\varphi_{N'}(c \otimes m)) = e(c \otimes [1 \otimes m]) = c \otimes [1 \otimes m] = \varphi_N(c \otimes m).$$
Both sides are additive, so $e \circ \varphi_{N'} = \varphi_N$. Since $e$ is an isomorphism, the two maps have the same kernel. The kernel of $\varphi_{N'}$ is $g_*(f_*N)$, and the kernel of $\varphi_N$ is $(g \circ f)_*N$. $\square$

The proof never uses a basis of $M$, and $M$ need not be finitely generated. Only the quotients are finite and projective. This is the reason that Mathlib, as in algebraic geometry, defines the Grassmannian through quotients.

#### The product isomorphism

**Lemma.** Let $S$ be a commutative $R$-algebra and $A, B \subseteq S$ subalgebras. The product map $\mu : A \otimes_R B \to S$ is a map of $R$-algebras, and its image is $A \sqcup B$.

*Proof.* The map $(a, b) \mapsto ab$ is $R$-bilinear, so $\mu$ exists as an $R$-linear map with $\mu(a \otimes b) = ab$. It sends $1 \otimes 1$ to $1$. For pure tensors,
$$\mu((a \otimes b)(a' \otimes b')) = \mu(aa' \otimes bb') = aa'bb' = (ab)(a'b') = \mu(a \otimes b)\,\mu(a' \otimes b'),$$
where the third equality uses that $S$ is commutative. Both sides are biadditive in the two factors, and pure tensors span $A \otimes_R B$. So $\mu$ is multiplicative.

The image of $\mu$ is a subalgebra of $S$, since $\mu$ is a map of algebras. It contains $a = \mu(a \otimes 1)$ and $b = \mu(1 \otimes b)$, so it contains $A \sqcup B$. Conversely, each element of $A \otimes_R B$ is a finite sum $\sum_i a_i \otimes b_i$. Its image $\sum_i a_ib_i$ lies in $A \sqcup B$, because a subalgebra is closed under products and sums. $\square$

In Mathlib the lemma is `Subalgebra.mulMap` together with `Subalgebra.mulMap_range`. The map with target $A \sqcup B$ is `Subalgebra.mulMap'`, and `Subalgebra.mulMap'_surjective` says that it is surjective.

**Theorem (Product isomorphism).** Let $S$ be a commutative $R$-algebra and let $A, B \subseteq S$ be linearly disjoint subalgebras. Then the product map is an isomorphism of $R$-algebras
$$A \otimes_R B \xrightarrow{\ \cong\ } A \sqcup B, \qquad a \otimes b \mapsto ab.$$

::: mathlib
`Subalgebra.LinearDisjoint.mulMap` · `Mathlib.RingTheory.LinearDisjoint`

For `H : A.LinearDisjoint B`, `H.mulMap : A ⊗[R] B ≃ₐ[R] ↥(A ⊔ B)` is an equivalence of algebras, and `Subalgebra.LinearDisjoint.val_mulMap_tmul` says that it sends `a ⊗ₜ b` to `a * b`. The rings $R$ and $S$ are commutative semirings. The construction is `AlgEquiv.ofInjective` applied to `Subalgebra.mulMap`, followed by the equality of subalgebras `Subalgebra.mulMap_range`.

<?decl Subalgebra.LinearDisjoint.mulMap?>
:::

*Proof.* By the lemma, $\mu$ is a map of $R$-algebras with image $A \sqcup B$. So $\mu$ with target cut down to $A \sqcup B$ is a surjective map of algebras. By `Subalgebra.linearDisjoint_iff_injective` of Section 2, linear disjointness says that $\mu$ is injective. A bijective map of algebras is an isomorphism of algebras, since its inverse map is again additive, multiplicative and $R$-linear. $\square$

The theorem turns questions about $A \sqcup B$ into questions about the tensor product. For example, if $A$ and $B$ are free of ranks $m$ and $n$ over $R$, then $A \otimes_R B$ is free of rank $mn$. So $A \sqcup B$ is free of rank $mn$, which is `Subalgebra.LinearDisjoint.finrank_sup_of_free` of Section 2.

### Examples

**Example (Lines in the plane).** Let $K$ be a field, $M = K^2$ and $k = 1$. A submodule $N \subseteq K^2$ with $K^2/N$ of dimension $1$ is a line through the origin. So $G(1, K^2; K)$ is the set of lines $N = K(a, b)$ with $(a, b) \ne 0$, the points of the projective line over $K$. Let $f : K \to L$ be a field extension. Then $L \otimes_K K^2 = L^2$. The quotient $P = K^2/N$ is identified with $K$ by $[(x, y)] \mapsto bx - ay$, and $L \otimes_K P$ with $L$. Under these identifications $\varphi_N(x, y) = bx - ay$ for $(x, y) \in L^2$. Its kernel is $L(a, b)$. So the functor sends the line spanned by $(a, b)$ over $K$ to the line spanned by the same vector over $L$, as expected.

**Example (The full rank case).** Let $M = R^n$ and $k = n$. Let $N \in G(n, R^n; R)$ and $P = R^n/N$. At a prime $\mathfrak{p}$, the module $P_{\mathfrak{p}}$ is free of rank $n$, and $R_{\mathfrak{p}}^n \to P_{\mathfrak{p}}$ is surjective. After a choice of a basis of $P_{\mathfrak{p}}$, this is a surjective endomorphism of $R_{\mathfrak{p}}^n$. By the Orzech property of Section 1, it is bijective. So $N_{\mathfrak{p}} = 0$ for each prime $\mathfrak{p}$, and $N = 0$. Thus $G(n, R^n; R)$ has one element for each $R$, and $G_n$ is the constant functor with value a point.

**Example (Polynomials in two variables).** Let $S = R[x, y]$, $A = R[x]$ and $B = R[y]$. The product map sends the basis $x^i \otimes y^j$ of $A \otimes_R B$ to the basis $x^iy^j$ of $R[x, y]$. So it is bijective, $A$ and $B$ are linearly disjoint, and $A \sqcup B = S$. The theorem gives the isomorphism of algebras $R[x] \otimes_R R[y] \cong R[x, y]$.

**Example (Coprime degrees).** In $\mathbb{R}$ over $\mathbb{Q}$, let $A = \mathbb{Q}(\sqrt{2})$ and $B = \mathbb{Q}(\sqrt[3]{2})$, of dimensions $2$ and $3$. The dimensions are coprime, so $A$ and $B$ are linearly disjoint by `Subalgebra.LinearDisjoint.of_finrank_coprime_of_free` of Section 2. The theorem gives $\mathbb{Q}(\sqrt{2}) \otimes_{\mathbb{Q}} \mathbb{Q}(\sqrt[3]{2}) \cong \mathbb{Q}(\sqrt{2}, \sqrt[3]{2})$, and the field on the right has dimension $6$ over $\mathbb{Q}$.

**Counterexample (A subalgebra with itself).** Let $A = B = \mathbb{Q}(\sqrt{2})$ in $S = \mathbb{R}$. The tensor product $A \otimes_{\mathbb{Q}} A$ has the basis $1 \otimes 1$, $\sqrt{2} \otimes 1$, $1 \otimes \sqrt{2}$, $\sqrt{2} \otimes \sqrt{2}$, so it has dimension $4$. The element $\sqrt{2} \otimes 1 - 1 \otimes \sqrt{2}$ is not zero, but $\mu$ sends it to $\sqrt{2} - \sqrt{2} = 0$. So $A$ is not linearly disjoint from itself, and $A \sqcup A = A$ has dimension $2$, not $4$. Without the hypothesis, the product map is surjective onto $A \sqcup B$ but not injective.

### The library around it

- `Module.Grassmannian.baseChangeMkQ`: the map $\varphi_N : B \otimes_R M \to B \otimes_A P$, for an algebra $B$ over $A$ with a compatible tower of scalars.
- `Module.Grassmannian.baseChangeMkQ_surjective` and `Module.Grassmannian.baseChangeMkQEquiv`: the first lemma, surjectivity and the induced isomorphism on the quotient.
- `Module.Grassmannian.map`: the base change $f_*N$ as an element of the Grassmannian, with `Module.Grassmannian.map_toSubmodule` for its submodule.
- `Module.Grassmannian.map_id` and `Module.Grassmannian.map_comp`: steps 2 and 3 of the proof of the theorem.
- `Module.Grassmannian.functor_obj` and `Module.Grassmannian.functor_map`: the values of the functor on objects and maps.
- `Subalgebra.mulMap` and `Subalgebra.mulMap_range`: the product map and its image.
- `Subalgebra.mulMap'` and `Subalgebra.mulMap'_surjective`: the product map onto $A \sqcup B$, without a hypothesis.
- `Subalgebra.LinearDisjoint.val_mulMap_tmul`: the value of the product isomorphism on $a \otimes b$.
- `Subalgebra.LinearDisjoint.mulMapLeftOfSupEqTop`: when $A \sqcup B = S$, the product isomorphism $A \otimes_R B \cong S$ as an isomorphism of $A$-algebras.
- `Subalgebra.LinearDisjoint.basisOfBasisRight`: when $A \sqcup B = S$, a basis of $B$ over $R$ gives a basis of $S$ over $A$, through the product isomorphism.

The Mathlib file on Grassmannians lists the next steps as work to do: the affine charts of the Grassmannian and the representability of the functor by a scheme.

### Exercises

1. (A) Let $K \subseteq L$ be fields and $N = K(1, 2) \subseteq K^2$. Compute $\varphi_N$ and the base change $f_*N \subseteq L^2$ directly from the definition.
2. (A) Show that $G(0, M; R)$ has exactly one element for each $R$-module $M$, and that $G_0$ is the constant functor with value a point.
3. (B) Let $R = K \times K$ for a field $K$. Show that the submodule $N = 0 \times K$ of $R$ gives a quotient that is projective but not of constant rank. Conclude that $N$ is in no Grassmannian $G(k, R; R)$.
4. (B) Let $K$ be a field and $V = K^n$. Show that $N \mapsto N$ is a bijection from the subspaces of $V$ of dimension $k$ onto $G(n - k, V; K)$, and that base change along a field extension $K \to L$ sends a subspace to its span in $L^n$.
5. (A) Show that $\mathbb{Q}(\sqrt{2})$ and $\mathbb{Q}(i)$ are linearly disjoint in $\mathbb{C}$ over $\mathbb{Q}$, by the criterion with the basis $1, \sqrt{2}, i, i\sqrt{2}$. Write the product isomorphism on these basis elements.
6. (B) Let $A, B \subseteq S$ be linearly disjoint. Show that $A \otimes_R B$ is a domain if $S$ is a domain. Compare with `Subalgebra.LinearDisjoint.isDomain`.
7. (B) Show that $R[x]$ and $R[x^2]$ are not linearly disjoint in $R[x]$ over a nonzero ring $R$, by an explicit element of the kernel of the product map.
8. (C) Let $M = R^n$ and $N \in G(k, M; R)$. Show that the sequence $0 \to N \to R^n \to R^n/N \to 0$ splits. Deduce that $N$ is finitely generated and projective of rank $n - k$ at each prime, and that $f_*N \cong B \otimes_R N$ for each map $f : R \to B$.

### Notes and history

The Grassmannian of quotients is the form of Grothendieck in the Elements of algebraic geometry. A point of the Grassmannian scheme with values in a ring $A$ is a quotient of $A \otimes_R M$ that is locally free of rank $k$. The theorem of this section says that these points form a functor. The main theorem of the subject, that a scheme represents this functor, uses the charts where a fixed family of $k$ elements of $M$ maps to a basis of the quotient. Mathlib does not yet have it. The Stacks project defines the Grassmannian in this form at tag 089R.

Linear disjointness is a classical notion of field theory, in the books of Lang and of Bourbaki. For subfields of a field, the product isomorphism says that $K \otimes_k L$ is the compositum $KL$ when $K$ and $L$ are linearly disjoint over $k$. Volume 11 treats the field case at depth with `IntermediateField.LinearDisjoint`.

### Reference

<?reference?>
