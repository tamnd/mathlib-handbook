---
title: Matrix models, orthogonal forms and change of scalars
kind: theory
modules:
  - Mathlib.Algebra.Lie.Matrix
  - Mathlib.Algebra.Lie.OfAssociative
  - Mathlib.Algebra.Lie.Classical
  - Mathlib.Algebra.Lie.Abelian
  - Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
  - Mathlib.Algebra.Lie.BaseChange
explains:
  E3: []
  E2: [AlgEquiv.toLieEquiv, LinearEquiv.lieConj, lieEquivMatrix', Matrix.lieConj, Matrix.reindexLieEquiv, LieAlgebra.Orthogonal.so', LieAlgebra.Orthogonal.typeD, LieAlgebra.Orthogonal.typeB, LieAlgebra.Orthogonal.soIndefiniteEquiv, LieAlgebra.Orthogonal.typeDEquivSo', LieAlgebra.Orthogonal.typeBEquivSo', isMulCommutative_iff_isLieAbelian, CommutatorRing, LieHom.toNonUnitalAlgHom, LieAlgebra.ExtendScalars.instLieAlgebra, LieAlgebra.ExtendScalars.instLieModule, LieAlgebra.RestrictScalars.lieAlgebra]
  E1: auto
lower:
  AlgEquiv.toLieEquiv: "the general fact behind lieEquivMatrix' and Matrix.reindexLieEquiv: the commutator bracket uses only the product and the subtraction"
  LinearEquiv.lieConj: "the Lie form of LinearEquiv.conj, a change of module tool for the representations LieModule.toEnd"
  lieEquivMatrix': "the Lie form of the algebra equivalence LinearMap.toMatrixAlgEquiv', a case of AlgEquiv.toLieEquiv"
  Matrix.lieConj: "conjugation by an invertible matrix, built from LinearEquiv.lieConj and lieEquivMatrix'"
  Matrix.reindexLieEquiv: "the Lie form of the algebra equivalence Matrix.reindexAlgEquiv for a bijection of index sets"
  LieAlgebra.Orthogonal.so': "a variant of LieAlgebra.Orthogonal.so for the indefinite diagonal form, the middle step of soIndefiniteEquiv and typeDEquivSo'"
  LieAlgebra.Orthogonal.typeD: "a model of the even orthogonal algebra with a split form, isomorphic to so' by typeDEquivSo'"
  LieAlgebra.Orthogonal.typeB: "a model of the odd orthogonal algebra with a split form, isomorphic to so' by typeBEquivSo'"
  LieAlgebra.Orthogonal.soIndefiniteEquiv: "a case of skewAdjointMatricesLieSubalgebraEquiv for the diagonal matrix Pso, by indefiniteDiagonal_transform"
  LieAlgebra.Orthogonal.typeDEquivSo': "a case of skewAdjointMatricesLieSubalgebraEquiv for the matrix PD, by jd_transform"
  LieAlgebra.Orthogonal.typeBEquivSo': "a case of skewAdjointMatricesLieSubalgebraEquiv for the matrix PB, by jb_transform and a reindexing"
  isMulCommutative_iff_isLieAbelian: "a one line consequence of LieRing.of_associative_ring_bracket, since ab - ba = 0 exactly when ab = ba"
  CommutatorRing: "a type synonym that reads the bracket of a Lie ring as the product of LieRing.toNonUnitalNonAssocRing"
  LieHom.toNonUnitalAlgHom: "the passage from LieHom to NonUnitalAlgHom on CommutatorRing, with the same underlying function"
  LieAlgebra.ExtendScalars.instLieAlgebra: "the scalar part of the base change, from the bracket LieAlgebra.ExtendScalars.bracket_tmul and the instance instLieRing"
  LieAlgebra.ExtendScalars.instLieModule: "the module part of the base change, checked on pure tensors with LieAlgebra.ExtendScalars.bracket_tmul"
  LieAlgebra.RestrictScalars.lieAlgebra: "restriction of scalars along an algebra map, the direction opposite to LieAlgebra.ExtendScalars.instLieAlgebra"
families: []
requires: [V06.C08, V07.C01, V07.C03, V08.C02, V08.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Matrix models, orthogonal forms and change of scalars

### Overview

Section 1 builds the classical Lie algebras as subalgebras of square matrices. This section gives three kinds of moves from one model of a Lie algebra to another.

The first move uses associative algebra. An isomorphism of associative algebras is also an isomorphism of the commutator Lie algebras, because the bracket $[a, b] = ab - ba$ uses only the product and the subtraction. This gives the matrix of an endomorphism, the conjugation by an invertible matrix, and the renaming of the index set.

The second move changes the bilinear form. If $Q = P^{T} J P$ for an invertible matrix $P$, then the $J$-skew-adjoint matrices and the $Q$-skew-adjoint matrices form isomorphic Lie algebras. The algebra $\mathfrak{so}_n$ of Section 1 uses the identity matrix. For the roots of Chapter 6 a split form is better, because then the diagonal matrices of the algebra form a Cartan subalgebra. So Mathlib defines the algebras of type $B_l$ and $D_l$ with split forms, and it proves that they are isomorphic to an indefinite orthogonal algebra when $2$ is invertible, and to $\mathfrak{so}_n$ when $-1$ is also a square.

The third move changes the ring of scalars. For a commutative $R$-algebra $A$, the module $A \otimes_R L$ is a Lie algebra over $A$, and $A \otimes_R M$ is a Lie module over it. In the other direction, a Lie algebra over $A$ is also a Lie algebra over $R$. Last, a Lie algebra is a non-associative ring whose product is the bracket.

In the whole section $R$ is a commutative ring, $L$ is a Lie algebra over $R$, $n$, $m$, $p$, $q$ and $l$ are finite index sets, and $\mathfrak{gl}_n(R)$ is the commutator Lie algebra of the matrices $M_n(R)$ indexed by $n$.

### Definitions

**Definition (The Lie equivalence of an algebra isomorphism).** Let $e \colon A_1 \to A_2$ be an isomorphism of associative $R$-algebras. The Lie equivalence of $e$ is the same map $e$, seen as a map of the commutator Lie algebras. It is the source of the matrix identifications below.

**Definition (Conjugation of endomorphisms).** Let $e \colon M_1 \to M_2$ be a linear equivalence of $R$-modules. The conjugation by $e$ is the map $\mathfrak{gl}(M_1) \to \mathfrak{gl}(M_2)$, $f \mapsto e \circ f \circ e^{-1}$. It transports a representation of $L$ on $M_1$ to a representation on $M_2$.

**Definition (Endomorphisms as matrices).** The matrix map $\mathfrak{gl}(R^n) \to \mathfrak{gl}_n(R)$ sends an endomorphism $f$ to the matrix whose column $j$ is $f(e_j)$. It lets a statement about linear maps of $R^n$ be proved with matrices.

**Definition (Conjugation of matrices).** For an invertible matrix $P \in M_n(R)$, the conjugation by $P$ is the map $\mathfrak{gl}_n(R) \to \mathfrak{gl}_n(R)$, $A \mapsto P A P^{-1}$. It is the matrix form of a change of basis.

**Definition (Renaming the index set).** For a bijection $\sigma \colon n \to m$, the renaming by $\sigma$ is the map $\mathfrak{gl}_n(R) \to \mathfrak{gl}_m(R)$ that sends $A$ to the matrix with entry $A_{\sigma^{-1}(i) \sigma^{-1}(j)}$ at $(i, j)$.

**Definition (Indefinite orthogonal algebra).** Let $D_{p,q}$ be the diagonal matrix, indexed by the disjoint union of $p$ and $q$, with the entry $1$ on $p$ and the entry $-1$ on $q$. The Lie algebra $\mathfrak{so}_{p,q}(R)$ is the algebra of the $D_{p,q}$-skew-adjoint matrices, that is the $A$ with $A^{T} D_{p,q} + D_{p,q} A = 0$. Over $\mathbb{R}$ it is the orthogonal algebra of a form of signature $(|p|, |q|)$.

**Definition (Type $D_l$).** Let $$J_D = \begin{pmatrix} 0 & I_l \\ I_l & 0 \end{pmatrix},$$ a matrix indexed by two copies of $l$. The Lie algebra of type $D_l$ is the algebra of the $J_D$-skew-adjoint matrices.

**Definition (Type $B_l$).** Let $$J_B = \begin{pmatrix} 2 & 0 & 0 \\ 0 & 0 & I_l \\ 0 & I_l & 0 \end{pmatrix},$$ with blocks of sizes $1$, $l$ and $l$. The Lie algebra of type $B_l$ is the algebra of the $J_B$-skew-adjoint matrices.

The forms $J_D$ and $J_B$ are split: the basis vectors of the first copy of $l$ span an isotropic subspace. For $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ in blocks, $J_D A = \begin{pmatrix} c & d \\ a & b \end{pmatrix}$, and $A$ is in type $D_l$ if and only if $J_D A$ is skew-symmetric, that is $d = -a^{T}$, $b^{T} = -b$ and $c^{T} = -c$. So the matrices $\operatorname{diag}(t, -t)$ with $t$ diagonal form an abelian subalgebra of dimension $l$.

**Definition (Commutator ring).** For a Lie algebra $L$, the commutator ring of $L$ is the module $L$ with the product $x \cdot y = [x, y]$. It is a non-unital, non-associative ring. It lets the general theory of non-associative algebras apply to Lie algebras.

**Definition (Morphisms of commutator rings).** A morphism $f \colon L \to L'$ of Lie algebras gives the same map $f$ between the commutator rings. It is a morphism of non-unital algebras by the next part.

**Definition (Base change of a module).** Let $A$ be a commutative $R$-algebra and let $M$ be a Lie module over $L$. The base change $A \otimes_R M$ is a Lie module over $A \otimes_R L$ with $$[s \otimes x, t \otimes m] = st \otimes [x, m].$$ For $M = L$ it is the base change of Section 3.

**Definition (Restriction of scalars).** Let $A$ be a commutative $R$-algebra and let $L$ be a Lie algebra over $A$. The restriction of $L$ is the same Lie ring $L$, with the action $t x = (t \cdot 1_A) x$ of $t \in R$.

### Theorems and proofs

**Proposition (Algebra isomorphisms preserve the bracket).** Let $e \colon A_1 \to A_2$ be an isomorphism of associative $R$-algebras. Then $e[a, b] = [e(a), e(b)]$, so $e$ is an equivalence of Lie algebras.

*Proof.* The map $e$ is additive and multiplicative, so $e(ab - ba) = e(a) e(b) - e(b) e(a)$. It is $R$-linear and bijective by assumption. $\square$

**Corollary (The matrix equivalences).** The conjugation of endomorphisms by a linear equivalence, the matrix map $\mathfrak{gl}(R^n) \to \mathfrak{gl}_n(R)$, the conjugation by an invertible matrix and the renaming by a bijection are equivalences of Lie algebras.

*Proof.* Each map is an isomorphism of associative algebras. For the conjugation, $e (f g) e^{-1} = (e f e^{-1})(e g e^{-1})$. The matrix of $f \circ g$ is the product of the matrices of $f$ and $g$. For the renaming, the sum $\sum_k A_{ik} B_{kj}$ over the middle index changes only by the bijection $\sigma$. The proposition then applies. $\square$

**Lemma (Change of the form).** Let $J \in M_n(R)$, let $P$ be invertible and let $Q = P^{T} J P$. The map $A \mapsto P^{-1} A P$ is an equivalence from the $J$-skew-adjoint Lie algebra onto the $Q$-skew-adjoint Lie algebra. If $u$ is a unit of $R$, the $J$-skew-adjoint and the $uJ$-skew-adjoint matrices are the same.

*Proof.* Let $B = P^{-1} A P$. Then $B^{T} Q = P^{T} A^{T} (P^{T})^{-1} P^{T} J P = P^{T} A^{T} J P$ and $Q B = P^{T} J A P$. So $B^{T} Q + Q B = P^{T} (A^{T} J + J A) P$, and this is $0$ if and only if $A^{T} J + J A = 0$, because $P$ is invertible. The map is the restriction of a conjugation, so it preserves the bracket by the corollary. For the second claim, $A^{T}(uJ) + (uJ)A = u (A^{T} J + J A)$. $\square$

**Theorem (Indefinite and definite orthogonal algebras).** Suppose that $i \in R$ satisfies $i^2 = -1$. Then $A \mapsto P^{-1} A P$ is an equivalence $\mathfrak{so}_{p,q}(R) \cong \mathfrak{so}(R)$, where $\mathfrak{so}(R)$ is the orthogonal algebra of Section 1 on the disjoint union of $p$ and $q$, and $P = \operatorname{diag}(1, \dots, 1, i, \dots, i)$ with $i$ on $q$.

*Proof.* The matrix $P$ is invertible, with inverse $\operatorname{diag}(1, \dots, 1, -i, \dots, -i)$, because $i \cdot (-i) = -i^2 = 1$. The product $P^{T} D_{p,q} P$ is diagonal, with entry $1$ on $p$ and entry $i \cdot (-1) \cdot i = 1$ on $q$. So $P^{T} D_{p,q} P = I$, and the lemma gives the equivalence. $\square$

**Theorem (Type $D_l$ is split orthogonal).** If $2$ is invertible in $R$, the algebra of type $D_l$ is equivalent to $\mathfrak{so}_{l,l}(R)$.

*Proof.* Let $P_D = \begin{pmatrix} I & -I \\ I & I \end{pmatrix}$. A block computation gives $P_D \cdot \tfrac{1}{2} P_D^{T} = I$, so $P_D$ is invertible. Next, $P_D^{T} J_D = \begin{pmatrix} I & I \\ I & -I \end{pmatrix}$, and $$P_D^{T} J_D P_D = \begin{pmatrix} 2I & 0 \\ 0 & -2I \end{pmatrix} = 2 D_{l,l}.$$ By the lemma, conjugation by $P_D$ is an equivalence onto the $2 D_{l,l}$-skew-adjoint matrices, and these are the $D_{l,l}$-skew-adjoint matrices because $2$ is a unit. $\square$

**Theorem (Type $B_l$ is split orthogonal).** If $2$ is invertible in $R$, the algebra of type $B_l$ is equivalent to $\mathfrak{so}_{1 + l, l}(R)$, where the first index set is a point together with $l$.

*Proof.* Let $P_B$ be the block diagonal matrix with blocks $1$ and $P_D$. It is invertible by the previous proof. The block computation gives $$P_B^{T} J_B P_B = \begin{pmatrix} 2 & 0 \\ 0 & 2 D_{l,l} \end{pmatrix}.$$ After a renaming of the index set this matrix is $2 D_{1+l, l}$, and the proof ends as before. $\square$

With the previous theorem, the algebras of type $D_l$ and $B_l$ are equivalent to $\mathfrak{so}_{2l}$ and $\mathfrak{so}_{2l+1}$ when $2$ is invertible and $-1$ is a square, for example over $\mathbb{C}$. The factor $2$ in the corner of $J_B$ makes the transformed form a multiple of a diagonal form with entries $\pm 1$.

**Proposition (Commutative rings and abelian Lie algebras).** A ring $A$ is commutative if and only if its commutator Lie ring is abelian.

*Proof.* The bracket is $[a, b] = ab - ba$. So $[a, b] = 0$ for all $a, b$ if and only if $ab = ba$ for all $a, b$. $\square$

**Proposition (Lie morphisms are algebra morphisms).** Let $f \colon L \to L'$ be a morphism of Lie algebras. Then $f$ is a morphism of the commutator rings as non-unital $R$-algebras, and the passage from $f$ to this morphism is injective.

*Proof.* The map $f$ is $R$-linear and $f(0) = 0$. For the product, $f(x \cdot y) = f[x, y] = [f(x), f(y)] = f(x) \cdot f(y)$. Two Lie morphisms with the same algebra morphism have the same underlying function, so they are equal. $\square$

**Theorem (Base change).** Let $A$ be a commutative $R$-algebra. The bracket $[s \otimes x, t \otimes y] = st \otimes [x, y]$ makes $A \otimes_R L$ a Lie algebra over $A$. For a Lie module $M$, the bracket $[s \otimes x, t \otimes m] = st \otimes [x, m]$ makes $A \otimes_R M$ a Lie module over $A \otimes_R L$ and over $A$.

*Proof.* The expression $st \otimes [x, m]$ is $R$-linear in each of $s$, $x$, $t$, $m$, so the universal property of the tensor product gives a bracket that is $A$-bilinear. For $z = \sum_k s_k \otimes x_k$, $$[z, z] = \sum_{j, k} s_j s_k \otimes [x_j, x_k].$$ The terms with $j = k$ are $0$, and the terms for $(j, k)$ and $(k, j)$ cancel, because $s_j s_k = s_k s_j$ and $[x_k, x_j] = -[x_j, x_k]$. The Leibniz rule is additive in each of its three arguments, so it is enough to check it on pure tensors. There both sides are $s_1 s_2 s_3$ tensored with the two sides of the Leibniz rule of $M$. The $A$-linearity in each variable holds by construction. $\square$

**Proposition (Restriction of scalars).** If $L$ is a Lie algebra over $A$, then the restriction of $L$ is a Lie algebra over $R$.

*Proof.* The Lie ring axioms do not involve the scalars. For $t \in R$, $[x, t y] = [x, (t \cdot 1_A) y] = (t \cdot 1_A)[x, y] = t [x, y]$. $\square$

### Examples

**Example (Type $B_1$ and $\mathfrak{sl}_2$).** Take $l$ a point, so $$J_B = \begin{pmatrix} 2 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}.$$ The condition says that $J_B A$ is skew-symmetric. Suppose that $2$ is invertible. Then the algebra of type $B_1$ is the set of matrices $$\begin{pmatrix} 0 & a & b \\ -2b & t & 0 \\ -2a & 0 & -t \end{pmatrix}, \qquad a, b, t \in R.$$ It has the basis $h = \operatorname{diag}(0, 1, -1)$, $e = E_{01} - 2 E_{20}$ and $f = E_{02} - 2 E_{10}$, with rows and columns numbered $0, 1, 2$. A direct multiplication gives $he = 2E_{20}$ and $eh = E_{01}$, so $[h, e] = -e$. In the same way $[h, f] = f$ and $[e, f] = -2E_{00} - 2E_{22} + 2E_{00} + 2E_{11} = 2h$. Let $E$, $F$, $H$ be the basis of $\mathfrak{sl}_2$ of Section 1. The linear map $E \mapsto e$, $F \mapsto -f$, $H \mapsto -2h$ satisfies $[H, E] \mapsto [-2h, e] = 2e$, $[H, F] \mapsto [-2h, -f] = 2f$, and $[E, F] \mapsto -[e, f] = -2h$. So it is an equivalence $\mathfrak{sl}_2(R) \cong B_1$. This is the coincidence $A_1 = B_1$ of the classification.

**Example (Type $D_1$).** Take $l$ a point, so $J_D = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. For $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ the condition on blocks gives $d = -a$, $2b = 0$ and $2c = 0$. When $2$ is invertible, $b = c = 0$, and the algebra is the line of the matrices $\operatorname{diag}(a, -a)$. It is abelian, like $\mathfrak{so}_2$.

**Example (Complexification).** The algebra $\mathfrak{so}_3(\mathbb{R})$ has the basis $L_1, L_2, L_3$ of Section 1, with $[L_1, L_2] = L_3$ and its cyclic forms. The base change $\mathbb{C} \otimes_{\mathbb{R}} \mathfrak{so}_3(\mathbb{R})$ has the basis $1 \otimes L_k$ over $\mathbb{C}$, with the same brackets. It is $\mathfrak{so}_3(\mathbb{C})$. Over $\mathbb{C}$, $-1$ is a square, so the theorems above make it equivalent to the algebra of type $B_1$, and so to $\mathfrak{sl}_2(\mathbb{C})$. Over $\mathbb{R}$ they differ: $\operatorname{ad} H$ has the eigenvalues $2, 0, -2$, while each $\operatorname{ad} x$ in $\mathfrak{so}_3(\mathbb{R})$ has the eigenvalues $0$ and $\pm i |x|$.

### The library around it

::: mathlib
`AlgEquiv.toLieEquiv` · `Mathlib.Algebra.Lie.OfAssociative`

`AlgEquiv.toLieEquiv : (A₁ ≃ₐ[R] A₂) → (A₁ ≃ₗ⁅R⁆ A₂)` is the proposition of the text, with `AlgEquiv.toLieEquiv_apply`. `LinearEquiv.lieConj e : Module.End R M₁ ≃ₗ⁅R⁆ Module.End R M₂` is the conjugation of endomorphisms, and `LinearEquiv.lieConj_apply` states that its value is `e.conj f`.

<?decl AlgEquiv.toLieEquiv?>
:::

::: mathlib
`lieEquivMatrix'` · `Mathlib.Algebra.Lie.Matrix`

`lieEquivMatrix' : Module.End R (n → R) ≃ₗ⁅R⁆ Matrix n n R` is the matrix map, with `lieEquivMatrix'_apply` (the value is `LinearMap.toMatrix' f`) and `lieEquivMatrix'_symm_apply` (the inverse is `Matrix.toLin'`). `Matrix.lieConj P h` is the conjugation by an invertible matrix, with `Matrix.lieConj_apply : P.lieConj h A = P * A * P⁻¹`. `Matrix.reindexLieEquiv e` is the renaming by `e : n ≃ m`, with `Matrix.reindexLieEquiv_apply`, whose value is `Matrix.reindex e e M`.

<?decl lieEquivMatrix'?>
:::

::: mathlib
`LieAlgebra.Orthogonal.soIndefiniteEquiv` · `Mathlib.Algebra.Lie.Classical`

`LieAlgebra.Orthogonal.so' p q R` is the skew-adjoint algebra of `indefiniteDiagonal p q R`, a matrix indexed by `p ⊕ q`. For `hi : i * i = -1`, `soIndefiniteEquiv p q R hi : so' p q R ≃ₗ⁅R⁆ so (p ⊕ q) R` is the theorem of the text, with the matrix `Pso p q R i`, the identity `indefiniteDiagonal_transform` and the formula `soIndefiniteEquiv_apply`. It is built from `skewAdjointMatricesLieSubalgebraEquiv`, the change of the form, and `LieEquiv.ofEq`.

<?decl LieAlgebra.Orthogonal.soIndefiniteEquiv?>
:::

::: mathlib
`LieAlgebra.Orthogonal.typeBEquivSo'` · `Mathlib.Algebra.Lie.Classical`

`LieAlgebra.Orthogonal.typeD l R` is the skew-adjoint algebra of `JD l R = fromBlocks 0 1 1 0`, and `typeB l R` is the one of `JB l R`, indexed by `Unit ⊕ l ⊕ l`. Under `[Invertible (2 : R)]`, `typeDEquivSo' : typeD l R ≃ₗ⁅R⁆ so' l l R` uses `PD l R` and `jd_transform`, and `typeBEquivSo' : typeB l R ≃ₗ⁅R⁆ so' (Unit ⊕ l) l R` uses `PB l R`, `jb_transform`, the renaming `indefiniteDiagonal_assoc` and `skewAdjointMatricesLieSubalgebraEquivTranspose`. The factor $2$ is removed by `mem_skewAdjointMatricesLieSubalgebra_unit_smul`.

<?decl LieAlgebra.Orthogonal.typeBEquivSo'?>
:::

::: mathlib
`CommutatorRing` · `Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra`

`CommutatorRing L` is a type synonym of `L`, with the ring structure `LieRing.toNonUnitalNonAssocRing` whose product is the bracket. `LieHom.toNonUnitalAlgHom f` is the morphism of the commutator rings of a Lie morphism `f`, and `LieHom.toNonUnitalAlgHom_injective` is the injectivity of the proposition. In `Mathlib.Algebra.Lie.Abelian`, `isMulCommutative_iff_isLieAbelian : IsMulCommutative A ↔ IsLieAbelian A` is the statement on commutative rings.

<?decl CommutatorRing?>
:::

::: mathlib
`LieAlgebra.ExtendScalars.instLieAlgebra` · `Mathlib.Algebra.Lie.BaseChange`

The instances `LieAlgebra.ExtendScalars.instLieRing` and `instLieAlgebra` make `A ⊗[R] L` a Lie algebra over `A`, and `instBaseLieAlgebra` keeps the structure over `R`. `instLieRingModule` and `LieAlgebra.ExtendScalars.instLieModule` make `A ⊗[R] M` a Lie module over `A ⊗[R] L` and over `A`. The bracket on pure tensors is `LieAlgebra.ExtendScalars.bracket_tmul` of Section 3. `LieAlgebra.RestrictScalars.lieAlgebra` is the instance of a Lie algebra over `R` on `RestrictScalars R A L`.

<?decl LieAlgebra.ExtendScalars.instLieAlgebra?>
:::

### Exercises

1. (A) Show that the conjugation by $P = \operatorname{diag}(1, -1)$ is a Lie automorphism of $\mathfrak{sl}_2(R)$, and compute the images of $E$, $F$ and $H$. Hint: $P = P^{-1}$, and the conjugation changes the sign of the entries off the diagonal.
2. (A) Show that the algebra of type $D_l$ has dimension $l(2l - 1)$ over a field in which $2$ is invertible. Hint: use the conditions $d = -a^{T}$, $b^{T} = -b$ and $c^{T} = -c$.
3. (A) Let $A$ be a nonzero commutative ring and let $n \geq 2$. Show that the ring $M_n(A)$ is not commutative. Hint: use the proposition on commutative rings and the non-abelian property of $\mathfrak{sl}_n$ in Section 1.
4. (B) Check the three brackets of the basis $h$, $e$, $f$ of type $B_1$ in the example. Hint: multiply the matrix units with $E_{ij} E_{kl} = \delta_{jk} E_{il}$.
5. (B) Let $K \subseteq K'$ be fields. Show that the base change $K' \otimes_K \mathfrak{sl}_n(K)$ is equivalent to $\mathfrak{sl}_n(K')$. Hint: the matrices $E_{ij}$ for $i \neq j$ and $E_{ii} - E_{i+1, i+1}$ form a basis on both sides.
6. (C) Over a field $K$ of characteristic not $2$, show that the algebra of the skew-adjoint matrices of a symmetric invertible form depends, up to equivalence, only on the class of the form up to congruence and multiplication by a nonzero scalar. Hint: combine the lemma on the change of the form with the scaling claim.

### Notes and history

The four infinite families $A_l$, $B_l$, $C_l$ and $D_l$ come from the classification of the simple Lie algebras over the complex numbers by Killing and Cartan. The split forms $J_B$ and $J_D$ are the usual choice in the textbooks, because the root spaces are then spanned by simple matrices. The small coincidences $A_1 = B_1$, $D_1$ abelian, $D_2 = A_1 \times A_1$ and $D_3 = A_3$ explain the usual restrictions $l \geq 2$ for type $B_l$ and $l \geq 4$ for type $D_l$ in the classification.

The Mathlib files are by these authors, read from their headers: `Matrix`, `OfAssociative`, `Classical`, `Abelian`, `NonUnitalNonAssocAlgebra` and `BaseChange` (all under `Mathlib.Algebra.Lie`) by Oliver Nash.

### Reference

<?reference?>
