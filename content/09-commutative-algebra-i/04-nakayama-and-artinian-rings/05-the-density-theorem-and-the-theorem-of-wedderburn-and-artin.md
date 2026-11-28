---
title: The density theorem and the theorem of Wedderburn and Artin
kind: theory
modules:
  - Mathlib.RingTheory.SimpleModule.Basic
  - Mathlib.RingTheory.SimpleModule.WedderburnArtin
explains:
  E3: [jacobson_density, IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing, IsSimpleRing.exists_algEquiv_matrix_divisionRing]
  E2: []
  E1: auto
families: []
requires: [V06.C02, V07.C01, V09.C01]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The density theorem and the theorem of Wedderburn and Artin

### Overview

Section 4 is a guide to the library on simple and semisimple modules. This section proves three of its main theorems in full. The density theorem of Jacobson says that a ring acts on a semisimple module as densely as possible: each map that commutes with all module endomorphisms agrees with an element of the ring on each finite set. The theorem of Wedderburn and Artin says that a semisimple ring is a finite product of matrix rings over division rings. Its special case for a simple Artinian ring gives one matrix ring.

In this section $R$ is a ring with $1$, not necessarily commutative, and modules are left modules. The proofs use Zorn's lemma, Schur's lemma, and the description of the endomorphisms of a finite direct sum by matrices.

### Definitions

**Definition (Simple and semisimple modules).** A module $S$ is simple if $S \ne 0$ and its only submodules are $0$ and $S$. A module $M$ is semisimple if each submodule $N$ has a complement, a submodule $C$ with $M = N \oplus C$. The ring $R$ is semisimple if it is semisimple as a left module over itself.

A simple module is semisimple, and so is a vector space over a division ring. A simple ring, in the sense of Chapter 1, Section 4, is a nonzero ring whose only two-sided ideals are $0$ and $R$.

### Theorems and proofs

#### Semisimple modules

**Lemma (Sums of simple modules).** Let $M = \sum_{i \in I} S_i$ with simple submodules $S_i$, and let $N$ be a submodule. Then there is $J \subseteq I$ with $M = N \oplus \bigoplus_{j \in J} S_j$. In particular $M$ is semisimple, and $M$ is the direct sum of a subfamily of the $S_i$.

*Proof.* Let $\Sigma$ be the set of $J \subseteq I$ for which the sum $N + \sum_{j \in J} S_j$ is direct. It contains $\emptyset$. A sum is direct when each finite subfamily has a direct sum, so the union of a chain in $\Sigma$ lies in $\Sigma$. By Zorn's lemma $\Sigma$ has a maximal element $J$. Put $P = N \oplus \bigoplus_{j \in J} S_j$. For $i \in I$, the submodule $S_i \cap P$ of $S_i$ is $0$ or $S_i$. If it is $0$, then $J \cup \{i\} \in \Sigma$, which contradicts the maximality. So $S_i \subseteq P$ for each $i$, and $P = M$. For the last claim take $N = 0$. $\square$

**Lemma (Semisimple modules are sums of simple modules).** Let $M$ be semisimple.

1. Each submodule of $M$ is semisimple.
2. If $M \ne 0$, then $M$ has a simple submodule.
3. $M$ is the sum of its simple submodules.

*Proof.* (1) Let $L \subseteq N \subseteq M$, and let $C$ be a complement of $L$ in $M$. For $x \in N$ write $x = l + c$ with $l \in L$ and $c \in C$. Then $c = x - l \in N$. So $N = L \oplus (C \cap N)$.

(2) Take $x \ne 0$ in $M$. The submodules of $R x$ that do not contain $x$ form a nonempty set, and the union of a chain of them does not contain $x$. By Zorn's lemma there is a maximal one, $K$. Each submodule strictly between $K$ and $R x$ would contain $x$, so it would be $R x$. So $R x / K$ is simple. By (1), $R x = K \oplus L$ for some $L$, and $L \cong R x / K$ is a simple submodule of $M$.

(3) Let $T$ be the sum of the simple submodules, and $M = T \oplus C$. If $C \ne 0$, then $C$ is semisimple by (1) and has a simple submodule by (2). That submodule lies in $T \cap C = 0$, which is impossible. So $C = 0$. $\square$

So a module is semisimple exactly when it is a sum of simple submodules, and then it is a direct sum of simple submodules.

**Lemma (Schur).** Let $S$ and $T$ be simple modules and $f : S \to T$ linear. Then $f = 0$ or $f$ is an isomorphism. So $\operatorname{End}_R(S)$ is a division ring.

*Proof.* The kernel of $f$ is $0$ or $S$, and the image is $0$ or $T$. If $f \ne 0$, the kernel is $0$ and the image is $T$. A nonzero endomorphism of $S$ is then bijective, and its inverse is linear. $\square$

#### The density theorem

Let $M$ be a module and $E = \operatorname{End}_R(M)$. Then $M$ is a module over $E$, by $\varphi \cdot m = \varphi(m)$. Each $r \in R$ gives an $E$-linear map $m \mapsto r m$, since $\varphi(r m) = r \varphi(m)$.

**Theorem (Jacobson density).** Let $M$ be a semisimple module, $E = \operatorname{End}_R(M)$, and $f : M \to M$ an $E$-linear map. For each finite set $x_1, \dots, x_n \in M$ there is $r \in R$ with $f(x_i) = r x_i$ for $i = 1, \dots, n$.

*Proof.* The idea: for one element, use the projection onto $R x$. For $n$ elements, apply the same argument to $M^n$.

Case $n = 1$. Let $x \in M$. Write $M = R x \oplus C$, and let $\pi : M \to M$ be the projection onto $R x$ along $C$. Then $\pi \in E$. Since $f$ is $E$-linear, $f(x) = f(\pi(x)) = \pi(f(x)) \in R x$. So $f(x) = r x$ for some $r \in R$.

General case. The module $M^n$ is the sum of $n$ copies of $M$. Each copy is a sum of simple submodules by the previous lemma, so $M^n$ is a sum of simple submodules. By the lemma on sums, $M^n$ is semisimple. An endomorphism $\Phi$ of $M^n$ is a matrix $(\varphi_{i j})$ with $\varphi_{i j} \in E$, acting by $\Phi(y)_i = \sum_j \varphi_{i j}(y_j)$. Let $F : M^n \to M^n$ apply $f$ in each coordinate. Then
$$F(\Phi(y))_i = f\Big(\sum_j \varphi_{i j}(y_j)\Big) = \sum_j \varphi_{i j}(f(y_j)) = \Phi(F(y))_i,$$
since $f$ is additive and commutes with each $\varphi_{i j}$. So $F$ is linear over $\operatorname{End}_R(M^n)$. The case $n = 1$ for $M^n$ and $x = (x_1, \dots, x_n)$ gives $r$ with $F(x) = r x$, that is, $f(x_i) = r x_i$ for each $i$. $\square$

::: mathlib
`jacobson_density` · `Mathlib.RingTheory.SimpleModule.Basic`

For `[IsSemisimpleModule R M]`, `f : Module.End (Module.End R M) M` and `s : Finset M`, it gives `r` with `f m = r • m` for all `m ∈ s`. The ring of $E$-linear maps is written as an iterated `Module.End`.

<?decl jacobson_density?>
:::

#### The theorem of Wedderburn and Artin

The proof needs two facts about endomorphism rings. Write $R^{\mathrm{op}}$ for the opposite ring, with the product $a * b = b a$.

**Lemma (The ring as a module over itself).** The map $\operatorname{End}_R(R) \to R^{\mathrm{op}}$, $\varphi \mapsto \varphi(1)$, is a ring isomorphism.

*Proof.* For $\varphi \in \operatorname{End}_R(R)$ and $r \in R$, $\varphi(r) = \varphi(r \cdot 1) = r \varphi(1)$. So $\varphi$ is the right multiplication by $\varphi(1)$, and each right multiplication is $R$-linear. The map is additive and bijective. Also $(\varphi \circ \psi)(1) = \varphi(\psi(1)) = \psi(1) \varphi(1) = \varphi(1) * \psi(1)$. $\square$

**Lemma (Endomorphisms of a direct sum).** Let $S_1, \dots, S_k$ be pairwise non-isomorphic simple modules, $d_i \ge 1$, and $M = S_1^{d_1} \oplus \cdots \oplus S_k^{d_k}$. Put $E_i = \operatorname{End}_R(S_i)$. Then
$$\operatorname{End}_R(M) \cong \prod_{i = 1}^k M_{d_i}(E_i).$$

*Proof.* Write $M = N_1 \oplus \cdots \oplus N_m$, where the $N_a$ run through the copies of the $S_i$. An endomorphism $\varphi$ of $M$ is the matrix $(\varphi_{a b})$ of its components $\varphi_{a b} : N_b \to N_a$, and composition is the matrix product $(\varphi \psi)_{a c} = \sum_b \varphi_{a b} \psi_{b c}$. If $N_a \cong S_i$ and $N_b \cong S_j$ with $i \ne j$, then $\varphi_{a b} = 0$ by Schur's lemma. So the matrix is block diagonal, and the block for $S_i$ is a $d_i \times d_i$ matrix with entries in $E_i$, multiplied by composition. $\square$

**Lemma (Opposite of a matrix ring).** For a ring $E$, the transpose is a ring isomorphism $M_d(E)^{\mathrm{op}} \to M_d(E^{\mathrm{op}})$.

*Proof.* The transpose is additive and bijective. In $M_d(E^{\mathrm{op}})$,
$$(B^T * A^T)_{i j} = \sum_l B^T_{i l} * A^T_{l j} = \sum_l B_{l i} * A_{j l} = \sum_l A_{j l} B_{l i} = ((A B)^T)_{i j}.$$
So the transpose sends the product $B \cdot A$ of $M_d(E)^{\mathrm{op}}$, which is $A B$ in $M_d(E)$, to $B^T * A^T$. $\square$

**Theorem (Wedderburn and Artin).** Let $R$ be a semisimple ring. Then there are $k \ge 0$, division rings $D_1, \dots, D_k$ and integers $d_i \ge 1$ with
$$R \cong M_{d_1}(D_1) \times \cdots \times M_{d_k}(D_k).$$
If $R$ is an algebra over a commutative ring $R_0$, then the $D_i$ are $R_0$-algebras and the isomorphism is an isomorphism of $R_0$-algebras.

*Proof.* Step 1: $R$ is a finite direct sum of simple left ideals. By the two lemmas on semisimple modules, $R = \bigoplus_{j \in J} L_j$ with simple left ideals $L_j$. Write $1 = \sum_{j \in J_0} e_j$ with $e_j \in L_j$ and $J_0$ finite. For $r \in R$, $r = \sum_{j \in J_0} r e_j$ with $r e_j \in L_j$. So each element has components only in $J_0$. If $j \notin J_0$, then $L_j = 0$, which is impossible. So $J = J_0$ is finite. Group the $L_j$ by isomorphism type: $R \cong S_1^{d_1} \oplus \cdots \oplus S_k^{d_k}$ with pairwise non-isomorphic simple $S_i$ and $d_i \ge 1$.

Step 2: compute. By the lemma on the ring as a module and the lemma on direct sums,
$$R^{\mathrm{op}} \cong \operatorname{End}_R(R) \cong \prod_{i} M_{d_i}(E_i), \qquad E_i = \operatorname{End}_R(S_i).$$
Take opposite rings. The opposite of a product is the product of the opposites, so by the lemma on transposes
$$R \cong \prod_i M_{d_i}(E_i)^{\mathrm{op}} \cong \prod_i M_{d_i}(E_i^{\mathrm{op}}).$$
Each $E_i$ is a division ring by Schur's lemma, and so is $D_i = E_i^{\mathrm{op}}$.

Step 3: the base ring. The image of $R_0$ in $R$ is central. So for $c \in R_0$ and $\varphi \in E_i$, the map $c \varphi : s \mapsto c \varphi(s)$ is $R$-linear, and $E_i$ is an $R_0$-algebra. Each map of Step 1 and Step 2 commutes with the action of $R_0$, so the composite is an isomorphism of $R_0$-algebras. $\square$

::: mathlib
`IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing` · `Mathlib.RingTheory.SimpleModule.WedderburnArtin`

For `[Algebra R₀ R] [IsSemisimpleRing R]` it gives `n`, division rings `D i` that are `R₀`-algebras, and sizes `d i` with `NeZero (d i)`, with an `R₀`-algebra isomorphism from `R` to `(i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)`. The version without `R₀` is `IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing`.

<?decl IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing?>
:::

**Theorem (Simple Artinian rings).** Let $R$ be a simple ring that satisfies the descending chain condition on left ideals. Then $R \cong M_n(D)$ for a division ring $D$ and some $n \ge 1$. If $R$ is an $R_0$-algebra, the isomorphism is one of $R_0$-algebras.

*Proof.* The idea: a minimal left ideal $L$ and its right translates fill $R$, so $R$ is semisimple of one type, and the previous proof gives one factor.

Step 1: a minimal left ideal. The set of nonzero left ideals is not empty, since $R \ne 0$. If it had no minimal element, then a strictly descending chain of left ideals would exist, against the hypothesis. So there is a minimal nonzero left ideal $L$. It is a simple module.

Step 2: $R = \sum_{r \in R} L r$. For $r \in R$, the map $L \to L r$, $l \mapsto l r$, is $R$-linear and surjective. Its kernel is $0$ or $L$, so $L r$ is $0$ or isomorphic to $L$. The sum $T = \sum_r L r$ is a left ideal, and $T s \subseteq T$ for $s \in R$, since $(L r) s = L (r s)$. So $T$ is a two-sided ideal. It contains $L \ne 0$, so $T = R$ because $R$ is simple.

Step 3: conclusion. By the lemma on sums, $R$ is semisimple and is a direct sum of some of the nonzero $L r$. All of them are isomorphic to $L$. So Step 1 of the previous proof gives $R \cong L^d$ with $d \ge 1$, that is $k = 1$, and Step 2 gives $R \cong M_d(D)$ with $D = \operatorname{End}_R(L)^{\mathrm{op}}$. $\square$

::: mathlib
`IsSimpleRing.exists_algEquiv_matrix_divisionRing` · `Mathlib.RingTheory.SimpleModule.WedderburnArtin`

For `[Algebra R₀ R] [IsSimpleRing R] [IsArtinianRing R]` it gives `n` with `NeZero n`, a division ring `D` that is an `R₀`-algebra, and `R ≃ₐ[R₀] Matrix (Fin n) (Fin n) D`. The class `IsArtinianRing R` is the chain condition on left ideals, and Steps 1 to 3 prove one direction of `IsSimpleRing.isSemisimpleRing_iff_isArtinianRing`.

<?decl IsSimpleRing.exists_algEquiv_matrix_divisionRing?>
:::

### Examples

**Example (Density for a diagonal matrix).** Let $k$ be a field, $a_1, \dots, a_n \in k$ distinct, and $A = \operatorname{diag}(a_1, \dots, a_n)$. Let $R = k[X]$ act on $M = k^n$ by $X \cdot v = A v$. The lines $k e_i$ are submodules, simple, and pairwise non-isomorphic, since $X$ acts on them by the different scalars $a_i$. So $M$ is semisimple, and by Schur's lemma $E = \operatorname{End}_R(M)$ is the set of diagonal matrices. The $E$-linear maps commute with the projections $e_{i i}$, so they preserve each line, and they are again the diagonal matrices. The density theorem for the basis $e_1, \dots, e_n$ says: each $\operatorname{diag}(c_1, \dots, c_n)$ equals $p(A)$ for some polynomial $p$. Indeed, Lagrange interpolation gives $p$ with $p(a_i) = c_i$.

**Example (A commutative group algebra).** Let $R = \mathbb{R}[X]/(X^3 - 1)$, the real group algebra of a cyclic group of order $3$. Since $X^3 - 1 = (X - 1)(X^2 + X + 1)$ and the two factors are coprime, the Chinese remainder theorem of Chapter 1, Section 3 gives
$$R \cong \mathbb{R}[X]/(X - 1) \times \mathbb{R}[X]/(X^2 + X + 1) \cong \mathbb{R} \times \mathbb{C}.$$
A field is a simple module over itself, so $R$ is a sum of two simple ideals and is semisimple. Its Wedderburn and Artin decomposition is $M_1(\mathbb{R}) \times M_1(\mathbb{C})$, with $k = 2$, $d_1 = d_2 = 1$, $D_1 = \mathbb{R}$ and $D_2 = \mathbb{C}$.

**Example (Real $2 \times 2$ matrices).** Let $R = M_2(\mathbb{R})$. Let $L_1$ be the matrices whose second column is $0$, and $L_2$ those whose first column is $0$. Each $L_j$ is a left ideal, isomorphic to $\mathbb{R}^2$ with the action by matrix multiplication. This module is simple: a nonzero vector $v$ is sent to every vector by some matrix. So $R = L_1 \oplus L_2$ and $d = 2$. The endomorphisms of $\mathbb{R}^2$ that commute with all matrices are the scalars, so $\operatorname{End}_R(L_1) = \mathbb{R}$ and $D = \mathbb{R}$. The proof recovers $R \cong M_2(\mathbb{R})$. The ring $R$ is simple and Artinian, and $L_1 = L_1 \cdot 1$, $L_2 = L_1 \cdot e$ for the matrix $e$ that swaps the two columns.

**Counterexample (A ring that is not semisimple).** The ring $\mathbb{Z}$ is not semisimple. Its nonzero ideals $(n)$ meet: $(n) \cap (m) \ni n m \ne 0$. So no nonzero ideal has a complement, and the theorem of Wedderburn and Artin does not apply. Also $\mathbb{Z}$ has no simple ideal, since $(2 n) \subsetneq (n)$.

### The library around it

Section 4 lists the library on simple and semisimple modules. Mathlib proves the theorem of Wedderburn and Artin with isotypic components. The components of $R$ are its two-sided ideals that are sums of simple left ideals of one type, and each is a matrix ring by the argument of Step 2. The variants `IsSemisimpleRing.exists_ringEquiv_pi_matrix_end_mulOpposite` keep the division rings in the form $\operatorname{End}_R(S_i)^{\mathrm{op}}$ of the proof. Over an algebraically closed field, a finite-dimensional division algebra is the field itself, and `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` gives a product of matrix algebras over the field.

### Exercises

1. (A) Let $R$ be the ring of upper triangular $2 \times 2$ matrices over a field $k$, acting on $M = k^2$. Show that the line $k e_1$ is a submodule without a complement, so $M$ is not semisimple.
2. (B) Let $k$ be a field, $M$ a finite-dimensional $k$-vector space and $R \subseteq \operatorname{End}_k(M)$ a subalgebra such that $M$ is a simple $R$-module and $\operatorname{End}_R(M) = k$. Use the density theorem to show $R = \operatorname{End}_k(M)$. Hint: take a basis as the finite set.
3. (B) Let $M = \mathbb{Q}^2$ be a module over $R = \mathbb{Q}[X]$, with $X$ acting by the matrix of a rotation by a quarter turn. Show that $M$ is simple and that the density theorem gives each element of $\operatorname{End}_E(M)$ as $p(X)$.
4. (A) Find the Wedderburn and Artin decomposition of $\mathbb{C}[X]/(X^3 - 1)$, and of $\mathbb{Q}[X]/(X^4 - 1)$.
5. (B) Show that $\mathbb{R} \times M_2(\mathbb{C})$ is semisimple, and compute the $S_i$, $d_i$ and $E_i$ of the proof for it.
6. (B) Let $D$ be a division ring and $n \ge 1$. Show that $M_n(D)$ is simple and satisfies the descending chain condition on left ideals. So the theorem on simple Artinian rings has a converse.
7. (C) In the theorem on simple Artinian rings, show that all minimal left ideals are isomorphic, so $D \cong \operatorname{End}_R(L)^{\mathrm{op}}$ and $n$ are determined by $R$. Hint: a simple module $L'$ is a quotient of $R$, so a nonzero map $L \to L'$ exists.

### Notes and history

The structure theorem for semisimple algebras of finite dimension is due to Wedderburn. Artin extended it to rings with the descending chain condition. The density theorem is due to Jacobson, and it gives the theorem of Burnside of Exercise 2. The proof with endomorphism rings follows Lang, Algebra, Chapter XVII.

### Reference

<?reference?>
