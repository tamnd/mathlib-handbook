---
title: Schur's lemma over an algebraically closed field
kind: theory
modules:
  - Mathlib.CategoryTheory.Preadditive.Schur
explains:
  E3: [CategoryTheory.finrank_endomorphism_simple_eq_one, CategoryTheory.finrank_endomorphism_eq_one, CategoryTheory.finrank_hom_simple_simple_le_one]
  E2: [CategoryTheory.finrank_hom_simple_simple_eq_one_iff, CategoryTheory.finrank_hom_simple_simple_eq_zero_iff, CategoryTheory.finrank_hom_simple_simple_eq_zero_of_not_iso]
  E1: auto
families: []
requires: [V06, V07, V11, V24.C01, V24.C04, V24.C08, V25.C01, V25.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Schur's lemma over an algebraically closed field

### Overview

Section 2 of this chapter proved the first form of Schur's lemma: in a preadditive category with kernels, a nonzero morphism between simple objects is an isomorphism. So the endomorphisms of a simple object form a division ring. This section adds a field of scalars. Let $k$ be an algebraically closed field and let $C$ be a $k$-linear category. If $X$ is simple and $\mathrm{End}(X)$ has finite dimension over $k$, then $\mathrm{End}(X)$ has dimension exactly $1$. So each endomorphism of $X$ is a scalar multiple of $1_X$. A second consequence is that the morphisms between two simple objects form a space of dimension at most $1$.

This is the form of Schur's lemma that representation theory uses. It is the reason why the characters of the irreducible representations of a finite group over $\mathbb{C}$ are orthonormal. Volume 29 applies it to the category of finite dimensional representations.

The idea of the proof is short. An endomorphism $f$ of $X$ acts on the finite dimensional space $\mathrm{End}(X)$ by composition. Over an algebraically closed field, this action has an eigenvalue $c$. Then $f - c \cdot 1_X$ is not invertible. Schur's lemma of Section 2 says that it is then zero. Each hypothesis has a role, and the examples show what fails without it.

In the text $g \circ f$ is the textbook composite, and Mathlib writes `f ≫ g`. The dimension of a vector space $V$ over $k$ is $\operatorname{dim}_k V$.

### Definitions

The section uses the notions of earlier sections. A *$k$-linear category* is a preadditive category in which each $\mathrm{Hom}(X, Y)$ is a vector space over $k$, and composition is bilinear over $k$ (Chapter 1, Section 2). For each object $X$, the ring $\mathrm{End}(X)$ is then a $k$-algebra: the map $c \mapsto c \cdot 1_X$ is a ring homomorphism $k \to \mathrm{End}(X)$, and its image is central, since $(c \cdot 1_X) \circ f = c f = f \circ (c \cdot 1_X)$. An object $X$ is *simple* if a monomorphism into $X$ is an isomorphism exactly when it is nonzero (Section 2 of this chapter).

An element $a$ of a $k$-algebra $A$ has the *spectrum* $\{c \in k : a - c \cdot 1 \text{ is not a unit of } A\}$. For a matrix this is the set of its eigenvalues.

### Theorems and proofs

**Lemma (Spectrum in a finite dimensional algebra).** Let $k$ be an algebraically closed field and let $A \neq 0$ be a $k$-algebra of finite dimension. Then each $a \in A$ has a nonempty spectrum: there is $c \in k$ such that $a - c \cdot 1$ is not a unit of $A$.

*Proof.* Let $L_a : A \to A$ be the map $b \mapsto a b$. It is $k$-linear, since $a (b + b') = a b + a b'$ and $a (c b) = c (a b)$ in a $k$-algebra. The space $A$ is not zero and has finite dimension, and $k$ is algebraically closed. By the theorem on the existence of an eigenvalue (Volume 7, Chapter 5, Section 1), $L_a$ has an eigenvalue $c \in k$. So there is $b \neq 0$ with $a b = c b$, that is, $(a - c \cdot 1) b = 0$. Suppose that $a - c \cdot 1$ has an inverse $u$. Then $b = u (a - c \cdot 1) b = u \cdot 0 = 0$, which is false. So $a - c \cdot 1$ is not a unit. $\square$

**Theorem (Endomorphisms with the Schur property).** Let $k$ be an algebraically closed field, let $C$ be a $k$-linear category, and let $X$ be an object such that $\mathrm{End}(X)$ has finite dimension over $k$. Suppose that an endomorphism $f$ of $X$ is an isomorphism if and only if $f \neq 0$. Then $\operatorname{dim}_k \mathrm{End}(X) = 1$.

::: mathlib
`CategoryTheory.finrank_endomorphism_eq_one` · `Mathlib.CategoryTheory.Preadditive.Schur`

The statement `finrank 𝕜 (X ⟶ X) = 1` for a field `𝕜` with `IsAlgClosed 𝕜`, a category with `Linear 𝕜 C`, the hypothesis `∀ f : X ⟶ X, IsIso f ↔ f ≠ 0` as an explicit argument, and `FiniteDimensional 𝕜 (X ⟶ X)`. It asks for no kernels and no `Simple X`. This form serves the semisimple categories in the sense of Müger, where the hypothesis comes from a different source.

<?decl CategoryTheory.finrank_endomorphism_eq_one?>
:::

*Proof.* The identity $1_X$ is an isomorphism, so $1_X \neq 0$ by the hypothesis. Hence $\mathrm{End}(X) \neq 0$, and $\mathrm{End}(X)$ is a $k$-algebra of finite dimension. Let $f \in \mathrm{End}(X)$. By the lemma, there is $c \in k$ such that $f - c \cdot 1_X$ is not a unit of $\mathrm{End}(X)$. A unit of $\mathrm{End}(X)$ is an isomorphism $X \to X$, so $f - c \cdot 1_X$ is not an isomorphism. By the hypothesis, $f - c \cdot 1_X = 0$, so $f = c \cdot 1_X$. Thus the vector $1_X$ spans $\mathrm{End}(X)$. It is not zero, so $\{1_X\}$ is a basis, and $\operatorname{dim}_k \mathrm{End}(X) = 1$. $\square$

Mathlib follows this proof. It applies `spectrum.nonempty_of_isAlgClosed_of_finiteDimensional` to `End.of f`, the endomorphism seen as an element of the algebra `End X`, and then `finrank_eq_one` with the vector `𝟙 X`.

**Theorem (Schur's lemma for endomorphisms).** Let $k$ be an algebraically closed field and let $C$ be a $k$-linear category with kernels. Let $X$ be a simple object such that $\mathrm{End}(X)$ has finite dimension over $k$. Then $\operatorname{dim}_k \mathrm{End}(X) = 1$, and each endomorphism of $X$ is $c \cdot 1_X$ for a unique $c \in k$.

::: mathlib
`CategoryTheory.finrank_endomorphism_simple_eq_one` · `Mathlib.CategoryTheory.Preadditive.Schur`

The statement `finrank 𝕜 (X ⟶ X) = 1` under `[IsAlgClosed 𝕜] [Linear 𝕜 C] [HasKernels C] [Simple X] [FiniteDimensional 𝕜 (X ⟶ X)]`. The field `𝕜` is an explicit argument, because Lean cannot find it from the goal. The dimension is `Module.finrank`, which is $0$ for a space of infinite dimension, so the hypothesis of finite dimension is necessary for the statement to be true.

<?decl CategoryTheory.finrank_endomorphism_simple_eq_one?>
:::

*Proof.* It suffices to check the hypothesis of the previous theorem. Let $f : X \to X$. If $f \neq 0$, then $f$ is an isomorphism by Schur's lemma (part 3 of the theorem on simple objects in Section 2 of this chapter). This step uses the kernels of $C$. Conversely, let $f$ be an isomorphism, and suppose that $f = 0$. Then $1_X = f^{-1} \circ f = 0$. But $1_X$ is a monomorphism and an isomorphism, so it is nonzero by the definition of a simple object. So $f \neq 0$. The previous theorem gives $\operatorname{dim}_k \mathrm{End}(X) = 1$. Since $1_X \neq 0$, each element of a space of dimension $1$ is a unique multiple of $1_X$. $\square$

The second claim is the theorem `endomorphism_simple_eq_smul_id` of Section 2, which gives a proof through the subring $k[f]$. Each of the three hypotheses is needed. Without kernels, a nonzero endomorphism need not be an isomorphism. The quaternions below show that the field must be algebraically closed. The field $\mathbb{C}(t)$ below shows that $\mathrm{End}(X)$ must have finite dimension.

**Theorem (Morphisms between simple objects).** Let $k$ be an algebraically closed field and let $C$ be a $k$-linear category with kernels. Let $X$ and $Y$ be simple objects such that $\mathrm{End}(X)$ has finite dimension over $k$. Then $\mathrm{Hom}(X, Y)$ has dimension at most $1$ over $k$.

::: mathlib
`CategoryTheory.finrank_hom_simple_simple_le_one` · `Mathlib.CategoryTheory.Preadditive.Schur`

The statement `finrank 𝕜 (X ⟶ Y) ≤ 1` with `[FiniteDimensional 𝕜 (X ⟶ X)] [Simple X] [Simple Y]`. Only the endomorphisms of the source need finite dimension. The proof shows that each morphism is a multiple of one fixed morphism, so `X ⟶ Y` has finite dimension as a consequence.

<?decl CategoryTheory.finrank_hom_simple_simple_le_one?>
:::

*Proof.* If each morphism $X \to Y$ is zero, then $\mathrm{Hom}(X, Y) = 0$ has dimension $0$. Otherwise, choose $f : X \to Y$ with $f \neq 0$. By Schur's lemma of Section 2, $f$ is an isomorphism. Let $g : X \to Y$. Then $f^{-1} \circ g$ is an endomorphism of $X$. By the previous theorem, $f^{-1} \circ g = c \cdot 1_X$ for some $c \in k$. Compose with $f$ on the left: $g = f \circ (c \cdot 1_X) = c f$, by the $k$-bilinearity of composition. So $f$ spans $\mathrm{Hom}(X, Y)$, and its dimension is at most $1$. $\square$

**Corollary (Isomorphic and non-isomorphic simple objects).** In the situation of the theorem, suppose also that $\mathrm{Hom}(X, Y)$ has finite dimension. Then $\operatorname{dim}_k \mathrm{Hom}(X, Y) = 1$ if $X \cong Y$, and $\operatorname{dim}_k \mathrm{Hom}(X, Y) = 0$ if not.

*Proof.* Suppose that $f : X \to Y$ is an isomorphism. Then $f \neq 0$, by the argument for $1_X$ in the proof of Schur's lemma for endomorphisms. So the dimension is at least $1$, and the theorem gives exactly $1$. Conversely, if the dimension is $1$, there is a nonzero $f : X \to Y$. It is an isomorphism by Schur's lemma, so $X \cong Y$. The two cases are complementary, and the dimension is $0$ or $1$ by the theorem. $\square$

Mathlib states the two cases as `finrank_hom_simple_simple_eq_one_iff` and `finrank_hom_simple_simple_eq_zero_iff`. The case of non-isomorphic objects needs no closed field. Over each division ring, `finrank_hom_simple_simple_eq_zero_of_not_iso` gives dimension $0$, since each nonzero morphism is an isomorphism.

### Examples

**Example (Matrices acting on column vectors).** Let $k$ be a field, let $n \ge 1$, and let $C$ be the category of left modules over the matrix algebra $A = M_n(k)$. It is $k$-linear by the instance `ModuleCat.linearOverField`, and it is abelian, so it has kernels. Let $X = k^n$ with the action of $A$ by multiplication. First, $X$ is simple. Let $U \subseteq X$ be a nonzero submodule and choose $v \in U$ with $v \neq 0$. For each $w \in k^n$ there is a matrix $B$ with $B v = w$, so $w \in U$ and $U = X$. Next, let $\varphi : X \to X$ be $A$-linear, and let $E_{ij}$ be the matrix units, with $E_{ij} e_j = e_i$. From $E_{ii} e_i = e_i$ follows $\varphi(e_i) = E_{ii} \varphi(e_i)$, so $\varphi(e_i) = c_i e_i$ for some $c_i \in k$. From $E_{ij} e_j = e_i$ follows $c_i e_i = \varphi(e_i) = E_{ij} \varphi(e_j) = c_j e_i$, so $c_i = c_j$. Thus $\varphi = c \cdot 1_X$, and $\operatorname{dim}_k \mathrm{End}(X) = 1$. For $k = \mathbb{C}$ this is the conclusion of the theorem. This computation works over each field, because the simple module $k^n$ is special. The next example shows that the general theorem needs a closed field.

**Counterexample (The quaternions).** Let $\mathbb{H}$ be the real quaternions, with the basis $1, i, j, l$ over $\mathbb{R}$, where $l = i j$. The category of left $\mathbb{H}$-modules is $\mathbb{R}$-linear and has kernels. The module $X = \mathbb{H}$ is simple, since a nonzero left ideal contains a nonzero element $q$, and then also $q^{-1} q = 1$. Each $\mathbb{H}$-linear map $\varphi : \mathbb{H} \to \mathbb{H}$ is $x \mapsto x \varphi(1)$, the right multiplication by $\varphi(1)$, and each right multiplication is $\mathbb{H}$-linear. So $\mathrm{End}(X)$ has dimension $4$ over $\mathbb{R}$, not $1$. It is not even commutative, because right multiplication by $i$ and by $j$ do not commute. The field $\mathbb{R}$ is not algebraically closed, and the lemma fails: right multiplication by $i$ has no real eigenvalue, since $x i = c x$ with $x \neq 0$ gives $-x = x i i = c^2 x$.

**Counterexample (Endomorphisms of infinite dimension).** Let $K = \mathbb{C}(t)$ be the field of rational functions, and let $C$ be the category of $K$-modules. It is $\mathbb{C}$-linear and has kernels. The module $X = K$ is simple, since $K$ is a field. Its endomorphisms are the multiplications by elements of $K$, so $\mathrm{End}(X) \cong K$. The elements $1, t, t^2, \dots$ are linearly independent over $\mathbb{C}$, so $\mathrm{End}(X)$ has infinite dimension. The multiplication by $t$ is not $c \cdot 1_X$ for any $c \in \mathbb{C}$. Here the lemma fails: $t - c$ is a unit of $K$ for each $c \in \mathbb{C}$. The field $\mathbb{C}$ is algebraically closed, so only the hypothesis of finite dimension is missing. In Mathlib, `finrank ℂ (X ⟶ X)` is $0$ for this $X$.

**Example (Modules over a polynomial ring).** Let $C$ be the category of modules over $\mathbb{C}[x]$, and for $a \in \mathbb{C}$ let $S_a = \mathbb{C}$ with $x$ acting as multiplication by $a$. Each $S_a$ is simple, since it has dimension $1$ over $\mathbb{C}$. A morphism $\varphi : S_a \to S_b$ is a $\mathbb{C}$-linear map with $\varphi(x v) = x \varphi(v)$, that is, $a \varphi(v) = b \varphi(v)$. If $a \neq b$, then $\varphi = 0$, and $\operatorname{dim}_{\mathbb{C}} \mathrm{Hom}(S_a, S_b) = 0$. If $a = b$, each $\mathbb{C}$-linear map works, and the dimension is $1$. This agrees with the corollary: $S_a \cong S_b$ if and only if $a = b$.

### The library around it

The file `Preadditive.Schur` has two layers. The first layer needs only a preadditive category with kernels: `mono_of_ne_zero_from_simple`, `isIso_of_hom_simple`, `isIso_iff_ne_zero` and the instance `DivisionRing (End X)`. Section 2 of this chapter treats it. The second layer adds a field, and this section treats it. The theorem `finrank_hom_simple_simple` combines the two cases of the corollary into `if Nonempty (X ≅ Y) then 1 else 0`, under the hypothesis that all spaces of morphisms have finite dimension. The definition `fieldEndOfFiniteDimensional` makes `End X` a field, and it is not an instance because Lean cannot find the field `𝕜`.

The finite dimensional representations of a group form a linear category, and Volume 29 proves `FDRep.finrank_hom_simple_simple` from the results of this section. The eigenvalue in the lemma is the Mathlib theorem `Module.End.exists_eigenvalue` of Volume 7.

Common errors of a learner:

- The hypothesis is `FiniteDimensional 𝕜 (X ⟶ X)` on the type of morphisms, not on the type `End X`. The two types are different in Mathlib, and `End.linearEquiv` transfers the dimension.
- The test for an isomorphism between simple objects is `isIso_iff_ne_zero`. Its older name is deprecated, so use this one.
- `Module.finrank` gives $0$ for a space of infinite dimension. A goal `finrank 𝕜 V = 1` therefore implies finite dimension, but a bound `finrank 𝕜 V ≤ 1` does not.

### Exercises

1. (A) Let $k$ be algebraically closed and let $X$ be a simple object of a $k$-linear category with kernels, with $\mathrm{End}(X)$ of finite dimension. Show that $\mathrm{End}(X)$ is commutative, and that $c \mapsto c \cdot 1_X$ is an isomorphism of $k$-algebras $k \to \mathrm{End}(X)$.
2. (A) In the category of vector spaces over a field $k$, show that $X = k$ is simple and $Y = k \oplus k$ is not, and that $\operatorname{dim}_k \mathrm{Hom}(X, Y) = 2$. Explain which hypothesis of the theorem on morphisms between simple objects fails.
3. (B) Let the group $\mathbb{Z}/3$ act on $\mathbb{C}^3$ by the cyclic permutation of the coordinates. Show that the endomorphisms of this representation are the circulant matrices, that they form a space of dimension $3$, and conclude that the representation is not simple.
4. (B) Let $k$ be a field that is not algebraically closed, and let $p \in k[x]$ be an irreducible polynomial of degree $d \ge 2$. Show that $k[x]/(p)$ is a simple $k[x]$-module whose endomorphism algebra has dimension $d$ over $k$.
5. (C) Let $k$ be algebraically closed, and let $X_1, \dots, X_r$ be pairwise non-isomorphic simple objects of a $k$-linear abelian category, each with $\mathrm{End}(X_i)$ of finite dimension. Let $Y = X_1^{m_1} \oplus \cdots \oplus X_r^{m_r}$. Show that $\mathrm{End}(Y) \cong M_{m_1}(k) \times \cdots \times M_{m_r}(k)$ as $k$-algebras. *Hint:* write an endomorphism of $Y$ as a matrix of morphisms by Chapter 1, Section 1, and use the corollary.

### Notes and history

The result carries the name of Issai Schur, who used it in the theory of group representations. The textbooks of representation theory often call the statement of Section 2 the first form of Schur's lemma, and the statement $\mathrm{End}(X) = k$ over an algebraically closed field the second form. The proof by an eigenvalue is the usual proof in the textbooks of representation theory. The categorical form needs only the two properties that the proof uses: a nonzero endomorphism is invertible, and the endomorphisms form a finite dimensional algebra.

The Mathlib file is by Markus Himmel and Kim Morrison.

### Reference

<?reference?>
