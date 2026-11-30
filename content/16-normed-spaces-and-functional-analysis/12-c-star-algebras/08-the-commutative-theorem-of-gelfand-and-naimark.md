---
title: The commutative theorem of Gelfand and Naimark
kind: theory
modules:
  - Mathlib.Analysis.CStarAlgebra.GelfandDuality
explains:
  E3: [gelfandTransform_isometry, gelfandTransform_bijective]
  E2: [spectrum.gelfandTransform_eq, Ideal.toCharacterSpace, gelfandStarTransform, WeakDual.CharacterSpace.compContinuousMap, gelfandStarTransform_naturality, WeakDual.CharacterSpace.homeoEval_naturality]
  E1: auto
lower:
  spectrum.gelfandTransform_eq: "a step of the theorem for each commutative complex Banach algebra, with a short proof from the theorem of Gelfand and Mazur"
  Ideal.toCharacterSpace: "the construction of a character from a maximal ideal, used in the proof of spectrum.gelfandTransform_eq"
  gelfandStarTransform: "the bundled form of gelfandTransform_isometry and gelfandTransform_bijective as a star algebra equivalence"
  WeakDual.CharacterSpace.compContinuousMap: "the action of the character space on star homomorphisms, a direct construction by composition"
  gelfandStarTransform_naturality: "a naturality square that holds by the definitions after evaluation at a character"
  WeakDual.CharacterSpace.homeoEval_naturality: "a naturality square for the evaluation homeomorphism that holds by the definitions after evaluation at a point"
families: []
requires: [V07, V13, V16.C01, V16.C02, V16.C06, V16.C09]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The commutative theorem of Gelfand and Naimark

### Overview

Section 5 of this chapter lists the library on Gelfand duality. This section proves the main theorem behind it. Let $A$ be a commutative unital C*-algebra, and let $X$ be its character space, the set of nonzero multiplicative linear functionals $A \to \mathbb{C}$ with the weak star topology. The Gelfand transform sends $a \in A$ to the function $\hat a(\varphi) = \varphi(a)$ on $X$. The theorem says that $a \mapsto \hat a$ is an isometric star isomorphism of $A$ onto $C(X)$.

So each commutative unital C*-algebra is an algebra of continuous functions on a compact Hausdorff space. The space is unique up to homeomorphism, since the character space of $C(X)$ is $X$ again. Together, these facts say that commutative unital C*-algebras and compact Hausdorff spaces are the same objects seen from two sides, with the arrows reversed. This is Gelfand duality.

The proof combines four results of earlier chapters: the theorem of Gelfand and Mazur, which gives the characters; the formula for the norm of a normal element of Section 7; the real spectrum of a self-adjoint element, also from Section 7; and the theorem of Stone and Weierstrass of Volume 13.

### Definitions

Let $A$ be a commutative complex Banach algebra with a unit. A *character* of $A$ is an algebra homomorphism $\varphi : A \to \mathbb{C}$ with $\varphi(1) = 1$. Each character is continuous with $\|\varphi\| \le 1$, and the set $X_A$ of characters is a compact Hausdorff space in the weak star topology. Chapter 9 proves these facts.

The *Gelfand transform* is the map $\Gamma : A \to C(X_A)$, $\Gamma(a) = \hat a$, with $\hat a(\varphi) = \varphi(a)$. It is an algebra homomorphism, since the operations of $C(X_A)$ are pointwise, and $\|\hat a\|_\infty \le \|a\|$.

A star homomorphism $\psi : A \to B$ between commutative unital C*-algebras gives the map $\psi^* : X_B \to X_A$, $\psi^*(\varphi) = \varphi \circ \psi$. It is continuous, since each evaluation $\varphi \mapsto \varphi(\psi(a))$ is continuous. In the other direction, a continuous map $f : X \to Y$ between compact Hausdorff spaces gives the star homomorphism $f^* : C(Y) \to C(X)$, $g \mapsto g \circ f$. Each point $x \in X$ gives the character $\operatorname{ev}_x(g) = g(x)$ of $C(X)$, and $x \mapsto \operatorname{ev}_x$ is a homeomorphism of $X$ onto $X_{C(X)}$.

In Lean, the character space is `WeakDual.characterSpace ℂ A`, and the transform is `WeakDual.gelfandTransform ℂ A`. The map $\psi^*$ is `WeakDual.CharacterSpace.compContinuousMap`, with `WeakDual.CharacterSpace.compContinuousMap_id` and `WeakDual.CharacterSpace.compContinuousMap_comp` for the identity and the composition. The map $f^*$ is `ContinuousMap.compStarAlgHom'`, and the evaluation homeomorphism is `WeakDual.CharacterSpace.homeoEval`.

### Theorems and proofs

**Lemma 1 (the spectrum is the range).** Let $A$ be a commutative complex Banach algebra with a unit, and let $a \in A$. Then $\lambda \in \sigma(a)$ if and only if $\varphi(a) = \lambda$ for some character $\varphi$. So $\sigma(a) = \hat a(X_A) = \sigma(\hat a)$.

*Proof.* If $\varphi(a) = \lambda$, then $\varphi(a - \lambda) = 0$, so $a - \lambda$ has no inverse: if $b(a - \lambda) = 1$, then $\varphi(b) \cdot 0 = 1$, which is impossible. Conversely, let $a - \lambda$ have no inverse. Then the ideal $(a - \lambda) A$ is proper, so it is contained in a maximal ideal $M$, by the lemma of Zorn. A maximal ideal of a Banach algebra is closed, since its closure is a proper ideal: the open ball of radius $1$ around $1$ consists of invertible elements. So $A/M$ is a Banach algebra and a field. By the theorem of Gelfand and Mazur, $A/M = \mathbb{C}$. The quotient map is a character $\varphi$ with kernel $M$, and $\varphi(a - \lambda) = 0$. The spectrum of a function in $C(X_A)$ is its range, which gives the last equality. $\square$

In Lean, the character of a maximal ideal is `Ideal.toCharacterSpace`, with `Ideal.toCharacterSpace_apply_eq_zero_of_mem` for its kernel, and the closedness is `Ideal.IsMaximal.closure_eq`. The lemma is `WeakDual.CharacterSpace.mem_spectrum_iff_exists`, and the equality of spectra is `spectrum.gelfandTransform_eq`, with `ContinuousMap.spectrum_eq_range` for the spectrum in $C(X)$.

From here on, $A$ is a commutative unital C*-algebra and $X = X_A$.

**Lemma 2 (characters preserve the star).** For each character $\varphi$ of $A$ and each $a \in A$, $\varphi(a^*) = \overline{\varphi(a)}$. So $\widehat{a^*} = \overline{\hat a}$.

*Proof.* Let $b$ be self-adjoint. By Lemma 1, $\varphi(b) \in \sigma(b)$, and $\sigma(b) \subseteq \mathbb{R}$ by Lemma 3 of Section 7. So $\varphi(b)$ is real. Write $a = b + i c$ with $b = (a + a^*)/2$ and $c = (a - a^*)/(2i)$, both self-adjoint. Then $a^* = b - i c$, and $\varphi(a^*) = \varphi(b) - i \varphi(c) = \overline{\varphi(b) + i \varphi(c)} = \overline{\varphi(a)}$. $\square$

In Lean, the lemma is `gelfandTransform_map_star`, and the instance `WeakDual.Complex.instStarHomClass` gives the star property for all characters.

**Theorem 3 (the transform is an isometry).** For each $a \in A$, $\|\hat a\|_\infty = \|a\|$. So $\Gamma$ is an isometry: $\|\hat a - \hat b\|_\infty = \|a - b\|$.

*Proof.* By Lemma 1, $\|\hat a\|_\infty = \sup_{\varphi \in X} |\varphi(a)| = \sup \{|\lambda| : \lambda \in \sigma(a)\} = r(a)$. Since $A$ is commutative, $a$ commutes with $a^*$, so $a$ is normal. By Theorem 1 of Section 7, $r(a) = \|a\|$. For the second statement, apply the first one to $a - b$, since $\Gamma$ is linear. $\square$

::: mathlib
`gelfandTransform_isometry` · `Mathlib.Analysis.CStarAlgebra.GelfandDuality`

The statement is `Isometry (gelfandTransform ℂ A)` for `A` with `CommCStarAlgebra A`, a commutative unital C*-algebra. The proof computes the norm of the transform as the spectral radius with `spectrum.gelfandTransform_eq` and closes with `IsStarNormal.spectralRadius_eq_nnNorm`.

<?decl gelfandTransform_isometry?>
:::

**Theorem 4 (the transform is bijective).** The map $\Gamma : A \to C(X)$ is a bijection. So it is an isometric star isomorphism.

*Proof.* An isometry is injective. For surjectivity, let $R = \Gamma(A)$ be the range. It is a subalgebra of $C(X)$, and it is closed under complex conjugation by Lemma 2. It contains the constant functions, since $\hat 1 = 1$. It separates the points of $X$: if $\varphi \ne \psi$ are two characters, then $\varphi(a) \ne \psi(a)$ for some $a$, that is $\hat a(\varphi) \ne \hat a(\psi)$. The space $X$ is compact and Hausdorff. By the theorem of Stone and Weierstrass for complex functions, $R$ is dense in $C(X)$.

The range is also closed. Let $\hat a_n \to g$ in $C(X)$. Then $(\hat a_n)$ is a Cauchy sequence, and by Theorem 3, $(a_n)$ is a Cauchy sequence in $A$. Since $A$ is complete, $a_n \to a$, and then $\hat a_n \to \hat a$, so $g = \hat a \in R$. A dense closed subset is the whole space, so $R = C(X)$. $\square$

::: mathlib
`gelfandTransform_bijective` · `Mathlib.Analysis.CStarAlgebra.GelfandDuality`

The statement is `Function.Bijective (gelfandTransform ℂ A)` for `CommCStarAlgebra A`. The proof of density uses `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`, the star form of the theorem of Stone and Weierstrass, applied to the range as a star subalgebra. The bundled result is `gelfandStarTransform A`, a star algebra equivalence `A ≃⋆ₐ[ℂ] C(characterSpace ℂ A, ℂ)`.

<?decl gelfandTransform_bijective?>
:::

**Proposition 5 (naturality).** Let $\psi : A \to B$ be a unital star homomorphism between commutative unital C*-algebras. Then $\Gamma_B(\psi(a)) = \Gamma_A(a) \circ \psi^*$ for each $a \in A$. Let $f : X \to Y$ be a continuous map between compact Hausdorff spaces. Then $\operatorname{ev}_{f(x)} = f^{**}(\operatorname{ev}_x)$, where $f^{**} = (f^*)^* : X_{C(X)} \to X_{C(Y)}$.

*Proof.* For a character $\varphi$ of $B$, $\Gamma_B(\psi(a))(\varphi) = \varphi(\psi(a)) = (\varphi \circ \psi)(a) = \Gamma_A(a)(\psi^* \varphi)$. For a point $x \in X$ and $g \in C(Y)$, $f^{**}(\operatorname{ev}_x)(g) = \operatorname{ev}_x(g \circ f) = g(f(x)) = \operatorname{ev}_{f(x)}(g)$. $\square$

In Lean, the two squares are `gelfandStarTransform_naturality` and `WeakDual.CharacterSpace.homeoEval_naturality`, as equalities of composites of star homomorphisms and of continuous maps. With Theorems 3 and 4, they say that $A \mapsto X_A$ and $X \mapsto C(X)$ are inverse to each other up to natural isomorphisms.

### Examples

**Example 1 (continuous functions).** Let $A = C(X)$ for a compact Hausdorff space $X$. The characters are the evaluations $\operatorname{ev}_x$, and the Gelfand transform of $g$ is $g \circ \operatorname{ev}^{-1}$. So the theorem returns $C(X)$ itself, up to the homeomorphism $x \mapsto \operatorname{ev}_x$. For $X = [0, 1]$ and $g(t) = t$, the spectrum of $g$ is $[0, 1]$, the range of $g$, as Lemma 1 says.

**Example 2 (a finite product).** Let $A = \mathbb{C}^n$ with the pointwise operations, the conjugation and the sup norm. A character is determined by its values on the idempotents $e_1, \dots, e_n$. These values are $0$ or $1$, and $e_i e_j = 0$ for $i \ne j$ with $\sum e_i = 1$, so exactly one value is $1$. So the characters are the $n$ coordinate projections, $X$ has $n$ points, and $C(X) = \mathbb{C}^n$. The transform is the identity map.

**Example 3 (a normal matrix).** Let $a \in M_n(\mathbb{C})$ be normal, and let $A$ be the algebra of polynomials in $a$ and $a^*$. This algebra is commutative and closed, since it has finite dimension. A character is determined by its value at $a$, which is an eigenvalue of $a$ by Lemma 1. So $X$ is the set of eigenvalues, and the theorem says that $A$ is isomorphic to the functions on the eigenvalues. This is the spectral theorem for normal matrices: $a = \sum_\lambda \lambda p_\lambda$, where $p_\lambda$ is the element of $A$ whose transform is the indicator of $\{\lambda\}$.

**Example 4 (a Banach algebra that is not a C*-algebra).** Let $A = \mathbb{C}^2$ with the product $(x_1, x_2)(y_1, y_2) = (x_1 y_1, x_1 y_2 + x_2 y_1)$, which is $\mathbb{C}[t]/(t^2)$. With the norm $|x_1| + |x_2|$, it is a commutative Banach algebra. Its only character is $(x_1, x_2) \mapsto x_1$, since a character must send the nilpotent $(0, 1)$ to $0$. So the transform of $(0, 1)$ is $0$, and the transform is not injective. Theorem 3 needs the C*-identity.

### The library around it

The file `Mathlib.Analysis.CStarAlgebra.GelfandDuality` also has `WeakDual.CharacterSpace.compContinuousMap_id` and `WeakDual.CharacterSpace.compContinuousMap_comp`, which make the character space a contravariant functor. The theorem of Stone and Weierstrass is in `Mathlib.Topology.ContinuousMap.StoneWeierstrass`, and Volume 13 proves it. The character spaces of Banach algebras are in `Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace`, with `WeakDual.CharacterSpace.ext_ker` for the fact that a character is determined by its kernel. Section 2 applies the theorem of this section to the closed star subalgebra generated by one normal element.

### Exercises

1. (A) Show that a character of a commutative unital C*-algebra has norm $1$.
2. (A) Find the character space of $A = \mathbb{C}^2$ with the sup norm, and compute the transform of $(1, i)$.
3. (A) Show with Lemma 1 that the spectrum of $g \in C(X)$ is the range of $g$.
4. (B) Show that if the Gelfand transform of a commutative unital Banach algebra is injective, then the algebra has no nonzero nilpotent element. Check this against Example 4.
5. (B) Let $X$ and $Y$ be compact Hausdorff spaces with $C(X)$ and $C(Y)$ isomorphic as star algebras. Show that $X$ and $Y$ are homeomorphic, with Proposition 5.
6. (B) Show that a self-adjoint element $a$ of a commutative unital C*-algebra with $\sigma(a) \subseteq [0, \infty)$ is a square $b^2$ with $b$ self-adjoint, with Theorem 4.
7. (C) Let $A$ be a commutative unital C*-algebra generated by one element $a$ as a closed star subalgebra. Show that $\varphi \mapsto \varphi(a)$ is a homeomorphism of $X_A$ onto $\sigma(a)$.

### Notes and history

Gelfand and Naimark proved the theorem for commutative algebras together with the representation of each C*-algebra as an algebra of operators on a Hilbert space. The commutative case is the starting point of the continuous functional calculus and of noncommutative topology, where a noncommutative C*-algebra plays the role of a space that does not exist. The duality extends to commutative C*-algebras with no unit, which correspond to locally compact Hausdorff spaces through the algebra $C_0(X)$ of functions that vanish at infinity.

### Reference

<?reference?>
