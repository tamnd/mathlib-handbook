---
title: Abelian extensions and two-cocycles
kind: theory
modules:
  - Mathlib.Algebra.Lie.Extension
explains:
  E3: []
  E2: [LieAlgebra.IsExtension.extension, LieAlgebra.ofTwoCocycle, LieAlgebra.Extension.ofTwoCocycle, LieAlgebra.Extension.ringModuleOf, LieAlgebra.Extension.oneCochainOfTwoSplitting]
  E1: auto
lower:
  LieAlgebra.IsExtension.extension: "a packaging step: it turns the class LieAlgebra.IsExtension on two morphisms into the bundled structure LieAlgebra.Extension"
  LieAlgebra.ofTwoCocycle: "the carrier of the construction LieAlgebra.Extension.ofTwoCocycle, a type synonym of L times M with the bracket sheared by a two-cocycle"
  LieAlgebra.Extension.ofTwoCocycle: "the construction half of the correspondence between abelian extensions and two-cocycles, whose other half is LieAlgebra.Extension.twoCocycleOf"
  LieAlgebra.Extension.ringModuleOf: "the action of the quotient on an abelian kernel, the input that LieAlgebra.Extension.twoCocycleOf needs to state the cocycle condition"
  LieAlgebra.Extension.oneCochainOfTwoSplitting: "the difference of two linear sections, the cochain of LieAlgebra.Extension.d₁₂_oneCochainOfTwoSplitting"
families: []
requires: [V07.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Abelian extensions and two-cocycles

### Overview

Section 3 defined an extension of a Lie algebra $L$ by a Lie algebra $M$: a Lie algebra $E$ with an injective morphism $i : M \to E$ and a surjective morphism $p : E \to L$ such that $\ker p = i(M)$. A semidirect product is an extension with a section that is a morphism. This section treats the next case: extensions whose kernel $M$ is abelian, with no condition on the sections.

The results fit together as follows. First, an abelian kernel is a module over the quotient $L$: an element of $L$ acts on $M$ by the bracket with any lift. Second, a section $s : L \to E$ that is only linear measures its failure to be a morphism by the map $c_s(x, y) = [s x, s y] - s[x, y]$, and this map is a two-cocycle for the action. Third, each two-cocycle $c$ gives back an extension, the module $L \times M$ with a bracket that is sheared by $c$. Fourth, two linear sections give cocycles that differ by a coboundary, and cocycles that differ by a coboundary give isomorphic extensions. So the abelian extensions with a linear section and a given action are controlled by two-cocycles up to coboundaries, that is, by the second cohomology of $L$ with values in $M$.

In the whole section $R$ is a commutative ring, $L$ is a Lie algebra over $R$, and $M$ is an $R$-module with the structure of a Lie module over $L$. The action is $x \cdot m = [x, m]$. When $M$ is the kernel of an extension, $M$ is also a Lie algebra, and it is abelian.

### Definitions

**Definition (Cochains and differentials).** A one-cochain is a linear map $f : L \to M$. A two-cochain is a bilinear map $c : L \times L \to M$ with $c(x, x) = 0$ for all $x$. The differentials are
$$d_{12} f(x, y) = x \cdot f(y) - y \cdot f(x) - f([x, y]),$$
$$d_{23} c(x, y, z) = x \cdot c(y, z) - y \cdot c(x, z) + z \cdot c(x, y) - c([x, y], z) + c([x, z], y) - c([y, z], x).$$
A two-cocycle is a two-cochain with $d_{23} c = 0$. A two-coboundary is a two-cochain of the form $d_{12} f$. The identity $d_{23} \circ d_{12} = 0$ says that each coboundary is a cocycle.

**Definition (Bundled extension).** A bundled extension of $L$ by $M$ is the data of a Lie algebra $E$ with morphisms $i : M \to E$ and $p : E \to L$ that form an extension. A pair of morphisms with the extension property gives a bundled extension, with the middle algebra as $E$. The bundled form is the one to use when the middle algebra is part of the result, as in the next definition.

**Definition (The extension of a two-cocycle).** Let $c$ be a two-cocycle. The module $L \times M$ with the bracket
$$[(x, m), (y, n)] = \big([x, y], \ c(x, y) + x \cdot n - y \cdot m\big)$$
is a Lie algebra $L \times_c M$. If $M$ is an abelian Lie algebra, the maps $m \mapsto (0, m)$ and $(x, m) \mapsto x$ make $L \times_c M$ an extension of $L$ by $M$.

**Definition (The action on an abelian kernel).** Let $E$ be an extension of $L$ by an abelian Lie algebra $M$, and identify $M$ with the ideal $i(M) = \ker p$. For $x \in L$ and $m \in M$, set $x \cdot m = [\tilde x, m]$, where $\tilde x \in E$ is any element with $p(\tilde x) = x$. This is the action of the quotient on the kernel.

**Definition (The cocycle of a section).** Let $E$ be an extension of $L$ by an abelian $M$ and let $s : L \to E$ be a linear map with $p \circ s = \mathrm{id}$. The cocycle of $s$ is $c_s(x, y) = [s x, s y] - s[x, y]$, read in $M$.

**Definition (The cochain of two sections).** For two linear sections $s_1, s_2$ of the same extension, the one-cochain of the pair is $f(x) = s_1 x - s_2 x$, read in $M$. It lies in $M$ because $p(s_1 x - s_2 x) = x - x = 0$.

### Theorems and proofs

**Proposition (The sheared bracket is a Lie bracket).** For each two-cocycle $c$, the bracket of $L \times_c M$ is bilinear, alternating and satisfies the Jacobi identity.

*Proof.* The bracket is bilinear because $c$ and the action are bilinear. For $X = (x, m)$, the second component of $[X, X]$ is $c(x, x) + x \cdot m - x \cdot m = 0$. For the Jacobi identity, take $X = (x, m)$, $Y = (y, n)$, $Z = (z, q)$, and sum $[X, [Y, Z]]$ over the cyclic permutations. The first component is the cyclic sum of $[x, [y, z]]$, which is $0$ by the Jacobi identity of $L$. In the second component, the terms that contain $q$ are $x \cdot (y \cdot q) - y \cdot (x \cdot q) - [x, y] \cdot q$, which is $0$ by the module rule, and the same holds for $m$ and $n$. The terms that contain $c$ are
$$c(x, [y, z]) + c(y, [z, x]) + c(z, [x, y]) + x \cdot c(y, z) + y \cdot c(z, x) + z \cdot c(x, y),$$
and since $c$ is alternating this sum is $d_{23} c(x, y, z)$, which is $0$. $\square$

**Proposition (The cocycle extension).** If $M$ is abelian, then $i(m) = (0, m)$ is an injective morphism, $p(x, m) = x$ is a surjective morphism, and $\ker p = i(M)$.

*Proof.* The bracket of $(0, m)$ and $(0, n)$ is $(0, c(0, 0) + 0 - 0) = (0, 0)$, and $[m, n] = 0$ in $M$, so $i$ is a morphism. The first component of the bracket is $[x, y]$, so $p$ is a morphism. Both maps are linear, $i$ is injective, $p$ is surjective, and $\ker p = 0 \times M = i(M)$. $\square$

**Proposition (The kernel is a module over the quotient).** Let $E$ be an extension of $L$ by an abelian $M$. The action $x \cdot m = [\tilde x, m]$ does not depend on the lift $\tilde x$, and it makes $M$ a Lie module over $L$.

*Proof.* The kernel $\ker p$ is an ideal, so $[\tilde x, m] \in M$. Two lifts of $x$ differ by an element $k \in \ker p = M$, and $[k, m] = 0$ because $M$ is abelian, so the action is well defined. It is bilinear, because the sum of lifts is a lift of the sum. The element $[\tilde x, \tilde y]$ is a lift of $[x, y]$, so the Jacobi identity in $E$ gives $[x, y] \cdot m = x \cdot (y \cdot m) - y \cdot (x \cdot m)$. $\square$

**Proposition (The action of a cocycle extension).** For an abelian $M$ with an action of $L$ and a two-cocycle $c$, the action of $L$ on the kernel of $L \times_c M$ is the given action.

*Proof.* The element $(x, 0)$ is a lift of $x$. Its bracket with $(0, m)$ is $([x, 0], c(x, 0) + x \cdot m - 0 \cdot 0) = (0, x \cdot m)$. $\square$

**Theorem (The cocycle of a section).** Let $E$ be an extension of $L$ by an abelian $M$, with the action of the quotient, and let $s$ be a linear section. Then $c_s$ takes values in $M$, and it is a two-cocycle.

*Proof.* The map $p$ is a morphism and $p \circ s = \mathrm{id}$, so $p(c_s(x, y)) = [x, y] - [x, y] = 0$. The map $c_s$ is bilinear and $c_s(x, x) = 0$. Expand $d_{23} c_s(x, y, z)$ with $u \cdot m = [s u, m]$. The terms $-[s x, s[y, z]]$ and $-[s[y, z], s x]$ cancel, and so do the two other pairs of this kind. The terms $[s x, [s y, s z]] - [s y, [s x, s z]] + [s z, [s x, s y]]$ add up to $0$ by the Jacobi identity in $E$. The remaining terms are $s$ of $[[x, y], z] - [[x, z], y] + [[y, z], x]$, which is $0$ by the Jacobi identity in $L$. $\square$

**Theorem (Change of section).** Let $s_1, s_2$ be two linear sections and $f = s_1 - s_2$ their one-cochain. Then
$$d_{12} f = c_{s_1} - c_{s_2}.$$

*Proof.* Write $s_1 x = s_2 x + f(x)$. Then
$$[s_1 x, s_1 y] - [s_2 x, s_2 y] = [s_2 x, f(y)] + [f(x), s_2 y] + [f(x), f(y)].$$
The last term is $0$ because $M$ is abelian, and the first two terms are $x \cdot f(y) - y \cdot f(x)$. Subtract $s_1[x, y] - s_2[x, y] = f([x, y])$ to get $d_{12} f(x, y)$. $\square$

**Proposition (Every extension with a linear section is a cocycle extension).** Let $s$ be a linear section of an extension $E$ of $L$ by an abelian $M$. Then $(x, m) \mapsto s x + m$ is an isomorphism $L \times_{c_s} M \to E$ that is compatible with the inclusions and the projections.

*Proof.* The map is linear, and it is bijective because each $e \in E$ is $s(p e) + (e - s(p e))$ in a unique way with the second term in $M$. For the bracket, $[s x + m, s y + n] = [s x, s y] + [s x, n] - [s y, m] + [m, n]$. The last term is $0$, and the other terms are $s[x, y] + c_s(x, y) + x \cdot n - y \cdot m$, which is the image of the sheared bracket. $\square$

**Proposition (Cohomologous cocycles).** If $c' = c + d_{12} f$, then $\varphi(x, m) = (x, m - f(x))$ is an isomorphism $L \times_c M \to L \times_{c'} M$ that is the identity on $M$ and on the quotient.

*Proof.* The map is linear with inverse $(x, m) \mapsto (x, m + f(x))$. The first components of $\varphi[X, Y]$ and $[\varphi X, \varphi Y]$ are both $[x, y]$. The second component of $[\varphi X, \varphi Y]$ is
$$c(x, y) + x \cdot f(y) - y \cdot f(x) - f([x, y]) + x \cdot (n - f(y)) - y \cdot (m - f(x)),$$
which simplifies to $c(x, y) - f([x, y]) + x \cdot n - y \cdot m$, the second component of $\varphi[X, Y]$. $\square$

**Corollary (Split extensions).** An extension of $L$ by an abelian $M$ with a linear section $s$ has a section that is a morphism if and only if $c_s$ is a coboundary.

*Proof.* A section $s'$ is a morphism if and only if $c_{s'} = 0$. If $s'$ is such a section, the change of section gives $c_s = d_{12}(s - s')$. If $c_s = d_{12} f$, then $s' = s - f$ is a linear section with $c_{s'} = c_s - d_{12} f = 0$ by the same theorem. $\square$

### Examples

**Example (The Heisenberg algebra).** Let $L = R^2$ be abelian with basis $x, y$, let $M = R$ with the trivial action, and let $c(a x + b y, a' x + b' y) = a b' - b a'$. Each term of $d_{23} c$ contains either an action, which is $0$, or a bracket in $L$, which is $0$, so $c$ is a cocycle. In $L \times_c M$ the bracket of $(x, 0)$ and $(y, 0)$ is $(0, 1)$, and $(0, 1)$ is central, so $L \times_c M$ is the Heisenberg algebra of Section 3. A coboundary here is $d_{12} f(u, v) = -f([u, v]) = 0$, so $c$ is not a coboundary, and the extension has no section that is a morphism.

**Example (A one-dimensional quotient).** Let $L = R x$. A two-cochain satisfies $c(a x, b x) = a b \, c(x, x) = 0$, so the only two-cochain is $0$. By the last two results, each extension of $L$ by an abelian $M$ with a linear section is isomorphic to $L \times_0 M$, which is the semidirect product of Section 3 for the action of $x$ on $M$.

**Example (Alternating forms as cocycles).** Let $L = R^n$ be abelian and $M = R$ trivial. As in the first example, every alternating bilinear form is a two-cocycle and $0$ is the only coboundary. So the central extensions of $R^n$ by $R$ of this kind are given by the alternating forms on $R^n$, and two different forms are never cohomologous.

### The library around it

::: mathlib
`LieAlgebra.ofTwoCocycle` · `Mathlib.Algebra.Lie.Extension`

`LieAlgebra.ofTwoCocycle c` is a structure with one field `carrier : L × M`, for `c : LieModule.Cohomology.twoCocycle R L M`. The equivalence `LieAlgebra.ofProd c` transfers the module structure from the product, and `bracket_ofTwoCocycle` is the formula of the definition. `LieAlgebra.LieEquiv.ofCoboundary` is the isomorphism of the proposition on cohomologous cocycles.

<?decl LieAlgebra.ofTwoCocycle?>
:::

::: mathlib
`LieAlgebra.Extension.ofTwoCocycle` · `Mathlib.Algebra.Lie.Extension`

`LieAlgebra.Extension.ofTwoCocycle c : LieAlgebra.Extension R M L` is the cocycle extension, for an abelian `M` with an action of `L`. `ofTwoCocycle_incl_apply` and `ofTwoCocycle_proj_apply` give the two maps. `LieAlgebra.IsExtension.extension h` builds an `Extension` from `h : IsExtension i p`, and `LieAlgebra.isExtension_of_surjective` makes a surjective morphism into an extension by its kernel.

<?decl LieAlgebra.Extension.ofTwoCocycle?>
:::

::: mathlib
`LieAlgebra.Extension.ringModuleOf` · `Mathlib.Algebra.Lie.Extension`

`E.ringModuleOf : LieRingModule L M` is the action on an abelian kernel, and `lieModuleOf` adds the compatibility with scalars. `E.toKer : M ≃ₗ⁅R⁆ E.proj.ker` identifies the kernel, and `ringModuleOf_bracket_proj` is the formula $p(z) \cdot y = [z, y]$. `Extension.twoCocycleOf hs` is the cocycle of a section with `hs : Function.LeftInverse E.proj s`, `oneCochainOfTwoSplitting hs₁ hs₂` is the cochain of two sections, and `d₁₂_oneCochainOfTwoSplitting` is the theorem on the change of section.

<?decl LieAlgebra.Extension.ringModuleOf?>
:::

- `LieModule.Cohomology.mem_twoCocycle_iff`: a two-cochain is a cocycle if and only if its image under `d₂₃` is $0$.
- `LieModule.Cohomology.d₂₃_comp_d₁₂`: the composite of the two differentials is $0$.
- `LieModule.Cohomology.mem_twoCocycle_iff_of_trivial`: for a trivial module, the cocycle condition is $c(x, [y, z]) = c([x, y], z) + c(y, [x, z])$.

Common errors of a learner: The first error is the order of the arguments. `IsExtension i p` has `i : N →ₗ⁅R⁆ L` and `p : L →ₗ⁅R⁆ M`, but in `Extension R M L` the kernel comes first and the quotient last. The second error is to expect `ringModuleOf` to be an instance. It is a definition, because one type `M` can be the kernel of several extensions with different actions, so it must be put in place with `letI`. The third error concerns signs: the module docstring states that its sign convention for differentials is opposite to that of Chevalley and Eilenberg, so a formula from a textbook can differ by a sign from the formulas here.

### Exercises

1. (A) Let $M$ be trivial and let $\varphi : L \to M$ be linear. Show that $c(x, y) = \varphi([x, y])$ is a coboundary. Hint: compute $d_{12}(-\varphi)$.
2. (A) Show that if a linear section $s$ is a morphism, then $c_s = 0$, and that the converse also holds.
3. (A) In $L \times_c M$ with a trivial $M$, show that each element $(0, m)$ is central.
4. (B) Show that $L \times_0 M$, for an abelian $M$, is isomorphic to the semidirect product of Section 3 with $\psi(x)(m) = x \cdot m$. Hint: each linear map of an abelian Lie algebra is a derivation.
5. (B) Let $L$ be abelian and $M$ trivial. Show that every two-cochain is a cocycle, and that the cocycle extension for $c$ is abelian if and only if $c = 0$.
6. (C) Let $E$ be an extension of $L$ by an abelian $M$ with a linear section $s$. Show that the action of $L$ on $M$ and the class of $c_s$ modulo coboundaries do not depend on $s$, and that two extensions with the same action and the same class are isomorphic by a map that is the identity on $M$ and on $L$. Hint: use the change of section and the two propositions before the corollary.

### Notes and history

The cohomology of Lie algebras with values in a module is the Chevalley-Eilenberg cohomology. Its second group classifies the abelian extensions with a given action, and its first group classifies the derivations modulo the inner ones. For a semisimple Lie algebra over a field of characteristic $0$, the second lemma of Whitehead says that the second cohomology with values in a finite-dimensional module is $0$, and this gives the Levi decomposition. The library does not yet have the equivalence of extensions or the full classification theorem: the module docstring lists central extensions and equivalences as work to do.

The Mathlib file `Mathlib.Algebra.Lie.Extension` is by Scott Carnahan, read from its header.

### Reference

<?reference?>
