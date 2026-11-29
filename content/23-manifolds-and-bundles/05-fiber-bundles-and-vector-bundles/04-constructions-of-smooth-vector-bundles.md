---
title: Constructions of smooth vector bundles
kind: theory
modules:
  - Mathlib.Geometry.Manifold.VectorBundle.Basic
  - Mathlib.Geometry.Manifold.VectorBundle.Hom
  - Mathlib.Geometry.Manifold.VectorBundle.Pullback
  - Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
  - Mathlib.Topology.VectorBundle.Basic
explains:
  E3: [Bundle.Trivial.contMDiffVectorBundle, Bundle.Prod.contMDiffVectorBundle, ContMDiffVectorBundle.continuousLinearMap, ContMDiffVectorBundle.pullback]
  E2: [contMDiffOn_continuousLinearMapCoordChange, Bundle.ContinuousLinearMap.vectorPrebundle.isContMDiff, VectorPrebundle.contMDiffVectorBundle, ContMDiffAt.clm_bundle_apply, ContMDiff.clm_bundle_apply, ContMDiffVectorBundle.of_le, ContinuousLinearMap.inCoordinates]
  E1: auto
lower:
  ContinuousLinearMap.inCoordinates: "a technical device of the Hom bundle: a map between two fibers read in the trivializations at two base points, used in contMDiffAt_hom_bundle"
families: []
requires: [V23.C02, V23.C03, V16.C02, V17.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Constructions of smooth vector bundles

### Overview

Section 2 builds new vector bundles from old ones: the trivial bundle, the Whitney sum, the bundle of continuous linear maps and the pullback. Section 3 defines when a vector bundle over a manifold is smooth: its coordinate changes must be $C^n$ maps from the base into the normed space $L(F, F)$. This section proves that the four constructions keep this property. Each proof computes the coordinate changes of the new bundle from those of the old bundles, and shows that they are $C^n$.

The four results are instances in Mathlib, so a construction such as the bundle of bilinear forms on the tangent bundle is a smooth vector bundle without a proof by the user. The next section uses this for Riemannian metrics.

### Definitions

Let $\Bbbk$ be a nontrivially normed field, $n \in \mathbb{N} \cup \{\infty, \omega\}$, and $B$ a manifold with model with corners $I_B$ on $E_B$. All vector bundles are over $\Bbbk$, with normed spaces as model fibers. For a vector bundle $E$ with fiber $F$ and two trivializations $e, e'$ of its atlas, with base sets $U, U'$, write $g_{e e'} : U \cap U' \to L(F, F)$ for the coordinate change of Section 2. The bundle $E$ is a $C^n$ vector bundle if all $g_{e e'}$ are $C^n$ on $U \cap U'$, as in Section 3.

The four bundles are those of Section 2. Their atlases are as follows.

1. The trivial bundle $B \times F$ has one trivialization, the identity, with base set $B$.
2. For bundles $E_1, E_2$ with fibers $F_1, F_2$, the Whitney sum $E_1 \oplus E_2$ has the fibers $E_{1,b} \times E_{2,b}$ and the model fiber $F_1 \times F_2$. Its atlas consists of the products $e_1 \times e_2$ of trivializations of the two atlases, with base set $U_1 \cap U_2$, and $(e_1 \times e_2)_b(v, w) = (e_{1,b} v, e_{2,b} w)$.
3. The Hom bundle $\mathrm{Hom}(E_1, E_2)$ has the fibers $L(E_{1,b}, E_{2,b})$ and the model fiber $L(F_1, F_2)$. Its atlas consists of one trivialization for each pair $e_1, e_2$, which sends $T$ to $e_{2,b} \circ T \circ e_{1,b}^{-1}$ on $U_1 \cap U_2$.
4. For a map $f : B' \to B$, the pullback $f^*E$ has the fibers $(f^*E)_{b'} = E_{f(b')}$ and the model fiber $F$. Its atlas consists of the pullbacks $f^*e$, with base set $f^{-1}(U)$ and $(f^*e)_{b'} = e_{f(b')}$.

These bundles are smooth vector bundles in the sense of Section 3 when the theorems below apply. With the instances of Mathlib, the smooth structure needs no new definition: the classes of Section 3 apply to them at once.

**Definition (A fiberwise map in coordinates).** Let $x_0, x \in B$ and $y_0, y \in B'$. Let $e_1$ be the trivialization of $E_1$ at $x_0$ and $e_2$ the trivialization of $E_2$ at $y_0$. For a continuous linear map $\phi : E_{1,x} \to E_{2,y}$, its form in coordinates is $e_{2,y} \circ \phi \circ e_{1,x}^\ast : F_1 \to F_2$, with the fiber maps of Section 2. If $x$ is in the base set of $e_1$ and $y$ in the base set of $e_2$, it is the conjugate $e_{2,y} \circ \phi \circ e_{1,x}^{-1}$. This is how the Hom bundle trivialization above acts on $\phi$.

::: mathlib
`ContinuousLinearMap.inCoordinates` · `Mathlib.Topology.VectorBundle.Basic`

Mathlib defines `ContinuousLinearMap.inCoordinates F E F' E' x₀ x y₀ y ϕ` with `Bundle.Trivialization.continuousLinearMapAt` and `Bundle.Trivialization.symmL`, so it has a value for all points. `ContinuousLinearMap.inCoordinates_eq` gives the conjugate form on the base sets.

<?decl ContinuousLinearMap.inCoordinates?>
:::

### Theorems and proofs

**Theorem (Trivial bundle).** For every manifold $B$ and every normed space $F$, the trivial bundle $B \times F$ is a $C^n$ vector bundle.

*Proof.* The atlas has the identity $e$ as its only trivialization, so the only coordinate change is $g_{e e}$, and $g_{e e}(b) = \mathrm{id}_F$ for every $b \in B$. A constant map from a manifold into a normed space is $C^n$ by Chapter 3. $\square$

::: mathlib
`Bundle.Trivial.contMDiffVectorBundle` · `Mathlib.Geometry.Manifold.VectorBundle.Basic`

`Bundle.Trivial.contMDiffVectorBundle` is an instance `ContMDiffVectorBundle n F (Bundle.Trivial B F) IB`. Its proof shows that every trivialization of the atlas is `Bundle.Trivial.trivialization B F` and that the coordinate change is constant. It holds for every `n` and every charted space `B`, without the class `IsManifold`.

<?decl Bundle.Trivial.contMDiffVectorBundle?>
<?decl Bundle.Trivial.trivialization?>
:::

**Theorem (Whitney sum).** Let $B$ be a $C^n$ manifold and $E_1, E_2$ two $C^n$ vector bundles over $B$. Then $E_1 \oplus E_2$ is a $C^n$ vector bundle.

*Proof.* Let $e_1 \times e_2$ and $e_1' \times e_2'$ be two trivializations of the atlas, and let $b$ lie in the four base sets. For $(x, y) \in F_1 \times F_2$,
$$(e_1' \times e_2')_b \bigl((e_1 \times e_2)_b^{-1}(x, y)\bigr) = \bigl(e_{1,b}' e_{1,b}^{-1} x,\ e_{2,b}' e_{2,b}^{-1} y\bigr) = \bigl(g_{e_1 e_1'}(b) x,\ g_{e_2 e_2'}(b) y\bigr).$$
So the coordinate change is $b \mapsto P(g_{e_1 e_1'}(b), g_{e_2 e_2'}(b))$, where $P : L(F_1, F_1) \times L(F_2, F_2) \to L(F_1 \times F_2, F_1 \times F_2)$ sends $(A, C)$ to $(x, y) \mapsto (Ax, Cy)$. The map $P$ is linear, and $\|P(A, C)\| \le \max(\|A\|, \|C\|)$ for the norm of the product, so $P$ is continuous linear and hence $C^\infty$. The two coordinate changes $g_{e_1 e_1'}$ and $g_{e_2 e_2'}$ are $C^n$ on the intersection of the base sets, by hypothesis. A map into a product of normed spaces is $C^n$ if both components are, and the composite of a $C^n$ map with a continuous linear map is $C^n$ (Chapter 3). $\square$

::: mathlib
`Bundle.Prod.contMDiffVectorBundle` · `Mathlib.Geometry.Manifold.VectorBundle.Basic`

`Bundle.Prod.contMDiffVectorBundle` is an instance `ContMDiffVectorBundle n (F₁ × F₂) (E₁ ×ᵇ E₂) IB`, where `E₁ ×ᵇ E₂` is the family of products of fibers. It asks `IsManifold IB n B` and the class `ContMDiffVectorBundle` for both bundles. The proof writes the coordinate change with `Bundle.Trivialization.coordChangeL_prod` and applies `ContMDiffOn.clm_prodMap`, which is the map $P$ of the proof.

<?decl Bundle.Prod.contMDiffVectorBundle?>
<?decl Bundle.Trivialization.coordChangeL_prod?>
<?decl ContMDiffOn.clm_prodMap?>
:::

**Theorem (Hom bundle).** Let $E_1, E_2$ be $C^n$ vector bundles over $B$, and assume that the fibers of $E_2$ are topological additive groups with continuous scalar multiplication. Then $\mathrm{Hom}(E_1, E_2)$ is a $C^n$ vector bundle with fiber $L(F_1, F_2)$.

*Proof.* By Section 2, on the intersection $W$ of the four base sets of $e_1, e_1', e_2, e_2'$, the coordinate change of the Hom bundle is
$$\Phi(b) : T \mapsto g_{e_2 e_2'}(b) \circ T \circ g_{e_1' e_1}(b).$$
Let $Q : L(F_2, F_2) \times L(F_1, F_1) \to L(L(F_1, F_2), L(F_1, F_2))$ send $(A, C)$ to the map $T \mapsto A \circ T \circ C$. Then $Q$ is bilinear, and $\|A \circ T \circ C\| \le \|A\| \|T\| \|C\|$ gives $\|Q(A, C)\| \le \|A\| \|C\|$. So $Q$ is a continuous bilinear map, and it is $C^\infty$ by Volume 17, Chapter 4. Now $\Phi = Q \circ (g_{e_2 e_2'}, g_{e_1' e_1})$ on $W$. Both coordinate changes are $C^n$ on $W$, by hypothesis on $E_1$ and $E_2$. So the pair is $C^n$ on $W$ as a map into the product, and its composite with $Q$ is $C^n$ on $W$. $\square$

::: mathlib
`ContMDiffVectorBundle.continuousLinearMap` · `Mathlib.Geometry.Manifold.VectorBundle.Hom`

`ContMDiffVectorBundle.continuousLinearMap` is an instance `ContMDiffVectorBundle n (F₁ →L[𝕜] F₂) (fun b ↦ E₁ b →L[𝕜] E₂ b) IB`. Mathlib builds the Hom bundle from a `VectorPrebundle`, as in Section 2. The lemma `contMDiffOn_continuousLinearMapCoordChange` is the smoothness of $\Phi$, proved with `ContMDiffOn.cle_arrowCongr`, the smooth form of $Q$ for continuous linear equivalences. The instance `Bundle.ContinuousLinearMap.vectorPrebundle.isContMDiff` and the theorem `VectorPrebundle.contMDiffVectorBundle` turn it into the class. The instance covers only linear maps over the identity of $\Bbbk$: a semilinear map such as complex conjugation is not $\mathbb{C}$-differentiable.

<?decl ContMDiffVectorBundle.continuousLinearMap?>
<?decl contMDiffOn_continuousLinearMapCoordChange?>
<?decl Bundle.ContinuousLinearMap.vectorPrebundle.isContMDiff?>
<?decl VectorPrebundle.contMDiffVectorBundle?>
:::

**Theorem (Pullback).** Let $B'$ be a manifold, $E$ a $C^n$ vector bundle over $B$ and $f : B' \to B$ a $C^n$ map. Then $f^*E$ is a $C^n$ vector bundle over $B'$.

*Proof.* Let $f^*e$ and $f^*e'$ be two trivializations of the atlas of $f^*E$. For $b' \in f^{-1}(U \cap U')$ and $x \in F$,
$$(f^*e')_{b'} \bigl((f^*e)_{b'}^{-1} x\bigr) = e'_{f(b')} e_{f(b')}^{-1} x = g_{e e'}(f(b')) x.$$
So the coordinate change of $f^*E$ is $g_{e e'} \circ f$ on $f^{-1}(U \cap U')$, and $f$ maps this set into $U \cap U'$. The map $g_{e e'}$ is $C^n$ on $U \cap U'$, and $f$ is $C^n$. A composite of $C^n$ maps is $C^n$ on the set where the inner map takes values in the domain of the outer map (Chapter 3). $\square$

::: mathlib
`ContMDiffVectorBundle.pullback` · `Mathlib.Geometry.Manifold.VectorBundle.Pullback`

`ContMDiffVectorBundle.pullback` is an instance `ContMDiffVectorBundle n F (f *ᵖ E) IB'`. Here `f` is a bundled map `ContMDiffMap IB' IB B' B n`, written `C^n⟮IB', B'; IB, B⟯`, and not a function with a separate proof of smoothness: an instance can only depend on data that typeclass inference can see. The topological vector bundle `f *ᵖ E` is `VectorBundle.pullback` of Section 2, with the trivializations `Bundle.Trivialization.pullback`.

<?decl ContMDiffVectorBundle.pullback?>
<?decl ContMDiffMap?>
<?decl Bundle.Trivialization.pullback?>
:::

The four proofs use only the formulas for the coordinate changes and the rules of Chapter 3 for $C^n$ maps into normed spaces. The class `IsManifold` enters only for the Whitney sum, where Mathlib uses it for the rule on products.

### Examples

**Example (The cotangent bundle).** Let $M$ be a $C^{n+1}$ manifold with model $I$ on $E$. By Section 3 the tangent bundle $TM$ is a $C^n$ vector bundle, and $M \times \Bbbk$ is a $C^n$ vector bundle by the first theorem. So the Hom bundle $T^*M = \mathrm{Hom}(TM, M \times \Bbbk)$ is a $C^n$ vector bundle with fiber $L(E, \Bbbk)$. Its fiber at $x$ is the dual space of $T_xM$. For $M = \mathbb{R}^m$ with the trivial model, all coordinate changes of $TM$ are the identity, so all coordinate changes of $T^*M$ are the identity too.

**Example (The bundle of bilinear forms).** Apply the Hom bundle twice: $\mathrm{Hom}(TM, \mathrm{Hom}(TM, M \times \mathbb{R}))$ has the fibers $L(T_xM, L(T_xM, \mathbb{R}))$, the continuous bilinear forms on $T_xM$. It is a $C^n$ vector bundle over a $C^{n+1}$ real manifold $M$. A Riemannian metric of class $C^n$ is a $C^n$ section of this bundle whose values are inner products. This is the definition of the next section.

**Example (Vector fields along a curve).** Let $\gamma : \mathbb{R} \to M$ be $C^n$, where $M$ is a $C^{n+1}$ manifold. The pullback $\gamma^*TM$ is a $C^n$ vector bundle over $\mathbb{R}$ whose fiber at $t$ is $T_{\gamma(t)}M$. A section of it is a choice of a tangent vector at $\gamma(t)$ for each $t$, for example the velocity $t \mapsto D\gamma(t)(1)$. Over the circle $S^1$ with the stereographic charts of Chapter 2, the coordinate change of $TS^1$ at $u$ is multiplication by $-1/u^2$, by Section 3. For a curve $\gamma$ that stays in the domain of both charts, the coordinate change of $\gamma^*TS^1$ at $t$ is multiplication by $-1/\gamma_N(t)^2$, where $\gamma_N(t)$ is the coordinate of $\gamma(t)$ in the chart from the north pole.

**Example (The Whitney sum of the tangent bundle with itself).** The bundle $TM \oplus TM$ has the fibers $T_xM \times T_xM$. If the coordinate change of $TM$ is $g(x)$, the coordinate change of the sum is $(v, w) \mapsto (g(x) v, g(x) w)$. For $M = S^1$ this is multiplication by $-1/u^2$ on both components.

**Counterexample (A pullback along a continuous map).** Let $E$ be the bundle over $\mathbb{R}$ with total space $\mathbb{R} \times \mathbb{R}$ and two trivializations with base set $\mathbb{R}$: the identity $e$ and $e'(b, v) = (b, \operatorname{exp}(b) v)$. The coordinate change $g_{e e'}(b)$ is multiplication by $\operatorname{exp}(b)$, which is $C^\infty$, so $E$ is a $C^\infty$ vector bundle. Let $f(t) = |t|$. Then the coordinate change of $f^*E$ is multiplication by $\operatorname{exp}(|t|)$, which is not differentiable at $t = 0$. So $f^*E$ is a topological vector bundle but not a $C^1$ vector bundle, and the hypothesis on $f$ in the theorem on pullbacks is needed.

### The library around it

The instance `VectorBundleCore.instContMDiffVectorBundle` of Section 3 is the fifth construction: a vector bundle core with $C^n$ transition functions gives a $C^n$ vector bundle. `ContMDiffVectorBundle.of_le` lowers the order of smoothness. The bundle of continuous alternating maps has the instance `ContMDiffVectorBundle.continuousAlternatingMap`, with the same proof as the Hom bundle.

::: mathlib
`ContMDiffAt.clm_bundle_apply` · `Mathlib.Geometry.Manifold.VectorBundle.Hom`

The Hom bundle is useful with the lemmas on sections. `ContMDiffAt.clm_bundle_apply` says that if $\phi$ is a $C^n$ section of $\mathrm{Hom}(E_1, E_2)$ and $v$ a $C^n$ section of $E_1$, then $b \mapsto \phi(b)(v(b))$ is a $C^n$ section of $E_2$. `ContMDiff.clm_bundle_apply` is the global form, and `contMDiffAt_hom_bundle` is the criterion of Section 3 for maps into the total space of the Hom bundle. For a map $f$ into this total space and a point $x_0$, it reads each value $f(x)$ with `ContinuousLinearMap.inCoordinates`, in the trivializations at the base point of $f(x_0)$.

<?decl ContMDiffAt.clm_bundle_apply?>
<?decl ContMDiff.clm_bundle_apply?>
<?decl contMDiffAt_hom_bundle?>
<?decl ContMDiffVectorBundle.of_le?>
:::

Common errors of a learner:

- Giving `ContMDiffVectorBundle.pullback` a function with a separate proof `ContMDiff I I' n f`. The instance needs the bundled map in `C^n⟮IB', B'; IB, B⟯`.
- Forgetting the hypotheses on the fibers of `E₂` for the Hom bundle. Each `E₂ b` must be a topological additive group with continuous scalar multiplication.
- Expecting the bundle of semilinear maps to be smooth. Only the linear case has an instance.

### Exercises

1. (A) Show that the coordinate change of the trivial bundle $B \times F$ is constant. Use it to explain why `Bundle.Trivial.contMDiffVectorBundle` holds for every $n$, also $n = \omega$.
2. (A) Let $E_1 = B \times F_1$ and $E_2 = B \times F_2$ be trivial. Show that $E_1 \oplus E_2$ is the trivial bundle $B \times (F_1 \times F_2)$, and compare the result with `Bundle.Prod.contMDiffVectorBundle`.
3. (B) Prove that the map $P$ in the proof for the Whitney sum satisfies $\|P(A, C)\| = \max(\|A\|, \|C\|)$, with the maximum norm on $F_1 \times F_2$.
4. (B) Let $E$ be a $C^n$ vector bundle with fiber $F$. Compute the coordinate changes of the dual bundle $\mathrm{Hom}(E, B \times \Bbbk)$, and deduce from `ContMDiffVectorBundle.continuousLinearMap` that it is $C^n$. Hint: the first theorem gives the second bundle.
5. (B) Let $f : B' \to B$ and $h : B'' \to B'$ be $C^n$ maps. Show that $h^*(f^*E)$ and $(f \circ h)^*E$ have the same fibers and the same coordinate changes. Then explain why `ContMDiffVectorBundle.pullback` applied twice gives the same smoothness as applied once to $f \circ h$.
6. (B) Let $\phi$ be a $C^n$ section of $\mathrm{Hom}(E_1, E_2)$ and $v$ a $C^n$ section of $E_1$. Prove that $b \mapsto \phi(b) v(b)$ is a $C^n$ section of $E_2$. Hint: in trivializations it is the composite of a $C^n$ map into $L(F_1, F_2) \times F_1$ with the evaluation, which is continuous bilinear.
7. (B) Let $E$ be a vector bundle with fiber $\Bbbk$, such as the Möbius line bundle of Section 1. Show that every coordinate change of $\mathrm{Hom}(E, E)$ is the identity of $L(\Bbbk, \Bbbk)$, and deduce that $\mathrm{Hom}(E, E)$ has a nowhere zero $C^n$ section when $E$ is $C^n$. Hint: $a T a^{-1} = T$ for scalars $a \neq 0$ and $T$.
8. (C) Let $f : B' \to \mathbb{R}^m$ be continuous, where $B'$ is a manifold and $\mathbb{R}^m$ has the trivial model. Assume that $f^*E$ is a $C^\infty$ vector bundle for every $C^\infty$ vector bundle $E$ over $\mathbb{R}^m$. Prove that $f$ is $C^\infty$. Hint: for a linear form $\lambda$, take for $E$ the bundle with the trivializations $e$ and $e'(b, v) = (b, \operatorname{exp}(\lambda(b)) v)$, as in the counterexample.

### Notes and history

The four constructions are the standard operations on vector bundles of topology and differential geometry. In Mathlib they are instances, so that the smoothness of a bundle built from the tangent bundle comes from typeclass inference. The headers of `Mathlib.Geometry.Manifold.VectorBundle.Basic` and `Mathlib.Geometry.Manifold.VectorBundle.Pullback` name Floris van Doorn and Heather Macbeth as authors, and that of `Mathlib.Geometry.Manifold.VectorBundle.Hom` names Floris van Doorn.

### Reference

<?reference?>
