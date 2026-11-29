---
title: Closed manifolds, holomorphic maps and singular manifolds
kind: theory
modules:
  - Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
  - Mathlib.Geometry.Manifold.Complex
  - Mathlib.Geometry.Manifold.Bordism
explains:
  E3: [MDifferentiable.exists_eq_const_of_compactSpace]
  E2: [BoundarylessManifold.isInteriorPoint, ModelWithCorners.Boundaryless.boundary_eq_empty, ModelWithCorners.Boundaryless.of_boundary_eq_empty, ModelWithCorners.interior_open, ModelWithCorners.boundary_open, ModelWithCorners.BoundarylessManifold.open, ModelWithCorners.BoundarylessManifold.prod, MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv, IsLocalDiffeomorphAt.isInteriorPoint_iff, MDifferentiable.isLocallyConstant, SingularManifold.map, SingularManifold.comap, SingularManifold.empty, SingularManifold.toPUnit, SingularManifold.sum, SingularManifold.prod]
  E1: auto
lower:
  BoundarylessManifold.isInteriorPoint: "the field of the class BoundarylessManifold, used to prove ModelWithCorners.interior_eq_univ"
  ModelWithCorners.Boundaryless.boundary_eq_empty: "one direction of ModelWithCorners.Boundaryless.iff_boundary_eq_empty"
  ModelWithCorners.Boundaryless.of_boundary_eq_empty: "the other direction of ModelWithCorners.Boundaryless.iff_boundary_eq_empty"
  ModelWithCorners.interior_open: "the set form of ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val for an open subset"
  ModelWithCorners.boundary_open: "the complement form of ModelWithCorners.interior_open"
  ModelWithCorners.BoundarylessManifold.open: "an instance that follows at once from ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val"
  ModelWithCorners.BoundarylessManifold.prod: "an instance that follows at once from ModelWithCorners.boundary_prod"
  MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv: "the manifold form of DifferentiableAt.mem_interior_convex_of_surjective_fderiv, with the argument of ModelWithCorners.isInteriorPoint_iff_of_mem_atlas"
  IsLocalDiffeomorphAt.isInteriorPoint_iff: "a corollary of MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv for the map and its local inverse"
  MDifferentiable.isLocallyConstant: "a variant of the main result MDifferentiable.exists_eq_const_of_compactSpace, on the connected components"
  SingularManifold.map: "a constructor of SingularManifold that composes the map, described by SingularManifold.map_f"
  SingularManifold.comap: "a constructor of SingularManifold that composes with a map into the manifold, described by SingularManifold.comap_f"
  SingularManifold.empty: "a constructor of SingularManifold on an empty manifold, through ModelWithCorners.BoundarylessManifold.of_empty"
  SingularManifold.toPUnit: "a constructor of SingularManifold with a constant map, a variant of SingularManifold.refl"
  SingularManifold.sum: "a constructor of SingularManifold built from IsManifold.disjointUnion, described by SingularManifold.sum_f"
  SingularManifold.prod: "a constructor of SingularManifold built from IsManifold.prod and ModelWithCorners.BoundarylessManifold.prod"
families: []
requires: [V23.C01, V13, V16.C01, V16.C05, V17.C01, V17.C04, V19.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closed manifolds, holomorphic maps and singular manifolds

### Overview

On a compact complex manifold without boundary, every holomorphic map into a complex normed space is locally constant, and it is constant if the manifold is connected: this is the maximum modulus principle, carried to manifolds through the extended charts. In bordism theory, a closed manifold, compact and without boundary, with a continuous map to a space $X$ is a singular manifold on $X$. This section proves the facts on manifolds without boundary that both uses need, then the theorem on holomorphic maps, and builds the first singular manifolds.

### Definitions

Fix a field $\mathbb{K}$, a model $I : H \to E$ and a charted space $M$ over $H$, with the interior $\mathrm{int}\, M$ and the boundary $\partial M$ of Section 3.

**Definition (Closed manifold).** A *closed manifold* is a $C^n$ manifold $M$ that is compact and boundaryless for $I$.

The interval $[0, 1]$ is compact but not closed in this sense, since its boundary is $\{0, 1\}$. The sphere of Section 5 is a closed manifold.

Now let $\mathbb{K} = \mathbb{C}$, let $E$ and $F$ be complex normed spaces, and let $I : H \to E$ be a boundaryless model, so that $\mathrm{range}\, I = E$. Let $M$ be a $C^1$ manifold with the model $I$, and give $F$ the trivial model $\mathrm{id}_F$, so that the extended chart of $F$ at each point is the identity.

**Definition (Holomorphic map).** A map $f : M \to F$ is *holomorphic at $x$* if $f$ is continuous at $x$ and $f \circ \hat\varphi_x^{-1}$ is complex differentiable at $\hat\varphi_x(x)$. It is *holomorphic on $U$* if it is holomorphic at every point of $U$, and *holomorphic* if it is holomorphic at every point of $M$.

Chapter 4 defines the same notion for a general target, as the property `MDifferentiable`. Since $\mathrm{range}\, I = E$, no derivative within a set is needed. Sums of holomorphic maps and constants are holomorphic, since this is true in each chart.

Now let $\mathbb{K} = \mathbb{R}$, let $E$ be a finite dimensional real normed space with a model $I : H \to E$, let $k$ be an order of smoothness and let $X$ be a topological space.

**Definition (Singular manifold).** A *singular manifold* on $X$ is a pair $(M, f)$ of a closed $C^k$ manifold $M$ with the model $I$ and a continuous map $f : M \to X$.

The word singular comes from singular homology, where a singular chain is a continuous map of a simplex into $X$.

**Definition (Constructions on singular manifolds).** Let $s = (M, f)$ and $t = (M', f')$ be singular manifolds on $X$ with the model $I$.

1. The *image* of $s$ under a continuous map $\psi : X \to Y$ is $(M, \psi \circ f)$.
2. The *pullback* of $s$ along a continuous map $\psi : N \to M$ from a closed $C^k$ manifold $N$ is $(N, f \circ \psi)$.
3. The *empty singular manifold* is an empty $C^k$ manifold with its only map.
4. A closed $C^k$ manifold $M$ gives $(M, *)$ on the one point space.
5. The *sum* of $s$ and $t$ is $(M \sqcup M', f \sqcup f')$, with $f$ on $M$ and $f'$ on $M'$.
6. If $X$ is the one point space and $t$ has a model $I'$, the *product* is $(M \times M', *)$, with the model $I \times I'$.

The image will give the functoriality of the bordism groups, the sum their addition, the empty singular manifold the zero, and the product the multiplication of the bordism ring.

### Theorems and proofs

The first facts hold for every model and need no smoothness.

**Proposition (Boundaryless manifolds).** $M$ is boundaryless if and only if $\partial M = \emptyset$. In that case every point of $M$ is an interior point.

*Proof.* By Section 3, each point of $M$ is an interior point or a boundary point, and not both. So every point is an interior point exactly when no point is a boundary point. The second claim is the definition. $\square$

::: mathlib
`ModelWithCorners.Boundaryless.boundary_eq_empty` · `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`

`BoundarylessManifold.isInteriorPoint` is the field of the class `BoundarylessManifold I M`. `ModelWithCorners.Boundaryless.boundary_eq_empty` and `ModelWithCorners.Boundaryless.of_boundary_eq_empty` are the two directions of `ModelWithCorners.Boundaryless.iff_boundary_eq_empty` of Section 3.

<?decl ModelWithCorners.Boundaryless.boundary_eq_empty?>
<?decl ModelWithCorners.Boundaryless.of_boundary_eq_empty?>
:::

**Proposition (Open subsets).** Let $U \subseteq M$ be open, with the charted space structure of Chapter 1, Section 2. Then $\mathrm{int}\, U = U \cap \mathrm{int}\, M$ and $\partial U = U \cap \partial M$. If $M$ is boundaryless, then $U$ is boundaryless.

*Proof.* Let $x \in U$ and $z = \hat\varphi_x(x)$. The preferred chart of $U$ at $x$ is the restriction of $\varphi_x$ to $U \cap \varphi_x.\mathrm{source}$, so its extended chart has the value $z$ at $x$ and the target $T_U = \hat\varphi_x(U \cap \varphi_x.\mathrm{source})$, a subset of the target $T$ of $\hat\varphi_x$. So $z \in \mathrm{int}\, T_U$ implies $z \in \mathrm{int}\, T$. Conversely, let $z \in \mathrm{int}\, T$, so that $z \in \mathrm{int}(\mathrm{range}\, I)$. By Section 2, Theorem (Neighbourhoods in extended charts), $T_U$ is a neighbourhood of $z$ within $\mathrm{range}\, I$, so $T_U \supseteq W \cap \mathrm{range}\, I$ for an open $W \ni z$, and the open set $W \cap \mathrm{int}(\mathrm{range}\, I)$ lies in $T_U$ and contains $z$. The rest follows by taking complements in $U$. $\square$

::: mathlib
`ModelWithCorners.interior_open` · `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`

For `u : TopologicalSpace.Opens M`, `ModelWithCorners.interior_open` says `I.interior u = (↑) ⁻¹' I.interior M`, and `ModelWithCorners.boundary_open` is the same for `I.boundary`. Both come from `ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val`. The instance `ModelWithCorners.BoundarylessManifold.open` gives `BoundarylessManifold I u`.

<?decl ModelWithCorners.interior_open?>
<?decl ModelWithCorners.boundary_open?>
<?decl ModelWithCorners.BoundarylessManifold.open?>
:::

**Proposition (Products).** Let $M$ be boundaryless for $I$ and $N$ boundaryless for $J$. Then $M \times N$ is boundaryless for $I \times J$.

*Proof.* By Section 3, Proposition (Products), $\partial(M \times N) = (\partial M \times N) \cup (M \times \partial N)$. Both parts are empty, since $\partial M = \emptyset$ and $\partial N = \emptyset$ by the first proposition. So $\partial(M \times N) = \emptyset$, and the first proposition applies again. $\square$

- `ModelWithCorners.BoundarylessManifold.prod`: the instance `BoundarylessManifold (I.prod J) (M × N)`. If only $N$ is boundaryless, `ModelWithCorners.boundary_of_boundaryless_right` gives $\partial(M \times N) = \partial M \times N$.

Let $N$ be a charted space with a model $I' : H' \to E'$. For $f : M \to N$, the derivative $Df(x) : E \to E'$ of Chapter 4 (`mfderiv`) is the derivative of $f_x = \hat\psi_{f(x)} \circ f \circ \hat\varphi_x^{-1}$ within $\mathrm{range}\, I$ at $\hat\varphi_x(x)$.

**Proposition (A surjective derivative keeps interior points).** Let $f : M \to N$ be differentiable at an interior point $x$ of $M$, with a surjective derivative $Df(x)$. Then $f(x)$ is an interior point of $N$.

*Proof.* If $\mathbb{K}$ is not $\mathbb{R}$ or $\mathbb{C}$, then $\mathrm{range}\, I' = E'$ by Section 1, and every point of $N$ is interior. Otherwise regard $E$ and $E'$ as real normed spaces. Let $z = \hat\varphi_x(x)$. As $z$ is in the interior of the target, $\mathrm{range}\, I$ is a neighbourhood of $z$, so $f_x$ is differentiable at $z$ with the derivative $Df(x)$. Since $f$ is continuous at $x$, the set $u$ of points of the target that $\hat\varphi_x^{-1}$ maps into $f^{-1}(\psi_{f(x)}.\mathrm{source})$ is a neighbourhood of $z$ (Section 2, Theorem (Neighbourhoods in extended charts)), and $f_x(u) \subseteq \mathrm{range}\, I'$, a closed convex set with nonempty interior. Section 3, Lemma (A surjective derivative into a convex set) gives $f_x(z) \in \mathrm{int}(\mathrm{range}\, I')$, and the end of the proof of the theorem of Section 3 on the independence of the chart shows that $f_x(z)$ is in the interior of the target of $\hat\psi_{f(x)}$. $\square$

**Corollary (Local diffeomorphisms).** Let $n \ge 1$ and let $f : M \to N$ be a $C^n$ local diffeomorphism at $x$. Then $x$ is an interior point of $M$ if and only if $f(x)$ is an interior point of $N$. So $f(x) \in \partial N$ if and only if $x \in \partial M$.

*Proof.* By Chapter 3, Section 3, $f$ has a local inverse $g$ near $f(x)$, which is a $C^n$ local diffeomorphism at $f(x)$ with $g(f(x)) = x$. Both maps are differentiable, and by the chain rule of Chapter 4 the derivative $Dg(f(x))$ is the inverse of $Df(x)$. So both derivatives are surjective. The proposition applied to $f$ at $x$ gives one direction, and applied to $g$ at $f(x)$ gives the other. $\square$

::: mathlib
`MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv` · `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary`

The proposition asks for `MDifferentiableAt I I' f x`, `Function.Surjective (mfderiv I I' f x)` and `I.IsInteriorPoint x`, and needs no manifold structure. The corollary is `IsLocalDiffeomorphAt.isInteriorPoint_iff`, under `n ≠ 0`, and `IsLocalDiffeomorphAt.isBoundaryPoint_iff` is the form for boundary points.

<?decl MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv?>
<?decl IsLocalDiffeomorphAt.isInteriorPoint_iff?>
:::

From now on, $I$ is a boundaryless model over $\mathbb{C}$ and $M$ is a $C^1$ manifold with the model $I$.

**Lemma (Holomorphic maps in one chart).** Let $f : M \to F$ be holomorphic and $c \in M$. The target $T$ of $\hat\varphi_c$ is an open subset of $E$, and $f \circ \hat\varphi_c^{-1}$ is complex differentiable at every point of $T$.

*Proof.* Since $I$ is boundaryless, $T$ is open by Section 2, Theorem (Neighbourhoods in extended charts). Let $y \in T$ and $z = \hat\varphi_c^{-1}(y)$, a point of $\varphi_c.\mathrm{source}$. The change of charts $\Phi = \hat\varphi_z \circ \hat\varphi_c^{-1}$ has the source $S = T \cap (\hat\varphi_c^{-1})^{-1}(\varphi_z.\mathrm{source})$, an open set that contains $y$, and on $S$ the map $f \circ \hat\varphi_c^{-1}$ is equal to $(f \circ \hat\varphi_z^{-1}) \circ \Phi$. By Section 2, Theorem (Smoothness of extended changes of charts), $\Phi$ is $C^1$ over $\mathbb{C}$ on $S$, so it is complex differentiable at $y$. As $\Phi(y) = \hat\varphi_z(z)$, the map $f \circ \hat\varphi_z^{-1}$ is complex differentiable at $\Phi(y)$, and the chain rule of Volume 17, Chapter 1 gives the claim. $\square$

**Lemma (Local maximum of the norm on a normed space).** Let $U \subseteq E$ be open, let $g : U \to F$ be complex differentiable, and let $\|g\|$ have a local maximum at $c \in U$. Then $\|g(y)\| = \|g(c)\|$ for all $y$ in a neighbourhood of $c$.

*Proof.* If $g(c) = 0$, then $\|g(y)\| \le 0$ near $c$. Otherwise, by the theorem of Hahn and Banach (Volume 16, Chapter 5), there is a continuous linear form $\lambda : F \to \mathbb{C}$ with $\|\lambda\| = 1$ and $\lambda(g(c)) = \|g(c)\|$. The map $h = \lambda \circ g$ is complex differentiable, and $|h(y)| \le \|g(y)\| \le \|g(c)\| = h(c)$ near $c$. By Volume 19, Chapter 3, Section 2, Theorem (Local maximum on a normed space), $h(y) = h(c)$ near $c$. Then $\|g(c)\| = h(y) \le \|g(y)\| \le \|g(c)\|$ near $c$. $\square$

**Lemma (Local maximum of the norm on a manifold).** Let $f : M \to F$ be holomorphic, and let $\|f\|$ have a local maximum at $c$. Then $\|f(y)\| = \|f(c)\|$ for all $y$ in a neighbourhood of $c$.

*Proof.* Let $g = f \circ \hat\varphi_c^{-1}$ on the open target $T$ of $\hat\varphi_c$, and $z = \hat\varphi_c(c)$, so that $g(z) = f(c)$. By Section 2, Theorem (Neighbourhoods in extended charts), with $\mathrm{range}\, I = E$, the maps $\hat\varphi_c$ and $\hat\varphi_c^{-1}$ exchange the neighbourhoods of $c$ and of $z$. So $\|g\|$ has a local maximum at $z$. By the first two lemmas, $\|g\| = \|f(c)\|$ on a neighbourhood $V$ of $z$, and $\|f(y)\| = \|g(\hat\varphi_c(y))\| = \|f(c)\|$ on the neighbourhood of $c$ of the $y \in \varphi_c.\mathrm{source}$ with $\hat\varphi_c(y) \in V$. $\square$

**Lemma (Holomorphic maps on a compact connected open set).** Let $f : M \to F$ be holomorphic, and let $U \subseteq M$ be open, compact and preconnected. Then $f(a) = f(b)$ for all $a, b \in U$.

*Proof.* The map $g = f - f(b)$ is holomorphic, and $g(b) = 0$. The function $\|g\|$ is continuous on the nonempty compact set $U$, so it has a maximum on $U$ at a point $c$ (Volume 13). Let $S = \{y \in U : \|g(y)\| = \|g(c)\|\}$. For $y \in S$, $\|g\|$ has a local maximum at $y$, since $U$ is open, and the last lemma gives a neighbourhood of $y$ in $S$; so $S$ is open. The set $U \setminus S$ is open by continuity of $\|g\|$, and $c \in S$, so $S = U$ since $U$ is preconnected. Then $\|g(a)\| = \|g(c)\| = \|g(b)\| = 0$, so $f(a) = f(b)$. $\square$

**Theorem (Holomorphic maps on a compact manifold).** Let $I$ be a boundaryless model over $\mathbb{C}$, let $M$ be a compact preconnected $C^1$ manifold with the model $I$, and let $f : M \to F$ be holomorphic. Then $f$ is constant: there is $v \in F$ with $f(x) = v$ for all $x \in M$.

::: mathlib
`MDifferentiable.exists_eq_const_of_compactSpace` · `Mathlib.Geometry.Manifold.Complex`

The hypothesis is `MDifferentiable I 𝓘(ℂ, F) f`, and the conclusion says that `f` is the constant function with a value `v : F`, under `[I.Boundaryless]`, `[IsManifold I 1 M]`, `[CompactSpace M]` and `[PreconnectedSpace M]`. The model `I` is any boundaryless model over `ℂ`, so products of complex manifolds are covered.

<?decl MDifferentiable.exists_eq_const_of_compactSpace?>
:::

*Proof.* If $M$ is empty, take $v = 0$. Otherwise fix $b \in M$ and put $v = f(b)$. The set $M$ is open in $M$, compact and preconnected, so the lemma on compact connected open sets gives $f(a) = f(b) = v$ for all $a \in M$. That lemma rests on the maximum modulus principle of Volume 19, Chapter 3, Section 2, carried to $M$ by the extended charts of Section 2. $\square$

**Corollary (Locally constant).** Let $M$ be a compact $C^1$ manifold with the boundaryless model $I$ over $\mathbb{C}$, not necessarily connected. Then every holomorphic map $f : M \to F$ is locally constant.

*Proof.* The normed space $E$ is locally connected, since its balls are convex. By Section 1, Theorem (A model is a closed embedding), $I$ is a homeomorphism from $H$ onto $\mathrm{range}\, I = E$, so $H$ is locally connected, and so is $M$, since each point has a neighbourhood homeomorphic to an open subset of $H$. In a locally connected space the connected component $C$ of a point $x$ is open, and it is closed. So $C$ is compact, as a closed subset of $M$, and the lemma on compact connected open sets shows that $f$ is constant on the open neighbourhood $C$ of $x$. $\square$

- `MDifferentiable.isLocallyConstant`: the corollary, with the conclusion `IsLocallyConstant f`. Mathlib proves it first, with `ChartedSpace.locallyConnectedSpace`.

**Proposition (Constructions of singular manifolds).** The six constructions of the definition give singular manifolds.

*Proof.* In the first four cases the manifolds are closed, since an empty manifold is compact and has no boundary point, and the maps are continuous as composites of continuous maps or constant maps. For the sum, $M \sqcup M'$ is a $C^k$ manifold with the model $I$ by Section 4, compact as the union of two compact images, and boundaryless by the corollary of Section 4; the map $f \sqcup f'$ is continuous on each part. For the product, $M \times M'$ is a $C^k$ manifold with the model $I \times I'$ by Section 1, Theorem (Products), compact by the theorem of Tychonoff (Volume 13), and boundaryless by the proposition on products. $\square$

::: mathlib
`SingularManifold.sum` · `Mathlib.Geometry.Manifold.Bordism`

Each construction is a definition with values in `SingularManifold X k I`. `SingularManifold.map` and `SingularManifold.comap` take a proof of continuity of the map $\psi$, and `SingularManifold.map_f` and `SingularManifold.comap_f` compute the new map. `SingularManifold.empty X M I` asks for `[IsEmpty M]`. `SingularManifold.toPUnit M I` and `SingularManifold.prod` live over the one point space, the second with the model `I.prod I'`. `SingularManifold.sum_f` computes the map of the sum.

<?decl SingularManifold.map?>
<?decl SingularManifold.comap?>
<?decl SingularManifold.empty?>
<?decl SingularManifold.toPUnit?>
<?decl SingularManifold.sum?>
<?decl SingularManifold.prod?>
:::

### Examples

**Example (The sphere).** By Section 5, the unit sphere $S^n$ of $\mathbb{R}^{n+1}$ is a compact manifold with a boundaryless model, so it is a closed manifold. With its inclusion into $\mathbb{R}^{n+1}$ it is a singular manifold on $\mathbb{R}^{n+1}$.

**Example (An open interval).** The set $(0, 1)$ is open in the interval $[0, 1]$ of Section 3. By the proposition on open subsets, its boundary is $(0, 1) \cap \{0, 1\} = \emptyset$, so $(0, 1)$ is boundaryless for the model $\mathcal{R}\partial^1$, although this model is not boundaryless. It is not a closed manifold, since it is not compact.

**Example (A complex torus).** The torus $\mathbb{C}/(\mathbb{Z} + i\mathbb{Z})$ is compact and connected, with charts the inverses of the quotient map on small discs, and the trivial model of $\mathbb{C}$. By the theorem, every holomorphic function on it is constant. The theorem of Liouville of Volume 19, Chapter 3 gives the same result on paper, since such a function lifts to a bounded holomorphic function on $\mathbb{C}$.

**Counterexample (Compactness is needed).** The map $f(z) = z$ on $\mathbb{C}$, with the trivial model, is holomorphic and not constant. The manifold $\mathbb{C}$ is connected and boundaryless, but it is not compact, and $\|f\|$ has no maximum.

**Counterexample (Connectedness is needed).** By Section 4, a set $\{a, b\}$ of two points is a manifold of dimension $0$ over $\mathbb{C}$, with the model space $\{0\}$. Every map on it is holomorphic, since a map on $\{0\}$ is differentiable. The map with $f(a) = 0$ and $f(b) = 1$ is locally constant, as the corollary says, but not constant.

**Counterexample (The real case).** On the circle $S^1$ over $\mathbb{R}$, the map $(x, y) \mapsto x$ is smooth and not constant. The maximum modulus principle fails for real differentiable maps.

### The library around it

The module `Mathlib.Geometry.Manifold.Complex` also has the local form `Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax` of the third lemma, the form `MDifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm` for a strictly convex target, and the fourth lemma `MDifferentiableOn.apply_eq_of_isPreconnected_isCompact_isOpen`. The module `Mathlib.Geometry.Manifold.Bordism` also has `SingularManifold.refl`, a closed manifold over itself.

Common errors of a learner:

- Expecting the model `𝓘(ℂ, E)` in `MDifferentiable.exists_eq_const_of_compactSpace`. The model is implicit, so give it with `(I := I)` or use dot notation on the hypothesis.
- Forgetting `[I.Boundaryless]`. At a boundary point the maximum modulus principle does not apply.
- Expecting `SingularManifold.prod` on a general space `X`. It is defined only over the one point space.

### Exercises

1. (A) Show that an open subset of a closed manifold is boundaryless, and that it is a closed manifold if it is also closed as a subset.
2. (A) Let $M$ be a compact $C^1$ manifold with a boundaryless model over $\mathbb{C}$ and $f : M \to F$ holomorphic. Show that $f$ takes only finitely many values.
3. (B) Let $f : M \to \mathbb{C}^d$ be holomorphic on a compact connected complex manifold. Prove that $f$ is constant by applying the theorem to each coordinate, with $F = \mathbb{C}$.
4. (B) Let $f : M \to N$ be a $C^1$ diffeomorphism. Show that $f(\partial M) = \partial N$.
5. (B) Let $f : [0, 1] \to [0, 1]$ be $f(t) = t^2$, with the model $\mathcal{R}\partial^1$. Compute $Df(1/2)$ and $Df(0)$, and check the proposition on surjective derivatives at the point $1/2$. Explain why it says nothing at $0$.
6. (B) Show that the sum of a singular manifold $s$ with the empty singular manifold has a manifold homeomorphic to that of $s$, with the same map.
7. (B) Let $M$ be a compact connected complex manifold of positive dimension. Show that there is no holomorphic map $f : M \to \mathbb{C}^d$ with an injective derivative at every point.

### Notes and history

The maximum modulus principle is the reason why the theory of compact complex manifolds studies sections of line bundles and meromorphic functions instead of holomorphic functions. The module docstring of `Mathlib.Geometry.Manifold.Complex` lists such a theory as future work. Singular manifolds are the cycles of unoriented bordism, an extraordinary homology theory; the bordism relation and the groups are future work in Mathlib.

### Reference

<?reference?>
