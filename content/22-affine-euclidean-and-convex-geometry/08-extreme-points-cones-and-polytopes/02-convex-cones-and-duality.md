---
title: Convex cones and duality
kind: theory
modules:
  - Mathlib.Geometry.Convex.Cone.Basic
  - Mathlib.Geometry.Convex.Cone.Pointed
  - Mathlib.Geometry.Convex.Cone.Dual
  - Mathlib.Geometry.Convex.Cone.DualFinite
  - Mathlib.Geometry.Convex.Cone.Simplicial
  - Mathlib.Geometry.Convex.Cone.TensorProduct
  - Mathlib.Geometry.Convex.Cone.Face.Basic
  - Mathlib.Geometry.Convex.Cone.Face.Lattice
explains:
  E3: [ConvexCone, PointedCone, PointedCone.hull, PointedCone.dual, PointedCone.mem_dual, PointedCone.DualFG, PointedCone.DualFG.dual_dual_flip, PointedCone.IsFaceOf, PointedCone.Face, PointedCone.IsSimplicial, ConvexCone.Salient, ConvexCone.positive, PointedCone.minTensorProduct, PointedCone.maxTensorProduct]
  E2: [ConvexCone.Pointed, ConvexCone.Flat, PointedCone.lineal, PointedCone.dual_anti, PointedCone.dual_union, PointedCone.dual_hull, PointedCone.subset_dual_dual, PointedCone.dual_dual_flip_dual, PointedCone.DualFG.dual_of_fg, PointedCone.DualFG.inf, PointedCone.DualFG.iff_exists_fg_dual, PointedCone.IsFaceOf.isExtreme, PointedCone.IsFaceOf.trans, PointedCone.IsFaceOf.lineal, PointedCone.Face.instCompleteLattice]
  E1: auto
families: []
requires: [V07, V16.C05, V22.C06, V22.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Convex cones and duality

### Overview

A cone is a convex set that is closed under multiplication by positive scalars. A system of inequalities $Ax \ge 0$ describes a cone, and a polytope becomes a cone after one adds a coordinate. This section develops the algebraic theory of cones in Geometry/Convex/Cone: pointed cones, the dual cone along a bilinear pairing, duals of finite sets, and faces. The topological theory, with the separation form of Farkas' lemma, is in Volume 16.

### Definitions

Let $R$ be an ordered field, for example $\mathbb{R}$, and $M$ an $R$-module.

**Definition (convex cone).** A *convex cone* is a set $C \subseteq M$ with $ax + by \in C$ for all $x, y \in C$ and $a, b > 0$. It is *pointed* if $0 \in C$, *salient* if $x \in C$ and $-x \in C$ imply $x = 0$, and *flat* if some $x \ne 0$ has $x, -x \in C$.

A cone is salient if and only if it is not flat: the two conditions are negations of each other. A salient cone contains no line through $0$, and a flat cone contains the line $\mathbb{R} x$ when it also contains $0$.

::: mathlib
`ConvexCone.Salient` · `Mathlib.Geometry.Convex.Cone.Basic`

`C.Salient` is `∀ x ∈ C, x ≠ 0 → -x ∉ C`, and `C.Flat` is `∃ x ∈ C, x ≠ 0 ∧ -x ∈ C`. `salient_iff_not_flat` is the remark above.

<?decl ConvexCone.Salient?>
:::

**Definition (positive cone).** Let $M$ be an ordered $R$-module: an $R$-module with a partial order such that $x \le y$ implies $x + z \le y + z$, and $0 \le x$, $0 \le a$ imply $0 \le a x$. The *positive cone* of $M$ is $M_{\ge 0} = \{x \in M : x \ge 0\}$, and the *strictly positive cone* is $M_{> 0} = \{x \in M : x > 0\}$.

The positive cone is a convex cone, since $0 \le x$ and $0 \le y$ give $0 \le ax + by$ for $a, b > 0$. Conversely, a salient pointed cone $C$ gives a partial order on $M$ with $x \le y$ if and only if $y - x \in C$, and its positive cone is $C$.

::: mathlib
`ConvexCone.positive` · `Mathlib.Geometry.Convex.Cone.Basic`

`ConvexCone.positive R M` has the carrier `Set.Ici 0`, by `coe_positive`, and `mem_positive : x ∈ positive R M ↔ 0 ≤ x`. It needs `IsOrderedAddMonoid M` and `PosSMulMono R M`. `ConvexCone.strictlyPositive R M` has the carrier `Set.Ioi 0`. The facts of the theorem on salient cones are `pointed_positive`, `salient_positive` and `salient_strictlyPositive`.

<?decl ConvexCone.positive?>
:::

**Definition (pointed cone).** A *pointed cone* is a submodule of $M$ over the semiring $R_{\ge 0}$ of nonnegative scalars. As a set, it is a convex cone that contains $0$. The *conic hull* $\mathrm{cone}(S)$ of $S \subseteq M$ is the $R_{\ge 0}$-span of $S$. The *lineality space* of $C$ is the largest linear subspace in $C$.

**Definition (dual cone).** Let $p : M \times N \to R$ be bilinear. The *dual* of $S \subseteq M$ along $p$ is
$$S^{*} = \{ y \in N : p(x, y) \ge 0 \text{ for all } x \in S \}.$$

**Definition (finitely generated cones).** A pointed cone is *finitely generated*, or a V-cone, if it is $\mathrm{cone}(S)$ for a finite $S$. It is *dually finitely generated*, or an H-cone, if it is $S^{*}$ for a finite $S$.

**Definition (face of a cone).** A pointed cone $F \le C$ is a *face* of $C$ if for all $x, y \in C$ and $a > 0$ with $ax + y \in F$, the point $x$ lies in $F$.

**Definition (simplicial cone).** A pointed cone is *simplicial* if it is $\mathrm{cone}(S)$ for a finite linearly independent set $S$.

**Definition (tensor products of cones).** Let $R$ be a commutative ordered field, $G, H$ two $R$-modules, and $C_1 \subseteq G$, $C_2 \subseteq H$ pointed cones. Write $C_1^{*} \subseteq G^{*}$ for the dual of $C_1$ along the evaluation pairing $(x, \varphi) \mapsto \varphi(x)$, where $G^{*}$ is the space of linear forms on $G$, and the same for $C_2^{*} \subseteq H^{*}$. For $\varphi \in G^{*}$ and $\psi \in H^{*}$, let $\varphi \otimes \psi$ be the linear form on $G \otimes H$ with $(\varphi \otimes \psi)(x \otimes y) = \varphi(x)\, \psi(y)$.

1. The *minimal tensor product* is $C_1 \otimes_{\min} C_2 = \mathrm{cone}\{x \otimes y : x \in C_1,\ y \in C_2\} \subseteq G \otimes H$.
2. The *maximal tensor product* is the dual of $C_1^{*} \otimes_{\min} C_2^{*}$ along the pairing of $G \otimes H$ with $G^{*} \otimes H^{*}$ that extends $(x \otimes y, \varphi \otimes \psi) \mapsto \varphi(x)\, \psi(y)$:
$$C_1 \otimes_{\max} C_2 = \{ z \in G \otimes H : w(z) \ge 0 \text{ for all } w \in C_1^{*} \otimes_{\min} C_2^{*} \}.$$

A tensor product of cones orders $G \otimes H$ from orders on $G$ and $H$. The minimal product contains only what the elementary tensors force, and the maximal product contains each $z$ that no product of positive forms makes negative.

::: mathlib
`PointedCone.minTensorProduct` · `Mathlib.Geometry.Convex.Cone.TensorProduct`

`minTensorProduct C₁ C₂` is `.hull R (.image2 (· ⊗ₜ[R] ·) C₁ C₂)`, a `PointedCone R (G ⊗[R] H)`. The ring is a commutative ring with a linear order and `IsStrictOrderedRing R`.

<?decl PointedCone.minTensorProduct?>
:::

::: mathlib
`PointedCone.maxTensorProduct` · `Mathlib.Geometry.Convex.Cone.TensorProduct`

`maxTensorProduct C₁ C₂` is `.dual (dualDistrib R G H) (minTensorProduct (.dual (Dual.eval R G) C₁) (.dual (Dual.eval R H) C₂))`. Here `Module.Dual.eval R G` is the evaluation pairing, and `TensorProduct.dualDistrib R G H` sends `φ ⊗ₜ ψ` to the form of the definition, by `dualDistrib_apply`.

<?decl PointedCone.maxTensorProduct?>
:::

### Theorems and proofs

**Lemma (conic hull).** $\mathrm{cone}(S)$ is the set of combinations $\sum_i a_i s_i$ with $s_i \in S$ and $a_i \ge 0$. It is the smallest pointed cone that contains $S$.

*Proof.* These combinations form a pointed cone that contains $S$, and every pointed cone that contains $S$ contains them, by induction on the length. $\square$

**Theorem (rules for the dual).** For $S, T \subseteq M$:

1. if $T \subseteq S$, then $S^{*} \subseteq T^{*}$;
2. $(S \cup T)^{*} = S^{*} \cap T^{*}$ and $\mathrm{cone}(S)^{*} = S^{*}$;
3. $S \subseteq S^{**}$, where the second dual uses the flipped pairing $p^{\mathrm{t}}(y, x) = p(x, y)$;
4. $S^{***} = S^{*}$.

*Proof.* (1) A condition on all $x \in S$ implies the condition on all $x \in T$. (2) The first claim is the definition. For the second, $p(\cdot, y) \ge 0$ on $S$ implies $p(\cdot, y) \ge 0$ on nonnegative combinations, by the lemma. (3) If $x \in S$ and $y \in S^{*}$, then $p^{\mathrm{t}}(y, x) = p(x, y) \ge 0$, so $x \in S^{**}$. (4) Apply (3) to $S^{*}$ to get $S^{*} \subseteq S^{***}$. Apply (1) to the inclusion (3) to get $S^{***} \subseteq S^{*}$. $\square$

**Theorem (H-cones).** Let $C, D \subseteq N$ be pointed cones.

1. $C$ is an H-cone if and only if $C = D_0^{*}$ for a finitely generated cone $D_0$.
2. If $C$ and $D$ are H-cones, then so is $C \cap D$.
3. If $C$ is an H-cone, then $C^{**} = C$.

*Proof.* (1) If $C = S^{*}$ with $S$ finite, take $D_0 = \mathrm{cone}(S)$ and use rule (2). The converse is the same rule read backwards. (2) If $C = S^{*}$ and $D = T^{*}$, then $C \cap D = (S \cup T)^{*}$. (3) With $C = S^{*}$, rule (4) gives $C^{**} = S^{***} = S^{*} = C$. $\square$

**Theorem (faces).** Let $C$ be a pointed cone over an ordered field.

1. Each face $F$ of $C$ is an extreme subset of $C$ in the sense of Section 1.
2. If $F_2$ is a face of $F_1$ and $F_1$ is a face of $C$, then $F_2$ is a face of $C$.
3. The lineality space of $C$ is a face of $C$.
4. The faces of $C$, ordered by inclusion, form a complete lattice, with intersection as the meet.

*Proof.* (1) Let $x, y \in C$ and $z = (1 - t)x + ty \in F$ with $0 < t < 1$. Put $a = 1 - t > 0$ and $y' = ty \in C$. Then $ax + y' \in F$, so $x \in F$. In the same way $y \in F$. (2) Let $x, y \in C$ and $a > 0$ with $ax + y \in F_2 \subseteq F_1$. Since $F_1$ is a face of $C$, $x \in F_1$. Also $y \in F_1$, by the face property with $a = 1$ applied to $y + ax$. Since $F_2$ is a face of $F_1$, $x \in F_2$. (3) Let $L$ be the lineality space and $ax + y \in L$ with $x, y \in C$. Then $-(ax) = y - (ax + y)$, and $y \in C$, $-(ax + y) \in L \subseteq C$, so $-ax \in C$. Hence $\pm x \in C$, and $x$ lies in the subspace $C \cap (-C)$, which is $L$. (4) Faces are closed under all intersections, and $C$ is the largest face, so they form a complete lattice. $\square$

For a simplicial cone $\mathrm{cone}\{s_1, \dots, s_k\}$, each $\mathrm{cone}\{s_j : j \in J\}$ is a face: in $ax + y$ the coefficient $a x_i + y_i$ of $s_i$ is $0$ for $i \notin J$, and both terms are nonnegative.

**Theorem (salient cones).** Let $C, D$ be convex cones in an $R$-module $M$ that is an additive group.

1. $C$ is salient if and only if $C$ is not flat.
2. If $D \subseteq C$ and $C$ is salient, then $D$ is salient. If $C \subseteq D$ and $C$ is flat, then $D$ is flat.
3. If $M$ is an ordered module, then the positive cone $M_{\ge 0}$ is pointed and salient, and $M_{> 0}$ is salient.

*Proof.* (1) $C$ is flat if and only if some $x \in C$ has $x \ne 0$ and $-x \in C$. The negation of this statement is: for each $x \in C$ with $x \ne 0$, $-x \notin C$, which is the definition of salient. (2) If $x \in D$, $x \ne 0$ and $-x \in D$, then $x, -x \in C$, which $C$ excludes. The second claim is the same argument read backwards. (3) $0 \le 0$, so $0 \in M_{\ge 0}$. Let $x \ge 0$ and $-x \ge 0$. Add $x$ to both sides of $0 \le -x$: $x \le 0$. With $0 \le x$, antisymmetry gives $x = 0$. Hence $M_{\ge 0}$ is salient, and $M_{> 0} \subseteq M_{\ge 0}$ is salient by (2). $\square$

**Theorem (tensor products of cones).** Let $C_1, C_1' \subseteq G$ and $C_2, C_2' \subseteq H$ be pointed cones.

1. $z \in C_1 \otimes_{\max} C_2$ if and only if $(\varphi \otimes \psi)(z) \ge 0$ for all $\varphi \in C_1^{*}$ and $\psi \in C_2^{*}$.
2. For $x \in C_1$ and $y \in C_2$, the tensor $x \otimes y$ is in $C_1 \otimes_{\min} C_2$ and in $C_1 \otimes_{\max} C_2$.
3. $C_1 \otimes_{\min} C_2 \subseteq C_1 \otimes_{\max} C_2$.
4. If $C_1 \subseteq C_1'$ and $C_2 \subseteq C_2'$, then $C_1 \otimes_{\min} C_2 \subseteq C_1' \otimes_{\min} C_2'$ and $C_1 \otimes_{\max} C_2 \subseteq C_1' \otimes_{\max} C_2'$.

*Proof.* (1) By definition, $C_1^{*} \otimes_{\min} C_2^{*}$ is the conic hull of the set $E$ of the forms $\varphi \otimes \psi$ with $\varphi \in C_1^{*}$, $\psi \in C_2^{*}$. Rule (2) for the dual gives $\mathrm{cone}(E)^{*} = E^{*}$, and $E^{*}$ is the set of the claim. (2) The first claim holds because the conic hull contains its generators. For the second, $(\varphi \otimes \psi)(x \otimes y) = \varphi(x)\, \psi(y)$ is a product of two nonnegative numbers, so it is $\ge 0$, and (1) applies. (3) A dual is a pointed cone, so $C_1 \otimes_{\max} C_2$ is a pointed cone that contains the generators of $C_1 \otimes_{\min} C_2$, by (2). The lemma on the conic hull gives the inclusion. (4) For the minimal products, the set of generators gets larger. For the maximal products, rule (1) for the dual gives $C_1'^{*} \subseteq C_1^{*}$ and $C_2'^{*} \subseteq C_2^{*}$, so the condition of (1) for $C_1', C_2'$ has fewer forms to test. $\square$

::: mathlib
`PointedCone.mem_maxTensorProduct` · `Mathlib.Geometry.Convex.Cone.TensorProduct`

Part (1) is `mem_maxTensorProduct`, a `simp` lemma. Parts (2) to (4) are `tmul_mem_minTensorProduct`, `tmul_mem_maxTensorProduct`, `minTensorProduct_le_maxTensorProduct`, `minTensorProduct_mono` and `maxTensorProduct_mono`. The swap of the factors is `minTensorProduct_comm` and `maxTensorProduct_comm`.

<?decl PointedCone.mem_maxTensorProduct?>
:::

The two products can differ. In finite dimension over $\mathbb{R}$, they are equal if one cone is simplicial and spans the whole space, and the other is closed. This is `minTensorProduct_eq_max_of_simplicial_generating_left` in `Mathlib.Analysis.Convex.Cone.TensorProduct`, with the closed cone as a `ProperCone`. The second example on tensor products below shows that the condition on the span is necessary.

### Examples

**Example (the orthant).** Let $C = \mathbb{R}^2_{\ge 0} = \mathrm{cone}\{e_1, e_2\}$ with the dot product. Then $y \in C^{*}$ if and only if $y_1 = \langle e_1, y \rangle \ge 0$ and $y_2 \ge 0$, so $C^{*} = C$. By the remark on simplicial cones its faces include $\{0\}$, the two half-axes and $C$. These are all the faces, since a face that contains $u e_1 + v e_2$ with $u, v > 0$ contains $e_1$ and $e_2$.

**Example (a cone with a lineality space).** Let $C = \{(u, v) \in \mathbb{R}^2 : v \ge 0\}$. It is flat, because $(1, 0)$ and $(-1, 0)$ lie in $C$, and its lineality space is the $u$-axis. Its dual is $\{y : y_1 \cdot 1 \ge 0,\ -y_1 \ge 0,\ y_2 \ge 0\} = \{0\} \times \mathbb{R}_{\ge 0}$, a single ray. Its only faces are the $u$-axis and $C$ itself. So $\{0\}$ need not be a face of a cone: it is a face exactly when the cone is salient.

**Example (salient cones).** The orthant $\mathbb{R}^2_{\ge 0}$ is salient: if $x$ and $-x$ have nonnegative coordinates, then $x = 0$. It is the positive cone of $\mathbb{R}^2$ with the order by coordinates. The cone of the previous example is flat, so it is not salient, and no partial order of $\mathbb{R}^2$ has it as positive cone.

**Example (positive cones).** For a set $X$, the functions $X \to \mathbb{R}$ with the order $f \le g$ if $f(x) \le g(x)$ for each $x$ form an ordered module. Its positive cone is the set of nonnegative functions, and its strictly positive cone is the set of nonnegative functions that are not $0$; such a function can have zeros. With the lexicographic order on $\mathbb{R}^2$, where $(a, b) \le (a', b')$ if $a < a'$, or $a = a'$ and $b \le b'$, the positive cone is $\{(a, b) : a > 0\} \cup \{(0, b) : b \ge 0\}$. It is salient, but it is not closed: the points $(1/n, -1)$ are in it, and their limit $(0, -1)$ is not.

**Example (two orthants).** Let $C_1 = C_2 = \mathbb{R}^2_{\ge 0}$. Identify $\mathbb{R}^2 \otimes \mathbb{R}^2$ with the $2 \times 2$ matrices by $x \otimes y \mapsto x y^{\mathrm{t}}$, and the linear forms on $\mathbb{R}^2$ with vectors by the dot product. Then $C_1^{*} = C_1$ and $(\varphi \otimes \psi)(Z) = \varphi^{\mathrm{t}} Z \psi$. The minimal product contains the matrix units $e_i e_j^{\mathrm{t}}$, so it is the cone of matrices with nonnegative entries. By part (1) of the theorem, $Z$ is in the maximal product if and only if $\varphi^{\mathrm{t}} Z \psi \ge 0$ for all $\varphi, \psi \ge 0$. With $\varphi = e_i$ and $\psi = e_j$ this gives $Z_{ij} \ge 0$, and conversely nonnegative entries give $\varphi^{\mathrm{t}} Z \psi \ge 0$. So the two products are equal. The orthant is simplicial and spans $\mathbb{R}^2$, as the theorem of Mathlib asks.

**Counterexample (the two products differ).** Let $C_1 = \mathbb{R}^2$, the whole plane, and $C_2 = \mathrm{cone}\{e_1\}$, a ray, with the identification of the previous example. A linear form that is $\ge 0$ on all of $\mathbb{R}^2$ is $0$, so $C_1^{*} = \{0\}$. Then each $w \in C_1^{*} \otimes_{\min} C_2^{*}$ is $0$, and the maximal product is all of $\mathbb{R}^2 \otimes \mathbb{R}^2$. The minimal product is the conic hull of the matrices $x e_1^{\mathrm{t}}$ with $x \in \mathbb{R}^2$, which is the set of matrices with second column $0$. So $e_1 e_2^{\mathrm{t}}$ is in the maximal product but not in the minimal product. Here $C_2$ is simplicial but does not span $\mathbb{R}^2$, and $C_1$ spans $\mathbb{R}^2$ but is not simplicial.

### The library around it

::: mathlib
`ConvexCone` · `Mathlib.Geometry.Convex.Cone.Basic`

`ConvexCone R M` is a bundled set closed under `a • x + b • y` for positive `a, b`. The predicates are `ConvexCone.Pointed`, `ConvexCone.Salient` and `ConvexCone.Flat`.

<?decl ConvexCone?>
:::

::: mathlib
`PointedCone` · `Mathlib.Geometry.Convex.Cone.Pointed`

`PointedCone R E` abbreviates a `Submodule` over the nonnegative elements of `R`, so the `Submodule` API applies. `PointedCone.hull` is the span over nonnegative scalars and `PointedCone.lineal` the lineality space.

<?decl PointedCone?>
:::

::: mathlib
`PointedCone.dual` · `Mathlib.Geometry.Convex.Cone.Dual`

`PointedCone.dual p s` for a bilinear `p : M →ₗ[R] N →ₗ[R] R`, with `PointedCone.mem_dual` as the definition. The rules of the theorem are `PointedCone.dual_anti`, `PointedCone.dual_union`, `PointedCone.dual_hull`, `PointedCone.subset_dual_dual` and `PointedCone.dual_dual_flip_dual`.

<?decl PointedCone.dual?>
:::

::: mathlib
`PointedCone.DualFG` · `Mathlib.Geometry.Convex.Cone.DualFinite`

`DualFG p C` means `∃ s : Finset M, dual p s = C`. `PointedCone.DualFG.iff_exists_fg_dual`, `PointedCone.DualFG.dual_of_fg` and `PointedCone.DualFG.inf` are the first two parts of the theorem on H-cones.

<?decl PointedCone.DualFG?>
:::

::: mathlib
`PointedCone.DualFG.dual_dual_flip` · `Mathlib.Geometry.Convex.Cone.DualFinite`

The double dual of an H-cone is the cone. For closed cones the analogue is `ProperCone.dual_dual_flip` of Volume 16, proved with the geometric form of Farkas' lemma.

<?decl PointedCone.DualFG.dual_dual_flip?>
:::

The docstring of the module says that in finite dimension FG and DualFG are equivalent by the theorem of Minkowski and Weyl. The index has no declaration for this theorem, for the closedness of a finitely generated cone, or for an algebraic Farkas lemma. To get this Farkas lemma, prove closedness (Exercise 6) and apply the separation of Volume 16.

::: mathlib
`PointedCone.IsFaceOf` · `Mathlib.Geometry.Convex.Cone.Face.Basic`

`PointedCone.IsFaceOf.isExtreme`, `PointedCone.IsFaceOf.trans` and `PointedCone.IsFaceOf.lineal` are parts (1) to (3) of the theorem on faces. The definition avoids `IsExtreme`, because over rings such as the integers extreme sets are too rare.

<?decl PointedCone.IsFaceOf?>
:::

::: mathlib
`PointedCone.Face` · `Mathlib.Geometry.Convex.Cone.Face.Lattice`

`Face C` bundles a face with its proof, and `PointedCone.Face.instCompleteLattice` is part (4).

<?decl PointedCone.Face?>
:::

::: mathlib
`PointedCone.IsSimplicial` · `Mathlib.Geometry.Convex.Cone.Simplicial`

`IsSimplicial C` is `∃ s, s.Finite ∧ LinearIndepOn R id s ∧ hull R s = C`. The remark on its faces is not in the index.

<?decl PointedCone.IsSimplicial?>
:::

The module on tensor products of cones has the definitions and the theorem on tensor products above. The case of equality needs topology and is in `Mathlib.Analysis.Convex.Cone.TensorProduct`.

### Exercises

1. (A) Compute the dual of $\mathrm{cone}\{(1, 0), (1, 1)\}$ in $\mathbb{R}^2$ for the dot product.
2. (A) Show that a pointed cone is salient if and only if its lineality space is $\{0\}$.
3. (B) Show that every face of $\mathbb{R}^3_{\ge 0}$ is $\mathrm{cone}\{e_j : j \in J\}$ for some $J$.
4. (B) Show that the circular cone $L = \{(u, v, w) : \sqrt{u^2 + v^2} \le w\}$ is its own dual. Hint: Cauchy-Schwarz.
5. (B) In $\mathbb{R}^d$ with the dot product, show that the intersection of an H-cone with a linear subspace $V$ is an H-cone. Hint: $V$ is the dual of $\{\pm f_1, \dots, \pm f_k\}$ for a basis $f_1, \dots, f_k$ of $V^{\perp}$.
6. (C) Show that a finitely generated cone in $\mathbb{R}^d$ is closed. Hint: by a conic form of Caratheodory, it is a finite union of simplicial cones.
7. (A) Show that the strictly positive cone of $\mathbb{R}^2$ with the order by coordinates is $\mathbb{R}^2_{\ge 0} \setminus \{0\}$. Show that it is a convex cone that is not pointed.
8. (B) Let $C_1 = \mathbb{R}^m_{\ge 0}$ and $C_2 = \mathbb{R}^n_{\ge 0}$. With the identification of $\mathbb{R}^m \otimes \mathbb{R}^n$ with the $m \times n$ matrices, show that both tensor products are the cone of matrices with nonnegative entries.
9. (B) Let $C_1 = \mathbb{R}_{\ge 0} \subseteq \mathbb{R}$ and let $C_2 \subseteq H$ be a pointed cone. Identify $\mathbb{R} \otimes H$ with $H$ by $t \otimes y \mapsto t y$. Show that the minimal product is $C_2$ and that the maximal product is the second dual of $C_2$ along the evaluation pairing.

### Notes and history

Farkas published his lemma on linear inequalities in 1902. Minkowski studied cones and polyhedra in his geometry of numbers, and Weyl proved the equivalence of the two descriptions of polyhedral cones in 1935. The file on convex cones names Yury Kudryashov and Frédéric Dupuis as authors. The file on pointed cones names Apurva Nakade, the dual cone Yaël Dillies, the duals of finite sets Martin Winter, the faces Olivia Röhrig, and the simplicial cones and tensor products Bjørn Solheim.

### Reference

<?reference?>
