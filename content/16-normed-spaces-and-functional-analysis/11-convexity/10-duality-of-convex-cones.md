---
title: Duality of convex cones and the lemma of Farkas
kind: theory
modules:
  - Mathlib.Analysis.Convex.Cone.Dual
  - Mathlib.Analysis.Convex.Cone.InnerDual
  - Mathlib.Analysis.Convex.Cone.TensorProduct
explains:
  E3: [ProperCone.innerDual_innerDual]
  E2: [ProperCone.hyperplane_separation, ProperCone.hyperplane_separation', ProperCone.dual_flip_dual, PointedCone.minTensorProduct_eq_max_of_simplicial_generating_right]
  E1: auto
lower:
  ProperCone.hyperplane_separation: "the separation step of the bipolar theorem ProperCone.innerDual_innerDual, a form of the geometric theorem of Hahn and Banach for a cone and a compact convex set"
  ProperCone.hyperplane_separation': "the form of ProperCone.hyperplane_separation_point in a real Hilbert space, with the functional written as an inner product"
  ProperCone.dual_flip_dual: "the bipolar theorem ProperCone.dual_dual_flip with the two sides of the pairing exchanged"
  PointedCone.minTensorProduct_eq_max_of_simplicial_generating_right: "the mirror form of PointedCone.minTensorProduct_eq_max_of_simplicial_generating_left, with the simplicial cone as the second factor"
families: []
requires: [V07, V13, V16.C01, V16.C05, V16.C06, V16.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Duality of convex cones and the lemma of Farkas

### Overview

Section 5 of this chapter lists the library on proper cones and their duals. This section proves the main theorem of that library, the bipolar theorem for cones, and its supporting results. A proper cone is a closed convex cone that contains $0$. Its dual is the set of the functionals that are nonnegative on it. The bipolar theorem says that a proper cone is equal to its double dual. So a proper cone is determined by the linear inequalities that it satisfies.

The proof has two steps. The first step is a separation lemma: a point outside a proper cone can be separated from the cone by a functional that is nonnegative on the cone and negative at the point. This lemma is the geometric form of the lemma of Farkas, and it is a special case of the geometric theorem of Hahn and Banach of Chapter 5. The cone structure adds one fact: the level of the separating hyperplane can be taken to be $0$. The second step is formal: the separation lemma says exactly that a point outside the cone is outside the double dual.

In a real Hilbert space, the representation theorem of Riesz of Chapter 7 turns each continuous functional into an inner product. Then the dual cone is again a cone in the same space, and the bipolar theorem has its classical form $C^{**} = C$. The section ends with an application to tensor products of cones in finite dimension.

### Definitions

In this section $E$ is a real topological vector space that is locally convex, and $E^*$ is its space of continuous linear functionals. In the Hilbert space case, $H$ is a real Hilbert space with the inner product $\langle x, y \rangle$.

**Definition (proper cone).** A *proper cone* in $E$ is a closed set $C \subseteq E$ with $0 \in C$, $x + y \in C$ for $x, y \in C$, and $t x \in C$ for $x \in C$ and $t \ge 0$.

A proper cone is convex: for $x, y \in C$ and $a, b \ge 0$ with $a + b = 1$, the points $ax$ and $by$ are in $C$, and so is their sum. The set of vectors with nonnegative coordinates in $\mathbb{R}^n$ is a proper cone. So is the set of positive semidefinite symmetric matrices, and so is the closed half space $\{x : f(x) \ge 0\}$ for a functional $f \in E^*$.

**Definition (dual cone).** For a set $s \subseteq E$, the *dual cone* $s^*$ is the set of $f \in E^*$ with $f(x) \ge 0$ for all $x \in s$. In a real Hilbert space $H$, the *inner dual* of $s \subseteq H$ is the set $s^{\circ}$ of $y \in H$ with $\langle x, y \rangle \ge 0$ for all $x \in s$.

The inner dual is an intersection of the closed half spaces $\{y : \langle x, y \rangle \ge 0\}$ for $x \in s$. Each of them is a proper cone, so $s^{\circ}$ is a proper cone for each set $s$, convex or not. The map $s \mapsto s^{\circ}$ reverses inclusions. The definition gives at once $s \subseteq s^{\circ\circ}$: for $x \in s$ and $y \in s^{\circ}$, the number $\langle y, x \rangle = \langle x, y \rangle$ is nonnegative. The bipolar theorem says that this inclusion is an equality when $s$ is a proper cone.

### Theorems and proofs

**Lemma (separation of a cone and a compact convex set).** Let $C$ be a proper cone in $E$ and let $K \subseteq E$ be a compact convex set disjoint from $C$. Then there is $f \in E^*$ with $f(x) \ge 0$ for all $x \in C$ and $f(z) < 0$ for all $z \in K$.

*Proof.* If $K$ is empty, take $f = 0$. Otherwise, the geometric theorem of Hahn and Banach for a compact convex set and a disjoint closed convex set (`geometric_hahn_banach_compact_closed`, Chapter 5, Section 3) gives $f \in E^*$ and real numbers $u < v$ with $f(z) < u$ for $z \in K$ and $f(x) > v$ for $x \in C$. Since $0 \in C$, $v < f(0) = 0$, so $u < 0$ and $f < 0$ on $K$. Let $x \in C$ and suppose that $f(x) < 0$. For $t > 0$ the point $t x$ is in $C$, so $t f(x) > v$ for all $t > 0$. This is false for $t > v / f(x)$. So $f(x) \ge 0$. $\square$

::: mathlib
`ProperCone.hyperplane_separation` · `Mathlib.Analysis.Convex.Cone.Dual`

The statement takes a real locally convex space with continuous addition and scalar action, a set `K` with `Convex ℝ K`, `IsCompact K` and `Disjoint K C`, and gives `f : StrongDual ℝ E` with `0 ≤ f x` on `C` and `f x < 0` on `K`. The point form `ProperCone.hyperplane_separation_point` takes `K = {x₀}`.

<?decl ProperCone.hyperplane_separation?>
:::

The case $K = \{x_0\}$ is the geometric lemma of Farkas: a point $x_0 \notin C$ has a functional $f$ with $f \ge 0$ on $C$ and $f(x_0) < 0$. In a Hilbert space, the functional is an inner product.

**Proposition (lemma of Farkas in a Hilbert space).** Let $C$ be a proper cone in a real Hilbert space $H$ and let $x_0 \notin C$. Then there is $y \in H$ with $\langle x, y \rangle \ge 0$ for all $x \in C$ and $\langle x_0, y \rangle < 0$.

*Proof.* The lemma with $K = \{x_0\}$ gives a continuous functional $f$ with $f \ge 0$ on $C$ and $f(x_0) < 0$. The representation theorem of Riesz (`InnerProductSpace.toDual`, Chapter 7, Section 2) gives $y \in H$ with $f(x) = \langle y, x \rangle = \langle x, y \rangle$ for all $x$. $\square$

::: mathlib
`ProperCone.hyperplane_separation'` · `Mathlib.Analysis.Convex.Cone.InnerDual`

The space needs `InnerProductSpace ℝ E` and `CompleteSpace E`, since the proof uses the inverse of `InnerProductSpace.toDual`. The result is `∃ y, (∀ x ∈ C, 0 ≤ inner ℝ x y) ∧ inner ℝ x₀ y < 0`.

<?decl ProperCone.hyperplane_separation'?>
:::

**Theorem (bipolar theorem for cones).** Let $C$ be a proper cone in a real Hilbert space $H$. Then $C^{\circ\circ} = C$.

*Proof.* The inclusion $C \subseteq C^{\circ\circ}$ holds for each set, by the remark after the definition. For the other inclusion, let $x_0 \in H$ with $x_0 \notin C$. The lemma of Farkas in a Hilbert space gives $y \in H$ with $\langle x, y \rangle \ge 0$ for all $x \in C$ and $\langle x_0, y \rangle < 0$. The first property says that $y \in C^{\circ}$. The second property says that $\langle y, x_0 \rangle < 0$ for this element $y$ of $C^{\circ}$, so $x_0 \notin C^{\circ\circ}$. So each point outside $C$ is outside $C^{\circ\circ}$, and $C^{\circ\circ} \subseteq C$. $\square$

Each hypothesis of the theorem is needed. The double dual is closed, convex and contains $0$ for each set. So $s^{\circ\circ}$ contains the closed convex cone generated by $s$, and the theorem shows that it is equal to this cone: $s^{\circ\circ}$ is the smallest proper cone that contains $s$. If $s$ is not closed, or not convex, or not a cone, then $s^{\circ\circ} \ne s$.

::: mathlib
`ProperCone.innerDual_innerDual` · `Mathlib.Analysis.Convex.Cone.InnerDual`

`ProperCone.innerDual s` is a proper cone for each set `s`, so the statement reads `innerDual (innerDual C) = C` for `C : ProperCone ℝ E`, with a coercion to `Set E` in each inner call. The proof applies the general bipolar theorem `ProperCone.dual_flip_dual` to the pairing `innerₗ E`.

<?decl ProperCone.innerDual_innerDual?>
:::

The same argument works for a general pairing. Let $p : E \times F \to \mathbb{R}$ be a bilinear pairing that is continuous and perfect, in the sense that each continuous functional on $E$ is $p(\cdot, y)$ for exactly one $y \in F$, and in the same way for $F$. The dual of $s \subseteq E$ for $p$ is the set of $y \in F$ with $p(x, y) \ge 0$ for all $x \in s$.

**Proposition (bipolar theorem for a pairing).** For a proper cone $C$ in $E$, the dual for the flipped pairing of the dual of $C$ for $p$ is $C$.

*Proof.* The proof of the theorem applies word for word. The inclusion of $C$ in its double dual is formal. If $x_0 \notin C$, the lemma gives $f \in E^*$ with $f \ge 0$ on $C$ and $f(x_0) < 0$. Since $p$ is perfect, $f = p(\cdot, y)$ for some $y \in F$, and this $y$ is in the dual of $C$ and shows that $x_0$ is not in the double dual. $\square$

::: mathlib
`ProperCone.dual_flip_dual` · `Mathlib.Analysis.Convex.Cone.Dual`

The pairing is `p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` with the class `p.IsContPerfPair`, and the statement is `dual p.flip (dual p C) = C`. The form `ProperCone.dual_dual_flip` takes the pairing in the other order.

<?decl ProperCone.dual_flip_dual?>
:::

The last result of the section applies the bipolar theorem to tensor products. Let $E$ and $F$ be finite dimensional real vector spaces, and let $C_1 \subseteq E$ and $C_2 \subseteq F$ be cones. The *minimal tensor product* $C_1 \otimes_{\min} C_2$ is the set of finite sums $\sum_k x_k \otimes y_k$ with $x_k \in C_1$ and $y_k \in C_2$. The *maximal tensor product* $C_1 \otimes_{\max} C_2$ is the set of $z \in E \otimes F$ with $(\varphi \otimes \psi)(z) \ge 0$ for all $\varphi \in C_1^*$ and $\psi \in C_2^*$. The minimal one is always inside the maximal one, since $(\varphi \otimes \psi)(x \otimes y) = \varphi(x)\psi(y) \ge 0$. A cone is *simplicial* if it is the set of the combinations with nonnegative coefficients of finitely many linearly independent vectors.

**Proposition (tensor products with a simplicial cone).** Let $C_1$ be a proper cone in $F$, and let $C_2$ be a simplicial cone in $E$ that spans $E$. Then $C_1 \otimes_{\min} C_2 = C_1 \otimes_{\max} C_2$.

*Proof.* Since $C_2$ is simplicial and spans $E$, it is the cone of a basis $b_1, \dots, b_n$ of $E$. Let $b_1^*, \dots, b_n^*$ be the coordinate functionals. They are nonnegative on $C_2$, so they are in $C_2^*$. Let $z$ be in the maximal tensor product, and write $z = \sum_i y_i \otimes b_i$ with $y_i \in F$. For $\psi \in C_1^*$, the value $(\psi \otimes b_i^*)(z) = \psi(y_i)$ is nonnegative. So $y_i$ is in the double dual of $C_1$, which is $C_1$ by the bipolar theorem for a pairing, applied to $F$ and its dual. So each term $y_i \otimes b_i$ is in the minimal tensor product, and so is $z$. $\square$

::: mathlib
`PointedCone.minTensorProduct_eq_max_of_simplicial_generating_right` · `Mathlib.Analysis.Convex.Cone.TensorProduct`

The cones are `C₁ : ProperCone ℝ F` and `C₂ : PointedCone ℝ E`, with the hypotheses `C₂.IsSimplicial` and `Submodule.span ℝ C₂ = ⊤`. The proof reduces to the left form `PointedCone.minTensorProduct_eq_max_of_simplicial_generating_left` with `PointedCone.minTensorProduct_comm` and `PointedCone.maxTensorProduct_comm`, and that form uses the bipolar theorem `ProperCone.dual_dual_flip` for the pairing `topDualPairing ℝ F`.

<?decl PointedCone.minTensorProduct_eq_max_of_simplicial_generating_right?>
:::

### Examples

**Example (the positive orthant).** Let $C = \{x \in \mathbb{R}^n : x_i \ge 0 \text{ for all } i\}$ with the dot product. A vector $y$ is in $C^{\circ}$ if and only if $\sum_i x_i y_i \ge 0$ for all $x \in C$. Take $x = e_j$, the $j$th basis vector: this gives $y_j \ge 0$. Conversely, $y_j \ge 0$ for all $j$ gives $\sum_i x_i y_i \ge 0$ for $x \in C$. So $C^{\circ} = C$, and $C^{\circ\circ} = C$ as the theorem says. For $x_0 = (1, -2)$ in $\mathbb{R}^2$, the lemma of Farkas asks for $y \in C^{\circ}$ with $\langle x_0, y \rangle < 0$, and $y = (0, 1)$ gives $\langle x_0, y \rangle = -2$.

**Example (a cone in the plane).** Let $C$ be the cone in $\mathbb{R}^2$ generated by $(1, 0)$ and $(1, 1)$, that is the set of $(a + b, b)$ with $a, b \ge 0$, or the set of $(u, v)$ with $0 \le v \le u$. A vector $y = (p, q)$ is in $C^{\circ}$ if and only if $p \ge 0$ and $p + q \ge 0$, since it suffices to test the two generators. The cone $C^{\circ}$ is generated by $(0, 1)$ and $(1, -1)$. A vector $(u, v)$ is in $C^{\circ\circ}$ if and only if $v \ge 0$ and $u - v \ge 0$, which is the description of $C$. The point $x_0 = (1, 2)$ is not in $C$, and $y = (1, -1) \in C^{\circ}$ gives $\langle x_0, y \rangle = -1 < 0$.

**Counterexample (a set that is not closed).** Let $s = \{(u, v) \in \mathbb{R}^2 : v > 0\} \cup \{(0, 0)\}$. This is a convex cone that contains $0$, but it is not closed. Its inner dual is the ray of the vectors $(0, q)$ with $q \ge 0$, and the double dual is the closed half plane $v \ge 0$. So $s^{\circ\circ} \ne s$, and the bipolar theorem needs the closed cone.

**Example (tensor products of orthants).** Let $C_1$ and $C_2$ be the positive orthants of $\mathbb{R}^m$ and $\mathbb{R}^n$. Identify $\mathbb{R}^m \otimes \mathbb{R}^n$ with the $m \times n$ matrices, so that $x \otimes y$ is the matrix $x y^{T}$. The orthant is simplicial and spans the space, so the proposition says that the two tensor products agree. Both are the cone of matrices with nonnegative entries: such a matrix is $\sum_{i,j} M_{ij} e_i e_j^{T}$, and the functional $e_i^* \otimes e_j^*$ reads the entry $M_{ij}$.

### The library around it

The general dual `ProperCone.dual` and its algebra are in `Mathlib.Analysis.Convex.Cone.Dual`, with `ProperCone.mem_dual` and the easy inclusion `ProperCone.subset_dual_dual`. Section 5 of this chapter lists these names. The inner dual `ProperCone.innerDual` has the membership lemma `ProperCone.mem_innerDual` and reverses inclusions by `ProperCone.innerDual_le_innerDual`. The relative form of the lemma of Farkas is `ProperCone.relative_hyperplane_separation`, and `ProperCone.hyperplane_separation_of_notMem` gives the separating vector for a point outside an image cone. The definitions of the tensor products are `PointedCone.minTensorProduct` and `PointedCone.maxTensorProduct`, the membership lemmas are `PointedCone.tmul_mem_minTensorProduct` and `PointedCone.mem_maxTensorProduct`, and the simplicial cones are `PointedCone.IsSimplicial`. The coordinate functionals of a basis are in the dual cone by `PointedCone.basis_coord_mem_dual`.

### Exercises

1. (A) Compute the inner dual of the cone $\{(u, v) \in \mathbb{R}^2 : |v| \le u\}$, and check the bipolar theorem for it.
2. (A) Show that $(s \cup t)^{\circ} = s^{\circ} \cap t^{\circ}$ for subsets $s, t$ of a real Hilbert space.
3. (A) Show that the inner dual of a closed subspace $V$ of a real Hilbert space is its orthogonal complement $V^{\perp}$. Deduce $V^{\perp\perp} = V$ from the bipolar theorem.
4. (B) Let $A$ be a real $m \times n$ matrix and $b \in \mathbb{R}^m$. Prove the lemma of Farkas in its linear programming form: either $Ax = b$ has a solution $x \ge 0$, or there is $y$ with $A^{T} y \ge 0$ and $\langle b, y \rangle < 0$, but not both. Use that the cone $\{Ax : x \ge 0\}$ is closed.
5. (B) Show that $s^{\circ\circ}$ is the closure of the convex cone generated by $s$, for each subset $s$ of a real Hilbert space.
6. (B) Let $C_1$ and $C_2$ be proper cones in a real Hilbert space. Show that $(C_1 \cap C_2)^{\circ}$ is the closure of $C_1^{\circ} + C_2^{\circ}$.
7. (C) Let $C$ be the cone of positive semidefinite symmetric $2 \times 2$ real matrices with the inner product $\langle A, B \rangle = \operatorname{tr}(AB)$. Show that $C^{\circ} = C$.

### Notes and history

The lemma of Farkas is the basic theorem of the duality of linear programming, and the bipolar theorem for cones is its form for closed convex cones in general spaces. The proofs here follow the standard route through the theorem of Hahn and Banach. The minimal and maximal tensor products of cones come from the study of entanglement in general probabilistic theories, where the equality of the two tensor products for simplicial cones says that a classical system has no entangled states.

### Reference

<?reference?>
