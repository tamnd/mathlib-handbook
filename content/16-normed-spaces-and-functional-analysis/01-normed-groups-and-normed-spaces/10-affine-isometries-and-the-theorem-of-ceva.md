---
title: Normed torsors, affine isometries and the theorem of Ceva
kind: theory
modules:
  - Mathlib.Analysis.Normed.Group.AddTorsor
  - Mathlib.Analysis.Normed.Affine.Isometry
  - Mathlib.Analysis.Normed.Affine.Ceva
explains:
  E3: [NormedAddTorsor, AffineIsometryEquiv, AffineIsometryEquiv.instGroup, Affine.Triangle.prod_dist_div_dist_eq_one_of_mem_line_of_mem_line]
  E2: []
  E1: auto
families: []
requires: [V07, V13]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Normed torsors, affine isometries and the theorem of Ceva

### Overview

Section 9 surveys the files on normed torsors. This section gives the full theory of three of their objects. The first is the normed torsor itself: an affine space whose vectors form a normed group, with the distance of two points equal to the norm of their difference. The second is the affine isometric equivalence, a bijection that keeps the affine structure and the distance. The maps of a space onto itself of this kind form a group, and the section proves it. The third is the theorem of Ceva on a triangle: if three lines from the vertices to the opposite sides meet at one point, the product of the three ratios in which they divide the sides is $1$. The proof uses barycentric coordinates, and it works over each normed field.

### Definitions

In this section $\mathbb{K}$ is a normed field, $V$ is a seminormed group with a normed space structure over $\mathbb{K}$, and $P$ is a set. For points $p, q$ of an affine space over $V$, the vector $p - q \in V$ is the vector from $q$ to $p$, and $v + p$ is the translate of $p$ by $v \in V$.

**Definition (Normed torsor).** Let $P$ be a pseudometric space. A *normed torsor* over $V$ on $P$ is an action $(v, p) \mapsto v + p$ of the additive group $V$ on $P$ such that:

- for each $p, q \in P$ there is exactly one $v \in V$ with $v + q = p$, written $v = p - q$;
- $d(p, q) = \|p - q\|$ for all $p, q \in P$.

The first condition says that $P$ is an affine space over $V$: the action is free and transitive. The second condition ties the metric of $P$ to the norm of $V$. A Euclidean plane is the model. It has no origin, but the difference of two of its points is a vector of $\mathbb{R}^2$, and the distance is the length of that vector.

The first properties follow from the rules $(v + p) - p = v$ and $(v + p) - (v + q) = p - q$ of an affine space. For $v \in V$ and $p, q \in P$:

1. $d(v + p, v + q) = d(p, q)$, so each translation is an isometry;
2. $d(v + p, p) = \|v\|$;
3. $d(v + p, w + p) = \|v - w\|$.

For (1), $d(v + p, v + q) = \|(v + p) - (v + q)\| = \|p - q\| = d(p, q)$. For (2), $d(v + p, p) = \|(v + p) - p\| = \|v\|$. For (3), $(v + p) - (w + p) = v - w$, since $(v - w) + (w + p) = v + p$. So the map $v \mapsto v + p$ is an isometry of $V$ onto $P$ for each base point $p$. A normed torsor is a normed group with its origin forgotten.

::: mathlib
`NormedAddTorsor` · `Mathlib.Analysis.Normed.Group.AddTorsor`

`NormedAddTorsor V P` takes `[SeminormedAddCommGroup V]` and `[PseudoMetricSpace P]` as parameters. It extends `AddTorsor V P` with the field `dist_eq_norm'`, and the lemma `dist_eq_norm_vsub V x y : dist x y = ‖x -ᵥ y‖` states it with `V` explicit. The vector difference is written `p -ᵥ q` and the action `v +ᵥ p`. The metric is data of `P`, as for a normed group in Section 1, so the class only asks that it agrees with the norm.

<?decl NormedAddTorsor?>
:::

**Definition (Affine isometric equivalence).** Let $P$ and $P_2$ be normed torsors over normed spaces $V$ and $V_2$ over $\mathbb{K}$. An *affine isometric equivalence* $f : P \to P_2$ is a bijection with a linear map $\ell : V \to V_2$, its *linear part*, such that

- $f(v + p) = \ell(v) + f(p)$ for all $v \in V$ and $p \in P$;
- $\ell$ is a bijection and $\|\ell(v)\| = \|v\|$ for each $v \in V$.

The first condition says that $f$ is an affine map. The second says that $\ell$ is a linear isometric equivalence. The definition asks for a condition on the vectors only, and the metric condition on the points follows: $f(p) - f(q) = \ell(p - q)$, so
$$d(f(p), f(q)) = \|\ell(p - q)\| = \|p - q\| = d(p, q).$$
So $f$ is an isometry of $P$ onto $P_2$. The inverse map is affine with linear part $\ell^{-1}$: if $q = f(p)$ and $w = \ell(v)$, then $f^{-1}(w + q) = f^{-1}(f(v + p)) = v + p = \ell^{-1}(w) + f^{-1}(q)$. The theorem of Mazur and Ulam of Section 9 says that over $\mathbb{R}$ each surjective isometry is of this form.

::: mathlib
`AffineIsometryEquiv` · `Mathlib.Analysis.Normed.Affine.Isometry`

`AffineIsometryEquiv 𝕜 P P₂`, with notation `P ≃ᵃⁱ[𝕜] P₂`, extends the affine equivalence `P ≃ᵃ[𝕜] P₂` with the field `norm_map : ∀ x, ‖linear x‖ = ‖x‖`. The linear part as an isometry is `AffineIsometryEquiv.linearIsometryEquiv`, and `AffineIsometryEquiv.dist_map` gives `dist (e x) (e y) = dist x y`. The maps `AffineIsometryEquiv.toAffineEquiv` and `AffineIsometryEquiv.toIsometryEquiv` forget one of the two structures.

<?decl AffineIsometryEquiv?>
:::

**Definition (Triangle and barycentric coordinates).** A *triangle* in an affine space $P$ over $\mathbb{K}$ is a family $A_0, A_1, A_2$ of points that is affinely independent: the vectors $A_1 - A_0$ and $A_2 - A_0$ are linearly independent. Indices are taken modulo $3$. The *line* through two points $a \neq b$ is $\{a + s(b - a) : s \in \mathbb{K}\}$.

Each point $x$ of the plane $A_0 + \operatorname{span}(A_1 - A_0, A_2 - A_0)$ has a unique expression $x = A_0 + w_1(A_1 - A_0) + w_2(A_2 - A_0)$, by the linear independence. With $w_0 = 1 - w_1 - w_2$ write $x = w_0A_0 + w_1A_1 + w_2A_2$. The numbers $w_0, w_1, w_2$ with $w_0 + w_1 + w_2 = 1$ are the *barycentric coordinates* of $x$. A point lies on the line through $A_{i+1}$ and $A_{i+2}$ exactly when its coordinate $w_i$ is $0$.

### Theorems and proofs

**Theorem (The affine isometric equivalences form a group).** Let $P$ be a normed torsor over a normed space $V$ over $\mathbb{K}$. The affine isometric equivalences of $P$ onto itself form a group under composition, with the identity as unit and the inverse map as inverse.

*Proof.* Let $f$ and $g$ be affine isometric equivalences of $P$ with linear parts $\ell$ and $m$. The composite $f \circ g$ is a bijection. It is affine with linear part $\ell \circ m$, since $f(g(v + p)) = f(m(v) + g(p)) = \ell(m(v)) + f(g(p))$. The map $\ell \circ m$ is a linear bijection, and $\|\ell(m(v))\| = \|m(v)\| = \|v\|$. So $f \circ g$ is an affine isometric equivalence. The identity is one, with linear part the identity of $V$. The inverse $f^{-1}$ is one, with linear part $\ell^{-1}$, by the computation after the definition and by $\|\ell^{-1}(w)\| = \|\ell(\ell^{-1}(w))\| = \|w\|$. Composition of maps is associative, the identity is a unit for it, and $f \circ f^{-1} = f^{-1} \circ f = \mathrm{id}$. So the group axioms hold. $\square$

::: mathlib
`AffineIsometryEquiv.instGroup` · `Mathlib.Analysis.Normed.Affine.Isometry`

The instance `Group (P ≃ᵃⁱ[𝕜] P)` has `mul e₁ e₂ := e₂.trans e₁`, so the product `e * e'` is the composite that applies `e'` first. The unit is `AffineIsometryEquiv.refl 𝕜 P` and the inverse is `AffineIsometryEquiv.symm`. The lemmas `AffineIsometryEquiv.coe_mul` and `AffineIsometryEquiv.coe_one` compute the underlying maps.

<?decl AffineIsometryEquiv.instGroup?>
:::

The theorem of Ceva needs one lemma on lines, which uses only linear algebra.

**Lemma (Two lines meet in at most one point).** Let $L$ and $L'$ be two different lines in an affine space. Then $L \cap L'$ has at most one point. In particular, let $A_0, A_1, A_2$ be a triangle. Then $A_i$ is not on the line through $A_{i+1}$ and $A_{i+2}$, and a line through $A_i$ meets the line through $A_{i+1}$ and $A_{i+2}$ in at most one point.

*Proof.* Let $x \neq y$ be two points of $L \cap L'$. A line contains the line through each two of its distinct points, and that line is all of it: if $L = \{a + s(b - a)\}$ and $x = a + s_1(b - a)$, $y = a + s_2(b - a)$ with $s_1 \neq s_2$, then $y - x = (s_2 - s_1)(b - a)$, so the points $x + t(y - x)$ run over all of $L$. So $L$ and $L'$ are both the line through $x$ and $y$, and $L = L'$. For the triangle, if $A_i = A_{i+1} + s(A_{i+2} - A_{i+1})$, then the barycentric coordinate $w_i$ of $A_i$ is $0$, and it is also $1$. This contradicts uniqueness. So the line through $A_i$ is different from the opposite line, and the first part applies. $\square$

**Theorem (Ceva).** Let $A_0, A_1, A_2$ be a triangle in a normed torsor $P$ over a normed space over $\mathbb{K}$, where $P$ is a metric space. For each $i$ let $p_i$ be a point on the line through $A_{i+1}$ and $A_{i+2}$ with $p_i \neq A_{i+2}$. Let $p'$ be a point that lies on the line through $A_i$ and $p_i$ for each $i$. Then
$$\prod_{i=0}^{2} \frac{d(A_{i+1}, p_i)}{d(p_i, A_{i+2})} = 1.$$

The idea of the proof is to compute each $p_i$ in the barycentric coordinates $w_0, w_1, w_2$ of $p'$. The ratio at $p_i$ then is $|w_{i+2}| / |w_{i+1}|$, and the product of the three ratios cancels.

*Proof.* Step 1: $p'$ is not a vertex. By the lemma, $A_i$ is not on the opposite line, so $p_i \neq A_i$, and the line through $A_i$ and $p_i$ is well defined. Suppose that $p' = A_j$ for some $j$, and let $i = j + 1$. Then $A_j$ is on the line $L$ through $A_{i}$ and $p_{i}$. The point $p_i$ is on the line $L'$ through $A_{i+1}$ and $A_{i+2} = A_j$. So $A_j$ and $p_i$ are both in $L \cap L'$. The line $L$ passes through $A_i$, so $L \neq L'$ by the lemma, and $L \cap L'$ has at most one point. So $p_i = A_j = A_{i+2}$, which the hypothesis excludes.

Step 2: the coordinates of $p_i$. The point $p'$ lies on the line through $A_0$ and $p_0$, which is in the plane of the triangle. Let $w_0, w_1, w_2$ be its barycentric coordinates. Fix $i$. By Step 1, $p' \neq A_i$, and $p'$ is on the line through $A_i$ and $p_i$. So that line is also the line through $A_i$ and $p'$, and $p_i = A_i + s(p' - A_i)$ for some $s \in \mathbb{K}$. In barycentric coordinates, $p_i$ has the coordinate $1 - s + sw_i$ at $A_i$, $sw_{i+1}$ at $A_{i+1}$ and $sw_{i+2}$ at $A_{i+2}$. Since $p_i$ is on the line through $A_{i+1}$ and $A_{i+2}$, its coordinate at $A_i$ is $0$. With $w_i = 1 - w_{i+1} - w_{i+2}$ this reads $s(w_{i+1} + w_{i+2}) = 1$. So $p_i = A_{i+2} + sw_{i+1}(A_{i+1} - A_{i+2})$.

Step 3: the ratios. From Step 2,
$$p_i - A_{i+2} = sw_{i+1}(A_{i+1} - A_{i+2}), \qquad A_{i+1} - p_i = (1 - sw_{i+1})(A_{i+1} - A_{i+2}) = sw_{i+2}(A_{i+1} - A_{i+2}).$$
Let $c_i = d(A_{i+1}, A_{i+2})$. This is positive, since $P$ is a metric space and $A_{i+1} \neq A_{i+2}$. By homogeneity of the norm, $d(p_i, A_{i+2}) = |s|\,|w_{i+1}|\,c_i$ and $d(A_{i+1}, p_i) = |s|\,|w_{i+2}|\,c_i$. The hypothesis $p_i \neq A_{i+2}$ gives $s \neq 0$ and $w_{i+1} \neq 0$. So
$$\frac{d(A_{i+1}, p_i)}{d(p_i, A_{i+2})} = \frac{|w_{i+2}|}{|w_{i+1}|}.$$
The product over $i = 0, 1, 2$ is $\dfrac{|w_2|\,|w_0|\,|w_1|}{|w_1|\,|w_2|\,|w_0|} = 1$. $\square$

The hypothesis $p_i \neq A_{i+2}$ is needed for the quotients to make sense. Mathlib uses the convention $a / 0 = 0$, and without the hypothesis the product could be $0$.

::: mathlib
`Affine.Triangle.prod_dist_div_dist_eq_one_of_mem_line_of_mem_line` · `Mathlib.Analysis.Normed.Affine.Ceva`

For `t : Affine.Triangle 𝕜 P`, `p : Fin 3 → P` and `p' : P`, the hypotheses are `∀ i, p i ≠ t.points (i + 2)`, `∀ i, p i ∈ line[𝕜, t.points (i + 1), t.points (i + 2)]` and `∀ i, p' ∈ line[𝕜, t.points i, p i]`. The conclusion is `∏ i, dist (t.points (i + 1)) (p i) / dist (p i) (t.points (i + 2)) = 1`. The indices live in `Fin 3`, so `i + 2` is taken modulo $3$, as in the text. The form with products of distances and no quotient is `Affine.Triangle.prod_dist_eq_prod_dist_of_mem_line_of_mem_line`.

<?decl Affine.Triangle.prod_dist_div_dist_eq_one_of_mem_line_of_mem_line?>
:::

### Examples

**Example (A normed group as a torsor).** Each seminormed group $V$ is a normed torsor over itself, with $v + p$ the sum and $p - q$ the difference. The condition $d(p, q) = \|p - q\|$ is the definition of the metric of $V$ in Section 1. In Mathlib this is the instance `SeminormedAddCommGroup.toNormedAddTorsor`. Here the torsor has an origin, but the theory does not use it.

**Example (A plane without origin).** Let $P = \{(x, y, 1) : x, y \in \mathbb{R}\} \subseteq \mathbb{R}^3$ with the Euclidean distance, and $V = \{(a, b, 0)\}$ with the Euclidean norm. The action $(a, b, 0) + (x, y, 1) = (x + a, y + b, 1)$ is free and transitive, and $p - q$ is the difference in $\mathbb{R}^3$, a vector of $V$. The distance of $P$ is the norm of this difference. So $P$ is a normed torsor over $V$. The set $P$ is not a vector space, since it does not contain $0$.

**Example (Isometries of the line).** The affine isometric equivalences of $\mathbb{R}$ are the maps $f(x) = \varepsilon x + b$ with $\varepsilon = \pm 1$ and $b \in \mathbb{R}$. Indeed the linear part is a linear isometry of $\mathbb{R}$, so it is $x \mapsto \pm x$. The point reflection through $a$ is $s_a(x) = 2a - x$. For two points $a, b$, the composite is $s_a(s_b(x)) = 2a - (2b - x) = x + 2(a - b)$, a translation. So the group of the theorem is not commutative: $s_a \circ s_b$ is translation by $2(a - b)$ and $s_b \circ s_a$ is translation by $2(b - a)$.

**Example (A rotation about a point).** In $\mathbb{C}$, as a real normed space, let $f(z) = c + e^{i\theta}(z - c)$ for a center $c$ and an angle $\theta$. It is affine with linear part $v \mapsto e^{i\theta}v$, which is a real linear bijection with $|e^{i\theta}v| = |v|$. So $f$ is an affine isometric equivalence. Two rotations about the same center compose to the rotation by the sum of the angles.

**Example (Ceva for a point inside a triangle).** In $\mathbb{R}^2$ let $A_0 = (0, 0)$, $A_1 = (1, 0)$, $A_2 = (0, 1)$ and $p' = (\tfrac14, \tfrac14)$. Its barycentric coordinates are $w_0 = \tfrac12$, $w_1 = w_2 = \tfrac14$. The line from $A_1$ through $p'$ meets the side $A_2A_0$, the $y$-axis, at $p_1 = (0, \tfrac13)$. So $d(A_2, p_1) = \tfrac23$ and $d(p_1, A_0) = \tfrac13$, with ratio $2 = w_0/w_2$. In the same way $p_0 = (\tfrac12, \tfrac12)$ with ratio $1 = w_2/w_1$, and $p_2 = (\tfrac13, 0)$ with ratio $\tfrac{1/3}{2/3} = \tfrac12 = w_1/w_0$. The product is $1 \cdot 2 \cdot \tfrac12 = 1$.

**Counterexample (Lines that do not meet).** In the same triangle let $p_0 = (\tfrac12, \tfrac12)$ and $p_1 = (0, \tfrac12)$, the midpoints, and let $p_2 = (\tfrac13, 0)$. The ratios are $1$, $1$ and $\tfrac12$, with product $\tfrac12$. So the three lines from the vertices to the $p_i$ do not meet at one point. The two medians meet at the centroid $(\tfrac13, \tfrac13)$, and the line from $A_2$ to $p_2$ misses it. A converse of the theorem holds over $\mathbb{R}$ with signed ratios, as Exercise 6 shows. With the unsigned ratios of the theorem it fails, since a point $p_i$ outside a side and a point inside it can give the same ratio.

### The library around it

The table of distance rules in Section 9 gives the Lean names of the first properties of a normed torsor. The translations are the affine isometric equivalences `AffineIsometryEquiv.vaddConst` and `AffineIsometryEquiv.constVAdd`, and the point reflection is `AffineIsometryEquiv.pointReflection`. A linear isometric equivalence becomes an affine one by `LinearIsometryEquiv.toAffineIsometryEquiv`. The barycentric coordinates of the proof of Ceva are the coordinates of an affine basis in the linear algebra library, and a triangle is the type `Affine.Triangle 𝕜 P`, a simplex of dimension $2$, built on `AffineIndependent`. The proof in Mathlib writes each point on a line with `AffineMap.lineMap`.

### Exercises

1. (A) Let $P$ be a normed torsor over $V$. Show that $d(v + p, w + q) \le \|v - w\| + d(p, q)$.
2. (A) Show that $x \mapsto -x + 3$ and $x \mapsto x - 1$ are affine isometric equivalences of $\mathbb{R}$, and compute both composites.
3. (B) Show that each affine isometric equivalence $f$ of a normed torsor $P$ is determined by its linear part and the value $f(p)$ at one point $p$. Deduce that the translations form a normal subgroup of the group of the theorem.
4. (B) Show that the medians of a triangle in $\mathbb{R}^2$ meet at the point with barycentric coordinates $(\tfrac13, \tfrac13, \tfrac13)$, and check the theorem of Ceva for them.
5. (B) Over the field $\mathbb{Q}_3$ with the $3$-adic norm, let $p'$ be the point of a triangle with barycentric coordinates $(\tfrac13, \tfrac13, \tfrac13)$. Compute the three ratios of the theorem of Ceva and check that their product is $1$.
6. (C) Prove the converse of the theorem of Ceva over $\mathbb{R}$ with signed ratios: if $p_i = A_{i+2} + t_i(A_{i+1} - A_{i+2})$ with $\prod_i t_i/(1 - t_i) = 1$ and the lines from $A_0$ to $p_0$ and from $A_1$ to $p_1$ meet, then the line from $A_2$ to $p_2$ passes through their common point.

### Notes and history

The theorem has the name of Giovanni Ceva in the textbooks of plane geometry. The usual proofs use areas or the theorem of Menelaus. The proof by barycentric coordinates of this section needs no notion of area, so it works over each normed field. The group of affine isometric equivalences of the Euclidean plane is the Euclidean group of the plane.

### Reference

<?reference?>
