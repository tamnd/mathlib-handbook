---
title: Faces of product cones and tensor products
kind: theory
modules:
  - Mathlib.Geometry.Convex.Cone.Face.Lattice
  - Mathlib.Geometry.Convex.Cone.TensorProduct
explains:
  E3: [PointedCone.Face.prodOrderIso]
  E2: [PointedCone.Face.prod, PointedCone.Face.fst, PointedCone.Face.snd, PointedCone.minTensorProduct_le_maxTensorProduct]
  E1: auto
lower:
  PointedCone.Face.prod: "A construction that the order isomorphism of face lattices contains as its inverse, so the theorem on that isomorphism carries it."
  PointedCone.Face.fst: "A projection of a face that the order isomorphism of face lattices contains as its first component, so the theorem on that isomorphism carries it."
  PointedCone.Face.snd: "The second projection of a face, the mirror image of the first projection under the swap of the two factors."
  PointedCone.minTensorProduct_le_maxTensorProduct: "A two line consequence of the facts that the maximal product contains each elementary tensor and is a pointed cone."
families: []
requires: [V07, V22.C06, V22.C07]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Faces of product cones and tensor products

### Overview

Section 2 of this chapter defines the faces of a pointed cone and shows that they form a complete lattice. This section computes the faces of a product cone $C_1 \times C_2$. Each face of the product is the product of a face of $C_1$ and a face of $C_2$, and the two factors are the projections of the face. So the face lattice of $C_1 \times C_2$ is the product of the two face lattices. Mathlib states this as an order isomorphism. The section then returns to the two tensor products of cones from Section 2. It proves again that the minimal product is in the maximal product, and it shows how the two products behave under linear maps.

The product of cones is the simplest way to build a cone from two cones. The orthant $\mathbb{R}^d_{\ge 0}$ is the product of $d$ copies of the ray $\mathbb{R}_{\ge 0}$, and a half-plane is the product of a line and a ray. The theorem of this section gives the faces of these cones with no further work.

### Definitions

Let $R$ be an ordered field, for example $\mathbb{Q}$ or $\mathbb{R}$, and let $M$ and $N$ be $R$-modules. In Mathlib, $R$ can be a division ring with a linear order. A pointed cone is a submodule over the nonnegative scalars, as in Section 2. A face $F$ of a pointed cone $C$ is a pointed cone $F \le C$ such that $x, y \in C$, $a > 0$ and $ax + y \in F$ imply $x \in F$. Write $\mathrm{Face}(C)$ for the set of faces of $C$, ordered by inclusion.

**Definition (product cone).** Let $C_1 \subseteq M$ and $C_2 \subseteq N$ be pointed cones. The *product cone* is $C_1 \times C_2 = \{(x, y) \in M \times N : x \in C_1,\ y \in C_2\}$.

The product cone is a pointed cone in $M \times N$, because the operations on $M \times N$ act on each component. In Mathlib it is the product of submodules, `C₁.prod C₂`.

Write $\pi_1 : M \times N \to M$ and $\pi_2 : M \times N \to N$ for the two projections. They are linear maps.

**Definition (`PointedCone.Face.prod`).** Let $F_1$ be a face of $C_1$ and $F_2$ a face of $C_2$. The *product face* is $F_1 \times F_2$, as a face of $C_1 \times C_2$.

The product face is the inverse map of the order isomorphism below. The lemma on products of faces shows that it is a face.

**Definition (`PointedCone.Face.fst` and `PointedCone.Face.snd`).** Let $G$ be a face of $C_1 \times C_2$. Its *first projection* is $\pi_1(G)$, as a face of $C_1$. Its *second projection* is $\pi_2(G)$, as a face of $C_2$.

The two projections give the forward map of the order isomorphism below. The lemma on projections of faces shows that they are faces.

The product order on $\mathrm{Face}(C_1) \times \mathrm{Face}(C_2)$ is the order by components: $(F_1, F_2) \le (F_1', F_2')$ if and only if $F_1 \subseteq F_1'$ and $F_2 \subseteq F_2'$.

### Theorems and proofs

**Lemma (products of faces).** Let $F_1$ be a face of $C_1$ and $F_2$ a face of $C_2$. Then $F_1 \times F_2$ is a face of $C_1 \times C_2$.

*Proof.* The set $F_1 \times F_2$ is a pointed cone, and it is in $C_1 \times C_2$ because $F_1 \le C_1$ and $F_2 \le C_2$. Let $(x_1, x_2)$ and $(y_1, y_2)$ be in $C_1 \times C_2$, and let $a > 0$ with $a(x_1, x_2) + (y_1, y_2) \in F_1 \times F_2$. Then $a x_1 + y_1 \in F_1$ with $x_1, y_1 \in C_1$, so $x_1 \in F_1$ because $F_1$ is a face. In the same way $x_2 \in F_2$. Hence $(x_1, x_2) \in F_1 \times F_2$. $\square$

**Lemma (projections of faces).** Let $G$ be a face of $C_1 \times C_2$. Then $\pi_1(G)$ is a face of $C_1$ and $\pi_2(G)$ is a face of $C_2$.

*Proof.* The image of a pointed cone under a linear map is a pointed cone, so $\pi_1(G)$ is a pointed cone. It is in $\pi_1(C_1 \times C_2) = C_1$. Let $x, y \in C_1$ and $a > 0$ with $ax + y \in \pi_1(G)$. Choose $z$ with $(ax + y, z) \in G$. Then $z \in C_2$, because $G \le C_1 \times C_2$. Write $(ax + y, z) = a(x, 0) + (y, z)$. Both $(x, 0)$ and $(y, z)$ are in $C_1 \times C_2$, because $0 \in C_2$. The face property of $G$ gives $(x, 0) \in G$, so $x = \pi_1(x, 0) \in \pi_1(G)$. For $\pi_2(G)$, apply the same argument to the face of $C_2 \times C_1$ that the swap $(x, y) \mapsto (y, x)$ gives. $\square$

**Lemma (projections of a product face).** Let $F_1$ be a face of $C_1$ and $F_2$ a face of $C_2$. Then $\pi_1(F_1 \times F_2) = F_1$ and $\pi_2(F_1 \times F_2) = F_2$.

*Proof.* Each point of $F_1 \times F_2$ has its first component in $F_1$, so $\pi_1(F_1 \times F_2) \subseteq F_1$. Conversely, let $x \in F_1$. Then $(x, 0) \in F_1 \times F_2$, because $0 \in F_2$, and $\pi_1(x, 0) = x$. The second claim is the same with the factors swapped. $\square$

**Lemma (a face is the product of its projections).** Let $G$ be a face of $C_1 \times C_2$. Then $\pi_1(G) \times \pi_2(G) = G$.

*Proof.* If $(x_1, x_2) \in G$, then $x_1 \in \pi_1(G)$ and $x_2 \in \pi_2(G)$. So $G \subseteq \pi_1(G) \times \pi_2(G)$. Conversely, let $x_1 \in \pi_1(G)$ and $x_2 \in \pi_2(G)$. Choose $y$ with $(x_1, y) \in G$ and $z$ with $(z, x_2) \in G$. The sum $(x_1 + z, y + x_2)$ is in $G$, because $G$ is a pointed cone. Write this sum as $1 \cdot (x_1, x_2) + (z, y)$. Here $x_1 \in C_1$ and $x_2 \in C_2$ by the lemma on projections, and $z \in C_1$ and $y \in C_2$ because $G \le C_1 \times C_2$. So $(x_1, x_2)$ and $(z, y)$ are in $C_1 \times C_2$. The face property of $G$ with $a = 1$ gives $(x_1, x_2) \in G$. $\square$

The proof of the second inclusion needs the face property. For a pointed cone $K \le C_1 \times C_2$ that is not a face, $K$ can be smaller than $\pi_1(K) \times \pi_2(K)$. The third example below shows this.

**Theorem (faces of a product cone).** Let $C_1 \subseteq M$ and $C_2 \subseteq N$ be pointed cones. The map $G \mapsto (\pi_1(G), \pi_2(G))$ is an order isomorphism from $\mathrm{Face}(C_1 \times C_2)$ to $\mathrm{Face}(C_1) \times \mathrm{Face}(C_2)$. Its inverse is $(F_1, F_2) \mapsto F_1 \times F_2$.

::: mathlib
`PointedCone.Face.prodOrderIso` · `Mathlib.Geometry.Convex.Cone.Face.Lattice`

`prodOrderIso C D` is an order isomorphism `Face (C.prod D) ≃o Face C × Face D`. Its forward map is `G ↦ (G.fst, G.snd)` and its inverse is `Face.prod`. The two inverse laws are `PointedCone.Face.fst_prod`, `PointedCone.Face.snd_prod` and `PointedCone.Face.fst_prod_snd`.

<?decl PointedCone.Face.prodOrderIso?>
:::

*Proof.* By the lemma on projections of faces, the forward map sends faces of $C_1 \times C_2$ to pairs of faces. By the lemma on products of faces, the inverse map sends pairs of faces to faces of $C_1 \times C_2$. The lemma on the projections of a product face says that the forward map undoes the inverse map. The lemma that a face is the product of its projections says that the inverse map undoes the forward map. So the two maps are inverse bijections.

It remains to show that the forward map preserves and reflects the order. Let $G \subseteq G'$ be faces of $C_1 \times C_2$. Then $\pi_1(G) \subseteq \pi_1(G')$ and $\pi_2(G) \subseteq \pi_2(G')$, because the image of a smaller set is smaller. Conversely, let $\pi_1(G) \subseteq \pi_1(G')$ and $\pi_2(G) \subseteq \pi_2(G')$. The product of sets is monotone in each factor, so $\pi_1(G) \times \pi_2(G) \subseteq \pi_1(G') \times \pi_2(G')$. By the lemma that a face is the product of its projections, this inclusion is $G \subseteq G'$. $\square$

An order isomorphism of lattices preserves the meet, the join, the bottom and the top. So the theorem gives the lattice operations on $\mathrm{Face}(C_1 \times C_2)$ by components. The top face of $C_1 \times C_2$ is $C_1 \times C_2$. Its bottom face is the product of the bottom faces. By `PointedCone.Face.lineal_eq_bot`, the bottom face of a cone is its lineality space. So the lineality space of $C_1 \times C_2$ is the product of the two lineality spaces.

**Corollary (counting faces).** If $C_1$ has $n$ faces and $C_2$ has $m$ faces, then $C_1 \times C_2$ has $nm$ faces.

*Proof.* The theorem gives a bijection from $\mathrm{Face}(C_1 \times C_2)$ to $\mathrm{Face}(C_1) \times \mathrm{Face}(C_2)$, and the second set has $nm$ elements. $\square$

The rest of this section uses the tensor products of Section 2. Let $R$ be a commutative ordered field, and let $G$ and $H$ be $R$-modules. For pointed cones $C_1 \subseteq G$ and $C_2 \subseteq H$, the minimal product $C_1 \otimes_{\min} C_2$ is the conic hull of the tensors $x \otimes y$ with $x \in C_1$ and $y \in C_2$. The maximal product $C_1 \otimes_{\max} C_2$ is the set of $z \in G \otimes H$ with $(\varphi \otimes \psi)(z) \ge 0$ for all $\varphi \in C_1^{*}$ and $\psi \in C_2^{*}$.

**Proposition (`PointedCone.minTensorProduct_le_maxTensorProduct`).** For pointed cones $C_1 \subseteq G$ and $C_2 \subseteq H$, the minimal product $C_1 \otimes_{\min} C_2$ is in the maximal product $C_1 \otimes_{\max} C_2$.

*Proof.* Let $x \in C_1$, $y \in C_2$, $\varphi \in C_1^{*}$ and $\psi \in C_2^{*}$. Then $(\varphi \otimes \psi)(x \otimes y) = \varphi(x)\, \psi(y) \ge 0$, as a product of two nonnegative scalars. So the maximal product contains each tensor $x \otimes y$. The maximal product is a dual cone, so it is a pointed cone. The minimal product is the smallest pointed cone that contains these tensors, so it is in the maximal product. $\square$

**Proposition (images under linear maps).** Let $f : G \to G'$ and $g : H \to H'$ be linear maps, and let $f \otimes g$ be the linear map with $(f \otimes g)(x \otimes y) = f(x) \otimes g(y)$. Then $(f \otimes g)(C_1 \otimes_{\min} C_2) \subseteq f(C_1) \otimes_{\min} g(C_2)$ and $(f \otimes g)(C_1 \otimes_{\max} C_2) \subseteq f(C_1) \otimes_{\max} g(C_2)$.

*Proof.* The image of a conic hull under a linear map is the conic hull of the image. The map $f \otimes g$ sends a generator $x \otimes y$ of $C_1 \otimes_{\min} C_2$ to $f(x) \otimes g(y)$, a generator of $f(C_1) \otimes_{\min} g(C_2)$. This gives the first inclusion. For the second, let $z \in C_1 \otimes_{\max} C_2$, $\varphi \in f(C_1)^{*}$ and $\psi \in g(C_2)^{*}$. Then $\varphi \circ f \in C_1^{*}$, because $\varphi(f(x)) \ge 0$ for $x \in C_1$, and in the same way $\psi \circ g \in C_2^{*}$. On each tensor $x \otimes y$, both $(\varphi \otimes \psi) \circ (f \otimes g)$ and $(\varphi \circ f) \otimes (\psi \circ g)$ take the value $\varphi(f(x))\, \psi(g(y))$, so the two linear forms are equal. Hence $(\varphi \otimes \psi)((f \otimes g)(z)) = ((\varphi \circ f) \otimes (\psi \circ g))(z) \ge 0$. $\square$

For the minimal products, the first inclusion is an equality. The image under $f \otimes g$ of the set of generators of $C_1 \otimes_{\min} C_2$ is the set of the tensors $f(x) \otimes g(y)$ with $x \in C_1$ and $y \in C_2$. This is the set of generators of $f(C_1) \otimes_{\min} g(C_2)$, and the image of a conic hull is the conic hull of the image. Mathlib states only the inclusion.

### Examples

**Example (the faces of a ray).** Let $C = \mathbb{R}_{\ge 0} \subseteq \mathbb{R}$. A pointed cone in $C$ is $\{0\}$ or contains some $t > 0$. In the second case it contains $st$ for each $s \ge 0$, so it is all of $C$. Both candidates are faces. For $\{0\}$, let $x, y \ge 0$ and $a > 0$ with $ax + y = 0$. Then $ax = -y \le 0$, so $x = 0$. So $C$ has exactly two faces, $\{0\}$ and $C$.

**Example (the faces of a quadrant).** Let $C = \mathbb{R}^2_{\ge 0} = \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. By the theorem and the first example, the faces of $C$ are the four products $\{0\} \times \{0\}$, $\mathbb{R}_{\ge 0} \times \{0\}$, $\{0\} \times \mathbb{R}_{\ge 0}$ and $C$. These are the origin, the two boundary rays and the whole quadrant. The face lattice is the product of two chains of length one, a square with the origin at the bottom and $C$ at the top. By induction and the corollary on counting faces, $\mathbb{R}^d_{\ge 0}$ has $2^d$ faces.

**Counterexample (a sub-cone that is not a product).** Let $C_1 = C_2 = \mathbb{R}_{\ge 0}$ and let $K = \mathrm{cone}\{(1, 1)\}$, the diagonal ray in the quadrant. Then $\pi_1(K) = \pi_2(K) = \mathbb{R}_{\ge 0}$, so $\pi_1(K) \times \pi_2(K)$ is the whole quadrant, which is larger than $K$. By the lemma that a face is the product of its projections, $K$ is not a face. A direct check agrees: $(1, 1) = 1 \cdot (1, 0) + (0, 1)$ with both terms in the quadrant, but $(1, 0) \notin K$.

**Example (a half-plane).** Let $C = \mathbb{R} \times \mathbb{R}_{\ge 0} = \{(u, v) : v \ge 0\}$, the cone with a lineality space of Section 2. The line $\mathbb{R}$, as a cone in $\mathbb{R}$, has only one face. Indeed, let $F$ be a face of $\mathbb{R}$ and $x \in \mathbb{R}$. Then $1 \cdot x + (-x) = 0 \in F$ with $x, -x \in \mathbb{R}$, so $x \in F$, and $F = \mathbb{R}$. By the theorem, $C$ has two faces: $\mathbb{R} \times \{0\}$ and $C$. The bottom face $\mathbb{R} \times \{0\}$ is the lineality space of $C$, as `PointedCone.Face.lineal_eq_bot` says.

**Example (a wedge in space).** Let $C = \mathbb{R}^2_{\ge 0} \times \mathbb{R} \subseteq \mathbb{R}^3$, the set of $(u, v, w)$ with $u, v \ge 0$. By the second and the fourth examples, $\mathbb{R}^2_{\ge 0}$ has four faces and $\mathbb{R}$ has one. So $C$ has four faces: the $w$-axis, the two half-planes $\{v = 0,\ u \ge 0\}$ and $\{u = 0,\ v \ge 0\}$, and $C$. The $w$-axis is the bottom face and the lineality space.

**Example (two rays).** Let $C_1 = C_2 = \mathrm{cone}\{e_1\} \subseteq \mathbb{R}^2$. As in Section 2, identify $\mathbb{R}^2 \otimes \mathbb{R}^2$ with the $2 \times 2$ matrices by $x \otimes y \mapsto x y^{\mathrm{t}}$, so that $(\varphi \otimes \psi)(Z) = \varphi^{\mathrm{t}} Z \psi$. The minimal product is $\mathrm{cone}\{e_1 e_1^{\mathrm{t}}\}$, the matrices $Z$ with $Z_{11} \ge 0$ and all other entries $0$. The dual of $\mathrm{cone}\{e_1\}$ is the half-plane $\{\varphi : \varphi_1 \ge 0\}$. Let $Z$ be in the maximal product. The forms $\varphi = e_2$ and $\varphi = -e_2$ are both in the dual, so $e_2^{\mathrm{t}} Z \psi = 0$ for each $\psi$ with $\psi_1 \ge 0$. These $\psi$ span $\mathbb{R}^2$, so the second row of $Z$ is $0$. In the same way the second column of $Z$ is $0$. With $\varphi = \psi = e_1$, also $Z_{11} \ge 0$. So the maximal product is equal to the minimal product, though neither cone spans $\mathbb{R}^2$.

### The library around it

The module `Mathlib.Geometry.Convex.Cone.Face.Basic` has the unbundled facts, and `Mathlib.Geometry.Convex.Cone.Face.Lattice` bundles them as faces.

- `PointedCone.IsFaceOf.prod`: the product of two faces is a face of the product cone, as in the lemma on products of faces.
- `PointedCone.IsFaceOf.fst`: the image of a face of $C_1 \times C_2$ under the first projection is a face of $C_1$.
- `PointedCone.IsFaceOf.snd`: the same for the second projection, proved with the swap of the factors.
- `PointedCone.Face.prod`: the product face $F_1 \times F_2$, as a `Face (C₁.prod C₂)`.
- `PointedCone.Face.fst`: the face $\pi_1(G)$ of $C_1$, defined as the image of $G$ under `LinearMap.fst`.
- `PointedCone.Face.snd`: the face $\pi_2(G)$ of $C_2$, defined as the image of $G$ under `LinearMap.snd`.
- `PointedCone.Face.fst_prod`: the first projection of $F_1 \times F_2$ is $F_1$.
- `PointedCone.Face.snd_prod`: the second projection of $F_1 \times F_2$ is $F_2$.
- `PointedCone.Face.fst_prod_snd`: a face of the product cone is the product of its two projections.
- `PointedCone.Face.prod_mono`: the product face is monotone in each factor.
- `PointedCone.Face.lineal_eq_bot`: the bottom face of a cone is its lineality space.
- `PointedCone.minTensorProduct_le_maxTensorProduct`: the minimal product is in the maximal product, proved with `Submodule.span_le` and `PointedCone.tmul_subset_maxTensorProduct`.
- `PointedCone.minTensorProduct_map_le`: the first inclusion of the proposition on images under linear maps.
- `PointedCone.maxTensorProduct_map_le`: the second inclusion of the proposition on images under linear maps.

The index has no result that relates tensor products of cones to products of cones, and no description of the faces of a tensor product.

### Exercises

1. (B) Let $C_1$ and $C_2$ be pointed cones and let $G, G'$ be faces of $C_1 \times C_2$. Use the theorem on faces of a product cone and the fact that the meet of faces is the intersection to show that $\pi_1(G \cap G') = \pi_1(G) \cap \pi_1(G')$.
2. (B) Let $C \subseteq M$ be a pointed cone and let $\{0\} \subseteq N$ be the zero cone. Show that $\{0\}$ has exactly one face, and deduce that $F \mapsto F \times \{0\}$ is an order isomorphism from $\mathrm{Face}(C)$ to $\mathrm{Face}(C \times \{0\})$.
3. (B) Show without the theorem that the lineality space of $C_1 \times C_2$ is the product of the lineality spaces of $C_1$ and $C_2$. Compare with the remark after the theorem.
4. (B) Let $C_1 = \mathrm{cone}\{(1, 0), (1, 1)\} \subseteq \mathbb{R}^2$ and $C_2 = \mathbb{R}_{\ge 0}$. List the faces of $C_1$ and then the faces of $C_1 \times C_2 \subseteq \mathbb{R}^3$.
5. (B) Let $C_1 = \mathrm{cone}\{e_1\} \subseteq \mathbb{R}^2$ and $C_2 = \mathbb{R}^2_{\ge 0}$. With the matrix identification of the last example, show that both tensor products are the set of matrices with a nonnegative first row and a zero second row.
6. (B) Let $C_1 = \mathbb{R}^2$ and $C_2 = \{0\} \subseteq \mathbb{R}^2$. Show that the minimal product is $\{0\}$ and that the maximal product is all of $\mathbb{R}^2 \otimes \mathbb{R}^2$.
7. (B) Let $f : G \to G'$ and $g : H \to H'$ be linear isomorphisms. Use the proposition on images under linear maps for $f, g$ and for their inverses to show that $(f \otimes g)(C_1 \otimes_{\max} C_2) = f(C_1) \otimes_{\max} g(C_2)$.

### Notes and history

For polytopes, the nonempty faces of a product $P \times Q$ are the products $F \times F'$ of a nonempty face $F$ of $P$ and a nonempty face $F'$ of $Q$. A face of a pointed cone always contains $0$, so the empty set is not a face of a cone, and the cone version needs no special case. The docstring of the face lattice module gives this as the reason to treat faces of cones apart from faces of convex sets. The homogenization of a polytope $P$ is the cone over $P \times \{1\}$, and its faces match the faces of $P$, with the cone $\{0\}$ for the empty face.

The minimal and maximal tensor products order the tensor product of two ordered modules. The module on tensor products of cones cites the paper Entangleability of cones by Aubrun, Lami, Palazuelos and Plávala. In that setting, an element of the maximal product that is not in the minimal product plays the role of an entangled state.

### Reference

<?reference?>
