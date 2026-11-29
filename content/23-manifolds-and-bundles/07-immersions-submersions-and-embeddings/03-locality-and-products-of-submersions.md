---
title: Locality, products and smoothness of submersions
kind: theory
modules:
  - Mathlib.Geometry.Manifold.Submersion
  - Mathlib.Geometry.Manifold.LocalSourceTargetProperty
explains:
  E3: []
  E2: [Manifold.IsSubmersionAt.congr_of_eventuallyEq, Manifold.IsSubmersionAtOfComplement.congr_F, Manifold.IsSubmersionOfComplement.congr_F, isOpen_isSubmersionAtOfComplement, Manifold.IsSubmersionAt.prodMap, Manifold.IsSubmersion.prodMap, Manifold.IsSubmersionAt.contMDiffAt, Manifold.IsSubmersion.contMDiff]
  E1: auto
lower:
  Manifold.IsSubmersionAt.congr_of_eventuallyEq: "the locality of Manifold.IsSubmersionAt, the case of submersions of Manifold.LiftSourceTargetPropertyAt.congr_of_eventuallyEq"
  Manifold.IsSubmersionAtOfComplement.congr_F: "the change of complement along a continuous linear isomorphism, Manifold.IsSubmersionAtOfComplement.trans_F in both directions"
  Manifold.IsSubmersionOfComplement.congr_F: "the global form of Manifold.IsSubmersionAtOfComplement.congr_F, applied at each point"
  isOpen_isSubmersionAtOfComplement: "the case of submersions with a fixed complement of IsOpen.liftSourceTargetPropertyAt, the openness of a property of local presentations"
  Manifold.IsSubmersionAt.prodMap: "the product of two Manifold.IsSubmersionAt, from product charts and the reordering ContinuousLinearEquiv.prodProdProdComm"
  Manifold.IsSubmersion.prodMap: "the global form of Manifold.IsSubmersionAt.prodMap, with the product of the two chosen complements"
  Manifold.IsSubmersionAt.contMDiffAt: "a consequence of the normal form of Manifold.IsSubmersionAt: a continuous linear map in charts is smooth"
  Manifold.IsSubmersion.contMDiff: "the global form of Manifold.IsSubmersionAt.contMDiffAt, applied at each point"
families: []
requires: [V23.C02, V23.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Locality, products and smoothness of submersions

### Overview

Section 1 of this chapter defines a submersion by its local normal form: in suitable charts the map is the projection $(u, w) \mapsto u$, after a continuous linear isomorphism of the source. It proves that the set of points where a map is a submersion is open, and that the differential of a submersion of class $C^n$ with $n \ge 1$ has a continuous right inverse. This section collects the supporting results that the library proves for submersions. They are the results that make the definition usable.

The results answer four questions. First, does the property depend only on the map near the point? Yes: a map that agrees with a submersion near $x$ is a submersion at $x$. Second, how much does the complement $F$ matter? It matters only up to a continuous linear isomorphism. Third, is the property stable under products? Yes, and the complement of a product is the product of the complements. Fourth, is a submersion smooth? Yes: the normal form is linear in charts, so a submersion of class $C^n$ is a $C^n$ map, and no differentiability hypothesis is needed in the definition.

All proofs work with one local presentation and change it a little: a smaller source chart, a new isomorphism $B$, or a product of charts. The same arguments hold for immersions, and Mathlib proves both cases from the general lemmas on local presentations of `Mathlib.Geometry.Manifold.LocalSourceTargetProperty`.

Throughout, $M$ is a $C^n$ manifold modelled on $(E, H, I)$, and $N$ is one modelled on $(E'', G, J)$. For a chart $\varphi$, the extended chart is $\tilde\varphi = I \circ \varphi$, as in Chapter 2. A *presentation* of $f$ at $x$ with complement $F$ is a pair $(\varphi, \psi)$ of charts of the maximal $C^n$ atlases and a continuous linear isomorphism $B : E \to E'' \times F$ such that $x \in \operatorname{dom}\varphi$, $f(\operatorname{dom}\varphi) \subseteq \operatorname{dom}\psi$, and
$$\tilde\psi \circ f \circ \tilde\varphi^{-1}(u) = \pi_1(B(u)) \quad \text{for all } u \in \tilde\varphi(\operatorname{dom}\varphi).$$
The map $f$ is a submersion at $x$ with complement $F$ if it has such a presentation. It is a submersion at $x$ if it is one for some $F$, and it is a submersion if one $F$ works at every point.

### Definitions

This section uses the definitions of Section 1 and adds no new ones. The four definitions of Mathlib are `Manifold.IsSubmersionAtOfComplement` for a fixed complement at a point, `Manifold.IsSubmersionAt` for some complement at a point, `Manifold.IsSubmersionOfComplement` for a fixed complement at all points, and `Manifold.IsSubmersion` for one complement at all points. The chart condition is `Manifold.SubmersionAtProp`.

::: mathlib
`Manifold.IsSubmersionOfComplement` · `Mathlib.Geometry.Manifold.Submersion`

`IsSubmersionOfComplement F I J n f` is `∀ x, IsSubmersionAtOfComplement F I J n f x`. `IsSubmersionOfComplement.isSubmersion` turns it into `IsSubmersion I J n f`. The complement of `IsSubmersionAt` and of `IsSubmersion` lives in the universe of the model space `E` of the source, and `IsSubmersionAtOfComplement.smallComplement` moves a complement from another universe there.

<?decl Manifold.IsSubmersionOfComplement?>
<?decl Manifold.IsSubmersionOfComplement.isSubmersion?>
<?decl Manifold.IsSubmersionAtOfComplement.smallComplement?>
:::

### Theorems and proofs

**Proposition (Locality).** Let $f$ be a submersion at $x$ with complement $F$, and let $g : M \to N$ agree with $f$ on a neighbourhood of $x$. Then $g$ is a submersion at $x$ with complement $F$. In particular, if $f$ is a submersion at $x$, then $g$ is a submersion at $x$.

*Proof.* Take a presentation $(\varphi, \psi, B)$ of $f$ at $x$ and an open set $U \ni x$ on which $f = g$. Let $\varphi'$ be the restriction of $\varphi$ to $\operatorname{dom}\varphi \cap U$. It is in the maximal atlas, because a restriction of a chart of the maximal atlas to an open set is again in it. Then $x \in \operatorname{dom}\varphi'$ and $g(\operatorname{dom}\varphi') = f(\operatorname{dom}\varphi') \subseteq \operatorname{dom}\psi$. For $u \in \tilde\varphi'(\operatorname{dom}\varphi')$, the point $\tilde\varphi^{-1}(u)$ lies in $U$, so $\tilde\psi \circ g \circ \tilde\varphi'^{-1}(u) = \tilde\psi \circ f \circ \tilde\varphi^{-1}(u) = \pi_1(B(u))$. So $(\varphi', \psi, B)$ is a presentation of $g$ at $x$. $\square$

The proof uses only two properties of the chart condition: it survives a restriction of the source chart, and it survives a change of the map on the source of the chart. These are the two fields of the structure `Manifold.IsLocalSourceTargetProperty`, and the proof is the same for every such condition.

::: mathlib
`Manifold.IsSubmersionAt.congr_of_eventuallyEq` · `Mathlib.Geometry.Manifold.Submersion`

The hypothesis on $g$ is that `f` and `g` are eventually equal in the filter `𝓝 x`. The proof applies `Manifold.LiftSourceTargetPropertyAt.congr_of_eventuallyEq` to the locality lemma `Manifold.isLocalSourceTargetProperty_submmersionAtProp`, with the complement `hf.complement`. The forms `IsSubmersionAtOfComplement.congr_of_eventuallyEq` and `IsSubmersionAt.congr_iff` give the fixed complement and the equivalence.

<?decl Manifold.IsSubmersionAt.congr_of_eventuallyEq?>
<?decl Manifold.IsSubmersionAt.congr_iff?>
<?decl Manifold.LiftSourceTargetPropertyAt.congr_of_eventuallyEq?>
:::

**Proposition (Change of complement).** Let $e : F \to F'$ be a continuous linear isomorphism. Then $f$ is a submersion at $x$ with complement $F$ if and only if it is a submersion at $x$ with complement $F'$. So $f$ is a submersion with complement $F$ if and only if it is a submersion with complement $F'$.

*Proof.* Let $(\varphi, \psi, B)$ be a presentation with complement $F$. Put $B' = (\mathrm{id}_{E''} \times e) \circ B : E \to E'' \times F'$. It is a continuous linear isomorphism, and $\pi_1 \circ B' = \pi_1 \circ B$ because $\mathrm{id} \times e$ does not change the first component. So $(\varphi, \psi, B')$ is a presentation with complement $F'$. The converse uses $e^{-1}$. The global statement follows at each point. $\square$

The converse question is whether two complements of one submersion at $x$ are always isomorphic. In finite dimension they are, by a count of dimensions: $E \cong E'' \times F$ gives $\dim F = \dim E - \dim E''$. In general both are isomorphic to the kernel of the differential, and the Mathlib file lists this as a TODO.

::: mathlib
`Manifold.IsSubmersionAtOfComplement.congr_F` · `Mathlib.Geometry.Manifold.Submersion`

`IsSubmersionAtOfComplement.congr_F (e : F ≃L[𝕜] F')` is the equivalence at a point, and `IsSubmersionOfComplement.congr_F` is the global equivalence. Both come from `trans_F`, which composes `h.equiv` with `(ContinuousLinearEquiv.refl 𝕜 E'').prodCongr e`.

<?decl Manifold.IsSubmersionAtOfComplement.congr_F?>
<?decl Manifold.IsSubmersionOfComplement.congr_F?>
<?decl Manifold.IsSubmersionAtOfComplement.trans_F?>
:::

**Proposition (Openness with a fixed complement).** For each $F$, the set of points $x$ at which $f$ is a submersion with complement $F$ is open.

*Proof.* Let $(\varphi, \psi, B)$ be a presentation at $x$. For $y \in \operatorname{dom}\varphi$, the same triple is a presentation at $y$, because only the condition $y \in \operatorname{dom}\varphi$ depends on the point. So the set contains the open neighbourhood $\operatorname{dom}\varphi$ of $x$. This is the theorem on openness of Section 1 for the chart condition of submersions with complement $F$. $\square$

The openness of the set of points where $f$ is a submersion, for some complement, follows: the set is the union over its points $x$ of the open sets of this proposition for the complement chosen at $x$. Mathlib proves `isOpen_isSubmersionAt` in this way, and Section 1 lists it.

::: mathlib
`isOpen_isSubmersionAtOfComplement` · `Mathlib.Geometry.Manifold.Submersion`

The statement is `IsOpen {x | IsSubmersionAtOfComplement F I J n f x}`, in the root namespace. The proof is the general lemma `IsOpen.liftSourceTargetPropertyAt`.

<?decl isOpen_isSubmersionAtOfComplement?>
<?decl IsOpen.liftSourceTargetPropertyAt?>
:::

**Proposition (Products).** Let $M'$ and $N'$ be $C^n$ manifolds modelled on $(E', H', I')$ and $(E''', G', J')$. If $f : M \to N$ is a submersion at $x$ with complement $F$ and $g : M' \to N'$ is a submersion at $x'$ with complement $F'$, then $f \times g : M \times M' \to N \times N'$ is a submersion at $(x, x')$ with complement $F \times F'$. If $f$ and $g$ are submersions, then $f \times g$ is a submersion.

*Proof.* Take presentations $(\varphi, \psi, B)$ of $f$ at $x$ and $(\varphi', \psi', B')$ of $g$ at $x'$. The product charts $\varphi \times \varphi'$ and $\psi \times \psi'$ are in the maximal atlases of the products, by Chapter 2. They contain $(x, x')$ and $(f(x), g(x'))$, and $(f \times g)(\operatorname{dom}\varphi \times \operatorname{dom}\varphi') \subseteq \operatorname{dom}\psi \times \operatorname{dom}\psi'$. The extended chart of a product is the product of the extended charts, so on $\tilde\varphi(\operatorname{dom}\varphi) \times \tilde\varphi'(\operatorname{dom}\varphi')$ the map $f \times g$ reads
$$(u, u') \mapsto \bigl(\pi_1(B(u)), \pi_1(B'(u'))\bigr).$$
Let $R : (E'' \times F) \times (E''' \times F') \to (E'' \times E''') \times (F \times F')$ be the reordering $R((a, w), (a', w')) = ((a, a'), (w, w'))$, a continuous linear isomorphism. Put $C = R \circ (B \times B')$. Then $\pi_1(C(u, u')) = (\pi_1(B(u)), \pi_1(B'(u')))$, which is the normal form with complement $F \times F'$. For the global statement, apply this at every point $(x, x')$ with the two fixed complements. $\square$

::: mathlib
`Manifold.IsSubmersionAt.prodMap` · `Mathlib.Geometry.Manifold.Submersion`

The statement is `IsSubmersionAt (I.prod I') (J.prod J') n (Prod.map f g) (x, x')`, and it needs `IsManifold` on all four manifolds, so that the product charts are in the maximal atlases. The reordering $R$ is `ContinuousLinearEquiv.prodProdProdComm`. `IsSubmersion.prodMap` is the global form, through `IsSubmersionOfComplement.prodMap` with the complement `F × F'`. The common frame is `Manifold.LiftSourceTargetPropertyAt.prodMap`.

<?decl Manifold.IsSubmersionAt.prodMap?>
<?decl Manifold.IsSubmersion.prodMap?>
<?decl Manifold.IsSubmersionOfComplement.prodMap?>
<?decl ContinuousLinearEquiv.prodProdProdComm?>
:::

**Proposition (Smoothness).** If $f$ is a submersion at $x$ of class $C^n$, then $f$ is $C^n$ on the open neighbourhood $\operatorname{dom}\varphi$ of $x$ for each presentation, and so $f$ is $C^n$ at $x$. A submersion is a $C^n$ map.

*Proof.* Let $(\varphi, \psi, B)$ be a presentation at $x$. On $\tilde\varphi(\operatorname{dom}\varphi)$ the map $f$ reads $\pi_1 \circ B$, a continuous linear map, which is $C^\infty$ on the whole of $E$. For $y \in \operatorname{dom}\varphi$, the point $f(y)$ lies in $\operatorname{dom}\psi$, so $f(y) = \tilde\psi^{-1}(\pi_1(B(\tilde\varphi(y))))$, and $f$ is continuous on $\operatorname{dom}\varphi$. The charts $\varphi$ and $\psi$ are in the maximal $C^n$ atlases, and a continuous map is $C^n$ on an open set if it is $C^n$ in some charts of the maximal atlases at each of its points (Chapter 3, Section 1). So $f$ is $C^n$ on $\operatorname{dom}\varphi$, which is open and contains $x$. The global statement follows at each point. $\square$

This is the reason why the definition asks no differentiability of $f$. The converse fails: the map $t \mapsto t^3$ is $C^\infty$ but its differential at $0$ is zero, so by the theorem of Section 1 it is not a submersion of class $C^1$ at $0$.

::: mathlib
`Manifold.IsSubmersionAt.contMDiffAt` · `Mathlib.Geometry.Manifold.Submersion`

The conclusion `CMDiffAt n f x` is notation for `ContMDiffAt I J n f x`. The stronger `IsSubmersionAt.contMDiffOn` gives smoothness on `h.domChart.source`, and `IsSubmersion.contMDiff` gives `ContMDiff I J n f`. No `IsManifold` hypothesis is needed.

<?decl Manifold.IsSubmersionAt.contMDiffAt?>
<?decl Manifold.IsSubmersionAt.contMDiffOn?>
<?decl Manifold.IsSubmersion.contMDiff?>
:::

### Examples

**Example (The projection of a product).** Let $p : M \times M' \to M$ be the first projection. Let $(x, x') \in M \times M'$, let $\varphi$ be a chart of $M$ at $x$, and let $\varphi'$ be a chart of $M'$ at $x'$. Take the product chart $\varphi \times \varphi'$ in the source and $\psi = \varphi$ in the target. Then $p(\operatorname{dom}\varphi \times \operatorname{dom}\varphi') = \operatorname{dom}\varphi$, and $p$ reads $(u, u') \mapsto u$. With $B = \mathrm{id} : E \times E' \to E \times E'$, this is the normal form with complement $E'$. So $p$ is a submersion with complement $E'$. By the proposition on smoothness, $p$ is $C^n$. Section 2 of Chapter 3 proves this directly.

**Example (A nonlinear submersion).** Let $f : \mathbb{R}^2 \to \mathbb{R}$, $f(x, y) = x + y^2$. The map $\varphi(x, y) = (x + y^2, y)$ is a bijection of $\mathbb{R}^2$ with inverse $(u, v) \mapsto (u - v^2, v)$. Both maps are polynomial, so $\varphi$ is a $C^\infty$ diffeomorphism and a chart of the maximal $C^\infty$ atlas of $\mathbb{R}^2$. With $\psi = \mathrm{id}$,
$$f \circ \varphi^{-1}(u, v) = (u - v^2) + v^2 = u.$$
With $B = \mathrm{id} : \mathbb{R}^2 \to \mathbb{R} \times \mathbb{R}$, this is the normal form at every point with complement $\mathbb{R}$. So $f$ is a submersion. The fibers $f^{-1}(c)$ are the parabolas $x = c - y^2$, and the chart $\varphi$ straightens all of them at once.

**Example (Openness and a critical point).** Let $g(x, y) = x^2 + y^2$ on $\mathbb{R}^2$. Its differential at $0$ is zero, so $g$ is not a submersion of class $C^1$ at $0$ by the theorem of Section 1. Let $z_0 \ne 0$, and let $\theta$ be a continuous angle function on an open half-plane $W$ through $z_0$ that does not contain $0$. The map $\varphi(z) = (\|z\|^2, \theta(z))$ on $W$ is smooth with a smooth inverse $(s, t) \mapsto (\sqrt{s}\cos t, \sqrt{s}\sin t)$ for $s > 0$, so it is a chart. In it $g$ reads $(s, t) \mapsto s$. So $g$ is a submersion at each point of $\mathbb{R}^2 \setminus \{0\}$. The set of points where $g$ is a submersion is $\mathbb{R}^2 \setminus \{0\}$, an open set, as the proposition on openness says.

**Example (A product and a change of complement).** Let $f$ be the map $x + y^2$ above, with complement $\mathbb{R}$, and let $\mathrm{id} : \mathbb{R} \to \mathbb{R}$, a submersion with the trivial complement $\{0\}$. By the proposition on products, $f \times \mathrm{id} : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$, $((x, y), t) \mapsto (x + y^2, t)$, is a submersion with complement $\mathbb{R} \times \{0\}$. The map $w \mapsto (w, 0)$ is a continuous linear isomorphism $\mathbb{R} \to \mathbb{R} \times \{0\}$, so by the change of complement $f \times \mathrm{id}$ is also a submersion with complement $\mathbb{R}$.

### The library around it

The file `Mathlib.Geometry.Manifold.Submersion` follows the file on immersions line by line, and Section 1 describes the common frame. Its supporting results are these.

- `Manifold.IsSubmersionAt.congr_of_eventuallyEq`: a map that is eventually equal near $x$ to a submersion at $x$ is a submersion at $x$.
- `Manifold.IsSubmersionAtOfComplement.congr_F`: a submersion at $x$ with complement `F` is one with complement `F'` for each `F ≃L[𝕜] F'`, and conversely.
- `Manifold.IsSubmersionOfComplement.congr_F`: the same equivalence for submersions with a fixed complement at all points.
- `isOpen_isSubmersionAtOfComplement`: the set of points where `f` is a submersion with complement `F` is open.
- `Manifold.IsSubmersionAt.prodMap`: the product of submersions at `x` and `x'` is a submersion at `(x, x')`.
- `Manifold.IsSubmersion.prodMap`: the product of two submersions is a submersion.
- `Manifold.IsSubmersionAt.contMDiffAt`: a submersion at `x` is `C^n` at `x`.
- `Manifold.IsSubmersion.contMDiff`: a submersion is a `C^n` map.

The constructors `IsSubmersionAt.mk_of_charts` and `IsSubmersionAt.mk_of_continuousAt` build a submersion from charts and an isomorphism; the second one asks for the normal form only near $x$ and for continuity of `f` at `x`. The identity is a submersion with complement `PUnit` by `IsSubmersionOfComplement.id`. The file lists as TODO the surjectivity of the differential, the converse in finite dimension, the composition of submersions, and the fact that a local diffeomorphism is a submersion.

::: mathlib
`Manifold.IsSubmersionAt.mk_of_continuousAt` · `Mathlib.Geometry.Manifold.Submersion`

The arguments are `ContinuousAt f x`, an isomorphism `E ≃L[𝕜] (E'' × F)`, two charts of the maximal atlases at `x` and `f x`, and the normal form on the target of the extended source chart. The source chart is then shrunk so that `f` maps it into the target chart, as in the proof of locality.

<?decl Manifold.IsSubmersionAt.mk_of_continuousAt?>
<?decl Manifold.IsSubmersionOfComplement.id?>
:::

### Exercises

1. (A) Show that the second projection $M \times M' \to M'$ is a submersion with complement $E$. Hint: follow the example of the first projection and reorder the factors.
2. (A) Show from the definition that a submersion at $x$ is continuous at $x$, without the proposition on smoothness. Hint: write $f$ on $\operatorname{dom}\varphi$ as $\tilde\psi^{-1} \circ \pi_1 \circ B \circ \tilde\varphi$.
3. (A) Let $f : \mathbb{R} \to \mathbb{R}$ be a submersion at $0$, and let $g = f$ on $(-1, 1)$ and $g = 0$ outside. Show that $g$ is a submersion at $0$, and give a point where it is not a submersion of class $C^1$. Hint: use locality, and the theorem of Section 1 at a point where $g$ is locally constant.
4. (B) Let $f$ be a submersion at $x$ with complements $F$ and $F'$, where $E$ and $E''$ have finite dimension. Show that $F$ and $F'$ are isomorphic. Hint: compute $\dim F$ from $E \cong E'' \times F$.
5. (B) Show that $h(x, y, z) = (x + y^2, z)$ from $\mathbb{R}^3$ to $\mathbb{R}^2$ is a submersion, in two ways: with an explicit chart, and with the proposition on products.
6. (B) Let $M$ be nonempty, and let $f : M \to N$ be a submersion between manifolds of finite dimensions $m$ and $k$. Show that $m \ge k$, and that $f(M)$ is open in $N$. Hint: for the second part, show that $\pi_1 \circ B$ is an open map.
7. (C) In finite dimension without boundary, prove that the composite of two submersions is a submersion. Hint: use Exercise 4 of Section 1, the theorem on the differential of a submersion, and the chain rule.

### Notes and history

The normal form of a submersion is the second half of the rank theorem in finite dimension. On Banach manifolds, the normal form is stronger than a surjective differential: it also asks for a closed complement of the kernel. The Mathlib file cites Schmeding, *An introduction to infinite-dimensional differential geometry*, for this definition. The proofs of this section are those of the general lemmas on local presentations, and they need no inverse function theorem.

### Reference

<?reference?>
