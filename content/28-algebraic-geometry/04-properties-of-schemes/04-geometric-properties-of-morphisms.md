---
title: Geometric properties of morphisms
kind: theory
modules:
  - Mathlib.AlgebraicGeometry.Geometrically.Basic
  - Mathlib.AlgebraicGeometry.Geometrically.Connected
  - Mathlib.AlgebraicGeometry.Geometrically.Integral
  - Mathlib.AlgebraicGeometry.Geometrically.Irreducible
  - Mathlib.AlgebraicGeometry.Geometrically.Reduced
explains:
  E3: []
  E2: [AlgebraicGeometry.GeometricallyConnected.iff_geometricallyConnected_fiber, AlgebraicGeometry.GeometricallyIrreducible.iff_geometricallyIrreducible_fiber, AlgebraicGeometry.GeometricallyIntegral.iff_geometricallyIntegral_fiber, AlgebraicGeometry.GeometricallyIrreducible.irreducibleSpace, AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian, AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian, AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton]
  E1: auto
lower:
  AlgebraicGeometry.GeometricallyConnected.iff_geometricallyConnected_fiber: "the case P connected of geometrically_iff_forall_fiberToSpecResidueField"
  AlgebraicGeometry.GeometricallyIrreducible.iff_geometricallyIrreducible_fiber: "the case P irreducible of geometrically_iff_forall_fiberToSpecResidueField"
  AlgebraicGeometry.GeometricallyIntegral.iff_geometricallyIntegral_fiber: "the case P integral of geometrically_iff_forall_fiberToSpecResidueField"
  AlgebraicGeometry.GeometricallyIrreducible.irreducibleSpace: "the scheme form of the topological lemma IsIrreducible.preimage_of_isPreirreducible_fiber"
  AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian: "the locally Noetherian case of isReduced_of_flat_of_finite_irreducibleComponents"
  AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian: "a combination of irreducibleSpace and isReduced_of_flat_of_isLocallyNoetherian"
  AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton: "the integral case of self_of_isIntegral_of_geometrically, for a base with one point"
families: []
requires: [V09.C02, V09.C03, V10.C01, V28.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Geometric properties of morphisms

### Overview

Section 1 defines a morphism $f : X \to S$ to be geometrically reduced, irreducible, connected or integral when each base change of $f$ to a field has this property. That definition quantifies over all fields $K$ and all morphisms $\operatorname{Spec} K \to S$, so it is hard to check directly. This section gives the tools that make it usable.

The first result reduces the condition to the fibers: $f$ is geometrically $P$ if and only if each fiber $X_s \to \operatorname{Spec} \kappa(s)$ is geometrically $P$. So a question about a morphism becomes a question about schemes over fields. The other results go in the opposite direction. They pass from the fibers to $X$ itself: if $S$ is irreducible, reduced or integral, and $f$ is open or flat with good fibers, then $X$ has the same property. These are the scheme forms of two facts. A space with an open map onto an irreducible space, with irreducible fibers, is irreducible. A flat algebra over a reduced ring with reduced generic fibers is reduced.

### Definitions

Recall the notions of Chapter 3. For a morphism $f : X \to S$ and a point $s \in S$, the *fiber* is $X_s = X \times_S \operatorname{Spec} \kappa(s)$. Its underlying space is homeomorphic to $f^{-1}(s)$, by the theorem on fibers in Chapter 3, Section 3. A morphism $\operatorname{Spec} K \to S$ from the spectrum of a field is the same as a point $s \in S$ and a field map $\kappa(s) \to K$, by the theorem on points with values in a field in Chapter 3, Section 2.

**Definition (The fiber as a scheme over a field).** For $s \in S$, the *fiber morphism* is the projection $X_s \to \operatorname{Spec} \kappa(s)$.

The fiber morphism lets a property of morphisms be tested over fields only. Its base change along $\operatorname{Spec} K \to \operatorname{Spec} \kappa(s)$ is a base change of $f$ along $\operatorname{Spec} K \to S$.

**Definition (Open map, flat morphism).** A morphism $f$ is *open* when $f(U)$ is open for each open $U \subseteq X$, and *universally open* when each base change of $f$ is open. It is *flat* when each stalk map $\mathcal{O}_{S, f(x)} \to \mathcal{O}_{X, x}$ makes $\mathcal{O}_{X, x}$ a flat module.

A flat morphism of finite presentation is open, and openness is the hypothesis that the topological arguments below need. Flatness is the hypothesis that the algebraic argument for reducedness needs.

### Theorems and proofs

**Theorem (Fiber criterion).** Let $P$ be a property of schemes and $f : X \to S$ a morphism. Then $f$ is geometrically $P$ if and only if, for each $s \in S$, the fiber morphism $X_s \to \operatorname{Spec} \kappa(s)$ is geometrically $P$.

*Proof.* Let $K$ be a field and $g : \operatorname{Spec} K \to S$ a morphism. By the theorem on points with values in a field, $g$ is the composite of a morphism $h : \operatorname{Spec} K \to \operatorname{Spec} \kappa(s)$ and the canonical morphism $\operatorname{Spec} \kappa(s) \to S$, for one point $s$. Two pullback squares paste to one pullback square, so
$$X \times_S \operatorname{Spec} K \cong X_s \times_{\operatorname{Spec} \kappa(s)} \operatorname{Spec} K.$$
So the base changes of $f$ to fields are the base changes of the fiber morphisms to fields. Each side of the claim says that all these schemes have $P$. $\square$

**Corollary.** A morphism $f : X \to S$ is geometrically connected if and only if each fiber morphism $X_s \to \operatorname{Spec} \kappa(s)$ is geometrically connected.

**Corollary.** A morphism $f : X \to S$ is geometrically irreducible if and only if each fiber morphism $X_s \to \operatorname{Spec} \kappa(s)$ is geometrically irreducible.

**Corollary.** A morphism $f : X \to S$ is geometrically integral if and only if each fiber morphism $X_s \to \operatorname{Spec} \kappa(s)$ is geometrically integral.

*Proof.* Each corollary is the fiber criterion for one property $P$: connected, irreducible or integral. In Mathlib each of the three classes is $P$ applied through `geometrically`, so the criterion applies with no other change. $\square$

**Lemma (Irreducible fibers).** Let $f : X \to S$ be an open continuous map of topological spaces, and let each fiber $f^{-1}(s)$ be irreducible. If $T \subseteq S$ is irreducible, then $f^{-1}(T)$ is irreducible.

*Proof.* Irreducible sets are nonempty, so each fiber is nonempty, and $f^{-1}(T)$ is nonempty. Let $f^{-1}(T) \subseteq Z_1 \cup Z_2$ with $Z_1, Z_2$ closed in $X$. For $s \in T$ the fiber $f^{-1}(s)$ is irreducible, so it lies in $Z_1$ or in $Z_2$. Put $T_k = \{ s \in T : f^{-1}(s) \subseteq Z_k \}$. Then $T_k = T \setminus f(X \setminus Z_k)$, and $f(X \setminus Z_k)$ is open because $f$ is open. So $T_1$ and $T_2$ are closed in $T$, and $T = T_1 \cup T_2$. Since $T$ is irreducible, $T = T_1$ or $T = T_2$, and then $f^{-1}(T) \subseteq Z_1$ or $f^{-1}(T) \subseteq Z_2$. $\square$

**Proposition (Irreducibility from the base).** Let $f : X \to S$ be geometrically irreducible and an open map, and let $S$ be irreducible. Then $X$ is irreducible.

*Proof.* Take $K = \kappa(s)$ and the canonical morphism in the definition. Then the fiber $X_s$ is irreducible, so $f^{-1}(s)$ is irreducible, since it is homeomorphic to $X_s$. The lemma with $T = S$ gives that $X = f^{-1}(S)$ is irreducible. $\square$

The same argument with connected in place of irreducible shows that $X$ is connected when $f$ is geometrically connected and open and $S$ is connected.

**Lemma (Flatness and reduced fibers).** Let $f : X \to S$ be geometrically reduced and flat. Let $S$ be reduced with finitely many irreducible components. Then $X$ is reduced.

*Proof idea.* The question is local, so let $S = \operatorname{Spec} A$ and $X = \operatorname{Spec} B$ with $B$ flat over $A$. Let $\mathfrak{p}_1, \dots, \mathfrak{p}_n$ be the minimal primes of $A$. Since $A$ is reduced, $\mathfrak{p}_1 \cap \dots \cap \mathfrak{p}_n = 0$, so the map $A \to \prod_i \kappa(\mathfrak{p}_i)$ is injective. Since $B$ is flat and the product is finite, $B \to \prod_i B \otimes_A \kappa(\mathfrak{p}_i)$ is injective. Each factor is the ring of a fiber of $f$, which is reduced. So $B$ is a subring of a reduced ring, and it is reduced. $\square$

**Proposition (Reducedness from the base).** Let $f : X \to S$ be geometrically reduced and flat, and let $S$ be reduced and locally Noetherian. Then $X$ is reduced.

*Proof.* Reducedness is local on $X$, and $S$ has an open cover by spectra of Noetherian rings. The preimage of such an open set $V$ maps to $V$ by a flat morphism with geometrically reduced fibers. A Noetherian ring has finitely many minimal primes, so $V$ has finitely many irreducible components. The lemma applies to $f^{-1}(V) \to V$. $\square$

**Theorem (Integrality from the base).** Let $f : X \to S$ be geometrically integral, flat and universally open. Let $S$ be integral and locally Noetherian. Then $X$ is integral.

*Proof.* By Section 1, a scheme is integral if and only if it is irreducible and reduced, and a geometrically integral morphism is geometrically irreducible and geometrically reduced. A universally open morphism is open. So the proposition on irreducibility gives that $X$ is irreducible, and the proposition on reducedness gives that $X$ is reduced. $\square$

**Proposition (A base with one point).** Let $f : X \to S$ be geometrically integral, and let $S$ be integral with one point. Then $X$ is integral.

*Proof.* An integral scheme with one point $s$ is $\operatorname{Spec} K$ for the field $K = \kappa(s)$: it is affine, and its ring is a reduced local ring with one prime, so a field. Take the identity of $\operatorname{Spec} K$ in the definition of a geometric property. The base change of $f$ along it is $X$ itself, so $X$ is integral. $\square$

This is the proposition of Section 1 that a scheme geometrically integral over a field is integral. The theorem on integrality from the base extends it from a point to a Noetherian base, at the cost of flatness and openness.

### Examples

**Example (The fibers of the Gaussian integers).** Let $f : X = \operatorname{Spec} \mathbb{Z}[i] \to S = \operatorname{Spec} \mathbb{Z}$. The fiber over the generic point is $\operatorname{Spec} \mathbb{Q}(i)$, which is not geometrically irreducible over $\mathbb{Q}$, as in the example of $\mathbb{C}$ over $\mathbb{R}$ in Section 1. The fiber over $2$ is $\operatorname{Spec} \mathbb{F}_2[x]/(x^2 + 1)$, and $x^2 + 1 = (x + 1)^2$ in $\mathbb{F}_2[x]$, so this fiber is not reduced. By the fiber criterion, $f$ is neither geometrically irreducible nor geometrically reduced. Still, $X$ is integral, so the converse of the theorem on integrality fails.

**Example (The affine line over a field).** Let $K$ be a field and $f : \mathbb{A}^1_K \to \operatorname{Spec} K$. For a field $L$ over $K$, the base change is $\operatorname{Spec} (K[x] \otimes_K L) = \operatorname{Spec} L[x]$, and $L[x]$ is a domain. So $f$ is geometrically integral. The proposition on a base with one point gives again that $\mathbb{A}^1_K$ is integral.

**Example (A relative line).** Let $A$ be a Noetherian domain, $S = \operatorname{Spec} A$ and $X = \operatorname{Spec} A[x]$. The fiber over $\mathfrak{p}$ is $\mathbb{A}^1_{\kappa(\mathfrak{p})}$, which is geometrically integral by the previous example. So $f$ is geometrically integral by the fiber criterion. The ring $A[x]$ is free over $A$, so $f$ is flat, and $f$ is universally open, as each flat morphism of finite presentation is. The theorem on integrality from the base gives that $X$ is integral, which matches the fact that $A[x]$ is a domain.

**Example (Openness is needed).** Let $K$ be a field, $S = \mathbb{A}^1_K$, $U = S \setminus \{0\}$, and let $X$ be the disjoint union of $U$ and the point $\operatorname{Spec} K$. Let $f : X \to S$ be the open immersion on $U$ and the closed point $0$ on $\operatorname{Spec} K$. Each fiber of $f$ is $\operatorname{Spec} \kappa(s)$, which is geometrically integral. But $X$ is not connected, so it is not irreducible. Here $f$ is not open: the open set $\operatorname{Spec} K$ of $X$ maps to the closed point $0$.

### The library around it

- `AlgebraicGeometry.GeometricallyConnected.iff_geometricallyConnected_fiber`: `GeometricallyConnected f` holds if and only if `GeometricallyConnected (f.fiberToSpecResidueField s)` holds for each `s`.
- `AlgebraicGeometry.GeometricallyIrreducible.iff_geometricallyIrreducible_fiber`: the same criterion for `GeometricallyIrreducible`.
- `AlgebraicGeometry.GeometricallyIntegral.iff_geometricallyIntegral_fiber`: the same criterion for `GeometricallyIntegral`.
- `AlgebraicGeometry.GeometricallyIrreducible.irreducibleSpace`: with `[GeometricallyIrreducible f]`, `[IrreducibleSpace S]` and `IsOpenMap f`, the space of `X` is irreducible.
- `AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`: with `[GeometricallyReduced f]`, `[Flat f]`, `[IsReduced Y]` and `[IsLocallyNoetherian Y]`, the scheme `X` is reduced.
- `AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian`: with `[GeometricallyIntegral f]`, `[Flat f]`, `[UniversallyOpen f]`, `[IsIntegral S]` and `[IsLocallyNoetherian S]`, the scheme `X` is integral.
- `AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton`: with `[GeometricallyIntegral f]`, `[Subsingleton S]` and `[IsIntegral S]`, the scheme `X` is integral.

::: mathlib
`AlgebraicGeometry.geometrically_iff_forall_fiberToSpecResidueField` · `Mathlib.AlgebraicGeometry.Geometrically.Basic`

The fiber criterion for each `P : ObjectProperty Scheme`. The fiber is `Scheme.Hom.fiber f y`, and the fiber morphism is `Scheme.Hom.fiberToSpecResidueField f y`. The proof uses `Scheme.SpecToEquivOfField` and the pasting of pullback squares. The result `self_of_isIntegral_of_geometrically` gives `P X` from `geometrically P f` over an integral base with one point.

<?decl AlgebraicGeometry.geometrically_iff_forall_fiberToSpecResidueField?>
:::

::: mathlib
`AlgebraicGeometry.Scheme.Hom.isIrreducible_preimage` · `Mathlib.AlgebraicGeometry.Geometrically.Irreducible`

The lemma on irreducible fibers for schemes, from the topological `IsIrreducible.preimage_of_isPreirreducible_fiber`. The map `Scheme.Hom.irreducibleComponentsEquiv` is a bijection of the irreducible components of `X` and `S` under the same hypotheses. The connected form is `GeometricallyConnected.connectedSpace`.

<?decl AlgebraicGeometry.Scheme.Hom.isIrreducible_preimage?>
:::

::: mathlib
`AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents` · `Mathlib.AlgebraicGeometry.Geometrically.Reduced`

The lemma on flatness and reduced fibers, with `[Finite (irreducibleComponents Y)]`. The locally Noetherian form reduces to it on an affine open cover.

<?decl AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents?>
:::

Common errors of a learner: the hypothesis `IsOpenMap f` of `irreducibleSpace` is an explicit argument, not an instance, while `isIntegral_of_isLocallyNoetherian` asks for the class `UniversallyOpen f` and finds the open map by `Scheme.Hom.isOpenMap`. The fiber criterion is about the fiber morphisms over all points, not only the closed points.

### Exercises

1. (A) Show that $\operatorname{Spec} \mathbb{C} \to \operatorname{Spec} \mathbb{R}$ is geometrically reduced but not geometrically connected. *Hint:* $\mathbb{C} \otimes_\mathbb{R} \mathbb{C} \cong \mathbb{C} \times \mathbb{C}$.
2. (A) Let $X = \operatorname{Spec} \mathbb{Z}[x]/(x^2 - 2)$ over $\operatorname{Spec} \mathbb{Z}$. Find a prime $p$ whose fiber is not reduced. *Hint:* Try $p = 2$.
3. (B) Show that an open immersion $U \to S$ is geometrically integral if and only if $U = S$. *Hint:* The fiber over a point outside $U$ is empty, and an integral scheme is nonempty.
4. (B) Prove the connected form of the lemma on irreducible fibers: for an open map with connected fibers onto a connected space, the source is connected. *Hint:* Use the sets $T_1$ and $T_2$ of the proof for a cover by two disjoint open sets.
5. (B) Show that a geometrically irreducible open morphism to a nonempty space is surjective. *Hint:* Use the fiber over each point.
6. (B) Let $A$ be a domain with fraction field $F$, and let $B$ be flat over $A$ with $B \otimes_A F$ reduced. Show that $B$ is reduced. *Hint:* $B \to B \otimes_A F$ is injective.
7. (C) Let $R$ be a discrete valuation ring with fraction field $F$, and let $B = R \oplus F/R$, with the product $(r, m)(r', m') = (rr', rm' + r'm)$. Show that the fibers of $\operatorname{Spec} B \to \operatorname{Spec} R$ are geometrically integral and that $B$ is not reduced. Which hypothesis of the proposition on reducedness fails? *Hint:* $F/R$ is divisible and torsion.
8. (C) Show that $\operatorname{Spec} \mathbb{Z}[x, y]/(xy - 2) \to \operatorname{Spec} \mathbb{Z}$ has an integral source, and find the fibers that are not irreducible. *Hint:* The fiber over $2$ is $\operatorname{Spec} \mathbb{F}_2[x, y]/(xy)$.

### Notes and history

Geometric properties and the fiber criterion are in Grothendieck's EGA IV, Section 4, and in the Stacks project. The passage from fibers to the total space under flatness is the base of many results on families of varieties.

The Mathlib Authors of `AlgebraicGeometry.Geometrically.Basic` and `AlgebraicGeometry.Geometrically.Connected` are Timo Kraenzle, Judith Ludwig, Bryan Wang, Christian Merten, Yannis Monbru, Alireza Shavali and Chenyi Yang. The Mathlib Author of `AlgebraicGeometry.Geometrically.Integral`, `AlgebraicGeometry.Geometrically.Irreducible` and `AlgebraicGeometry.Geometrically.Reduced` is Andrew Yang.

### Reference

<?reference?>
