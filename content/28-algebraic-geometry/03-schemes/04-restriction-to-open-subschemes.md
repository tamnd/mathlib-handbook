---
title: Restriction to open subschemes
kind: theory
modules:
  - Mathlib.AlgebraicGeometry.OpenImmersion
  - Mathlib.AlgebraicGeometry.Restrict
  - Mathlib.AlgebraicGeometry.ResidueField
  - Mathlib.AlgebraicGeometry.SpreadingOut
explains:
  E3: []
  E2: [AlgebraicGeometry.Scheme.restrict, AlgebraicGeometry.Scheme.ofRestrict, AlgebraicGeometry.morphismRestrict, AlgebraicGeometry.Scheme.evaluation, AlgebraicGeometry.spread_out_unique_of_isGermInjective]
  E1: auto
lower:
  AlgebraicGeometry.Scheme.restrict: "the open subscheme along an open embedding, a construction that Scheme.Opens.toScheme specializes"
  AlgebraicGeometry.Scheme.ofRestrict: "the inclusion morphism of Scheme.restrict, a construction"
  AlgebraicGeometry.morphismRestrict: "the restriction of a morphism to the preimage of an open, a construction"
  AlgebraicGeometry.Scheme.evaluation: "the value of a section at a point, from the definition of the residue field"
  AlgebraicGeometry.spread_out_unique_of_isGermInjective: "the uniqueness part of spreading out, a short argument"
families: []
requires: [V10.C02, V24.C04, V28.C01, V28.C02]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Restriction to open subschemes

### Overview

Most arguments in scheme theory restrict a scheme to an open set, or a morphism to the preimage of an open set, and then work on affine pieces. Section 2 gives the open subscheme on an open $U \subseteq X$. This section gives the general form along an open embedding, the restriction of a morphism $f : X \to Y$ to $f^{-1}(U) \to U$, and the value of a section at a point. It ends with a uniqueness result: two morphisms with the same stalk map at a point agree near that point, under a mild condition on the source.

The constructions are simple, but the library uses them in each file on schemes, so their exact form is worth knowing.

### Definitions

**Definition (Restriction along an open embedding).** Let $X$ be a scheme, $U$ a topological space and $j : U \to X$ an open embedding. The *restriction* $X|_U$ is the space $U$ with the sheaf $V \mapsto \mathcal{O}_X(j(V))$ for open $V \subseteq U$. The morphism $\iota_j : X|_U \to X$ is $j$ on spaces, and on sections it is the restriction map $\mathcal{O}_X(W) \to \mathcal{O}_X(j(j^{-1}W))$ for open $W \subseteq X$.

When $U$ is an open subset of $X$ and $j$ is the inclusion, $X|_U$ is the open subscheme of Section 2.

**Definition (Restriction of a morphism).** Let $f : X \to Y$ be a morphism of schemes and $U \subseteq Y$ an open. The *restriction* of $f$ to $U$ is the morphism
$$f|_U : f^{-1}(U) \to U$$
of open subschemes that is $f$ on points and has the same maps on sections: for open $V \subseteq U$, the map $\mathcal{O}_Y(V) \to \mathcal{O}_X(f^{-1}V)$ is the map of $f$.

**Definition (Value of a section).** Let $U \subseteq X$ be open, $s \in \mathcal{O}_X(U)$ and $x \in U$. The *value* $s(x) \in \kappa(x)$ is the image of the germ $s_x$ under $\mathcal{O}_{X,x} \to \kappa(x)$, as in Section 2. The *evaluation map* at $x$ is the ring map $\mathcal{O}_X(U) \to \kappa(x)$, $s \mapsto s(x)$. The *basic open* $X_s$ is the set of $x \in U$ at which $s_x$ is a unit.

**Definition (Germ-injective).** A scheme $X$ is *germ-injective* at $x$ when $x$ has arbitrarily small affine open neighbourhoods $U$ for which the germ map $\mathcal{O}_X(U) \to \mathcal{O}_{X,x}$ is injective. This is the condition of the remark on spreading out in Section 3.

### Theorems and proofs

**Proposition (Restriction is an open subscheme).** Let $j : U \to X$ be an open embedding. Then $X|_U$ is a scheme and $\iota_j$ is an open immersion with image $j(U)$. If $f : Z \to X$ is an open immersion, then $Z \cong X|_Z$ over $X$, with $X|_Z$ formed along the underlying open embedding of $f$.

*Proof.* The map $j$ is a homeomorphism from $U$ onto the open set $j(U)$, and by definition it identifies the sheaf of $X|_U$ with the restriction of $\mathcal{O}_X$ to $j(U)$. So $\iota_j$ is an isomorphism onto the open subscheme $j(U)$, which is a scheme by the proposition of Section 2. Thus $X|_U$ is a scheme and $\iota_j$ is an open immersion. For the second claim, $f$ and $\iota_f$ have the same image, so the universal property of open immersions of Section 2 gives morphisms $Z \to X|_Z$ and $X|_Z \to Z$ over $X$. Their composites are morphisms over $X$ from a scheme to itself through an open immersion, so they are the identities by the uniqueness part of that property. $\square$

**Proposition (Restriction is a base change).** Let $f : X \to Y$ and $U \subseteq Y$ be open. The square
$$\begin{array}{ccc} f^{-1}(U) & \xrightarrow{\ f|_U\ } & U \\ \downarrow & & \downarrow \\ X & \xrightarrow{\ f\ } & Y \end{array}$$
with the two inclusions is a pullback square. So $f^{-1}(U) = X \times_Y U$.

*Proof.* The square commutes since $f|_U$ is $f$ on points and on sections. Let $T$ be a scheme with $a : T \to X$ and $b : T \to U$ such that $f \circ a$ equals $b$ followed by the inclusion of $U$. Then $a(T) \subseteq f^{-1}(U)$. The universal property of the open immersion $f^{-1}(U) \to X$ gives a unique $h : T \to f^{-1}(U)$ that composes to $a$. Then $f|_U \circ h$ and $b$ agree after the inclusion $U \to Y$, which is a monomorphism, so $f|_U \circ h = b$. Uniqueness of $h$ follows from the uniqueness for the open immersion $f^{-1}(U) \to X$. $\square$

**Corollary (Restriction in steps).** For opens $V \subseteq U \subseteq Y$, the restriction of $f|_U$ to $V$ is $f|_V$, up to the identification of $(f|_U)^{-1}(V)$ with $f^{-1}(V)$.

*Proof.* Both are pullbacks of $f$ along $V \to Y$, by the proposition applied twice and the pasting of pullback squares. $\square$

Chapter 5 uses this corollary when it checks a property of morphisms on an open cover of the target.

**Proposition (Values and basic opens).** Let $s \in \mathcal{O}_X(U)$ and $x \in U$. Then $s(x) \neq 0$ if and only if $x \in X_s$. For a morphism $f : X \to Y$, an open $V \subseteq Y$ with $f(x) \in V$ and $t \in \mathcal{O}_Y(V)$, the residue field map $\kappa(f(x)) \to \kappa(x)$ sends $t(f(x))$ to $(f^\sharp t)(x)$, where $f^\sharp t \in \mathcal{O}_X(f^{-1}V)$.

*Proof.* In the local ring $\mathcal{O}_{X,x}$ an element is a unit if and only if it is not in the maximal ideal $\mathfrak{m}_x$, the kernel of $\mathcal{O}_{X,x} \to \kappa(x)$. So $s(x) \neq 0$ if and only if $s_x$ is a unit. For the second claim, the stalk map $f^\sharp_x : \mathcal{O}_{Y,f(x)} \to \mathcal{O}_{X,x}$ sends the germ $t_{f(x)}$ to the germ $(f^\sharp t)_x$. It is local, so it induces the residue field map, and the square of quotient maps commutes. $\square$

In particular $f^{-1}(Y_t) = X_{f^\sharp t}$: both sides are the points $x$ with $(f^\sharp t)(x) \neq 0$.

**Lemma (Uniqueness of spreading out).** Let $X$ be germ-injective at $x$, and let $f, g : X \to Y$ be morphisms with $f(x) = g(x) = y$ and with the same stalk map $\mathcal{O}_{Y,y} \to \mathcal{O}_{X,x}$. Then $f$ and $g$ agree on an open neighbourhood of $x$.

*Proof.* Choose an affine open $V \ni y$ of $Y$. Germ injectivity gives an affine open $U$ with $x \in U \subseteq f^{-1}(V) \cap g^{-1}(V)$ such that the germ map $\mathcal{O}_X(U) \to \mathcal{O}_{X,x}$ is injective. The two ring maps $\mathcal{O}_Y(V) \to \mathcal{O}_X(U)$ of $f$ and $g$, followed by this germ map, are the germ map of $Y$ at $y$ followed by the common stalk map. So they agree after an injective map, and so they agree. Morphisms between affine schemes are determined by their maps on global sections (Section 1), so $f$ and $g$ agree as morphisms $U \to V$, and so on $U$. $\square$

### Examples

**Example (Restriction of the squaring map).** Let $f : \mathbb{A}^1_k \to \mathbb{A}^1_k$ come from $k[x] \to k[x]$, $x \mapsto x^2$. The preimage of $D(x)$ is $D(x^2) = D(x)$, and $f|_{D(x)}$ is the morphism of $k[x, x^{-1}] \to k[x, x^{-1}]$, $x \mapsto x^2$. By the proposition, it is the base change of $f$ along $D(x) \to \mathbb{A}^1_k$. Indeed, with $k[x]$ an algebra over itself by $x \mapsto x^2$, the ring $k[x] \otimes_{k[x]} k[x, x^{-1}]$ is $k[x, x^{-2}] = k[x, x^{-1}]$.

**Example (Values on the spectrum of the integers).** Let $X = \operatorname{Spec} \mathbb{Z}$ and $s = 6$. At $(5)$ the value is $1 \in \mathbb{F}_5$, at $(2)$ it is $0 \in \mathbb{F}_2$, and at $(0)$ it is $6 \in \mathbb{Q}$. So $X_6$ is the set of primes other than $(2)$ and $(3)$, which is $D(6)$, as the proposition says.

**Counterexample (Values do not determine sections).** Let $X = \operatorname{Spec} k[\varepsilon]/(\varepsilon^2)$ and $s = \varepsilon$. The only point is the prime $(\varepsilon)$, and $s(x) = 0$ there. But $s \neq 0$. So a section is not determined by its values when $X$ is not reduced. The same scheme is germ-injective at its point, since the germ map is the identity; the uniqueness lemma uses stalk maps, not values.

### The library around it

- `AlgebraicGeometry.Scheme.restrict`: for an open embedding `h : IsOpenEmbedding f` with `f : U ⟶ X` in `TopCat`, the scheme `X.restrict h` with the sheaf of `X` on the images of opens of `U`.
- `AlgebraicGeometry.Scheme.ofRestrict`: the morphism `X.ofRestrict h : X.restrict h ⟶ X`, an open immersion by an instance.
- `AlgebraicGeometry.morphismRestrict`: for `f : X ⟶ Y` and `U : Y.Opens`, the morphism `f ∣_ U : f ⁻¹ᵁ U ⟶ U`.
- `AlgebraicGeometry.Scheme.evaluation`: for `x ∈ U`, the ring map `X.evaluation U x hx : Γ(X, U) ⟶ X.residueField x`.
- `AlgebraicGeometry.spread_out_unique_of_isGermInjective`: under `X.IsGermInjectiveAt x`, if `f x = g x` and the stalk maps agree up to `stalkSpecializes`, there is `U : X.Opens` with `x ∈ U` and `U.ι ≫ f = U.ι ≫ g`.

For `U : X.Opens`, the coercion to schemes of Section 2 is the restriction along the inclusion, and `U.ι` plays the part of `ofRestrict`. `IsOpenImmersion.isoRestrict` is the isomorphism of the first proposition, and `Scheme.restrict_presheaf_obj` computes the sections of `X.restrict h`.

The pullback square is `isPullback_morphismRestrict`, with `morphismRestrict_ι` for the commutativity. `morphismRestrictRestrict` is the corollary on restriction in steps, `morphismRestrictEq` changes the open along an equality, and `morphismRestrictOpensRange` replaces the open by the range of an open immersion. `morphismRestrict_base` says that `f ∣_ U` is `f` on points. The related `Scheme.Hom.resLE` restricts to any `V ≤ f ⁻¹ᵁ U`.

`Scheme.evaluation_ne_zero_iff_mem_basicOpen` and `Scheme.evaluation_eq_zero_iff_notMem_basicOpen` are the first claim of the proposition on values, and `Scheme.evaluation_naturality` is the second, with `Scheme.Hom.residueFieldMap`. The variant `spread_out_unique_of_isGermInjective'` states the hypothesis as an equality of composites with `X.fromSpecStalk x`.

Common errors of a learner: `f ∣_ U` has source the open subscheme `f ⁻¹ᵁ U` of `X`, not a scheme built by `restrict`; lemmas about it are stated with `Scheme.Opens.ι`. The stalk hypothesis of `spread_out_unique_of_isGermInjective` needs `stalkSpecializes` to transport along `f x = g x`, because the two stalks are not equal by definition.

### Exercises

1. (A) Let $f : X \to Y$ and $U = Y$. Show that $f|_U$ is $f$, up to the identifications $f^{-1}(Y) = X$ and $Y|_Y = Y$. *Hint:* Use the pullback square with the identity of $Y$.
2. (A) On $\operatorname{Spec} \mathbb{Z}[x]$, compute the value of $s = x^2 + 1$ at the points $(3, x)$, $(2, x + 1)$ and $(x^2 + 1)$. *Hint:* The residue fields are $\mathbb{F}_3$, $\mathbb{F}_2$ and $\mathbb{Q}(i)$.
3. (B) Let $f : X \to Y$ be a morphism and $t \in \mathcal{O}_Y(Y)$. Show that $f|_{Y_t}$ is the morphism $X_{f^\sharp t} \to Y_t$, and for $f$ the morphism of a ring map $\varphi : A \to B$, identify it with the morphism of $A_t \to B_{\varphi(t)}$. *Hint:* Use the remark after the proposition on values, and the lemma on basic opens of Section 2.
4. (B) Show that a reduced scheme has the property: a section $s \in \mathcal{O}_X(U)$ with $s(x) = 0$ for all $x \in U$ is $0$. *Hint:* On an affine open, such an $s$ lies in every prime, so it is nilpotent.
5. (B) Show that an integral scheme is germ-injective at each point. *Hint:* For nonempty affine $U$, the ring $\mathcal{O}_X(U)$ is a domain and injects into the function field through each stalk.
6. (C) Let $X$ be germ-injective at each point and $f, g : X \to Y$ morphisms. Show that the set of points $x$ with $f(x) = g(x)$ and with the same stalk map at $x$ is open. Then let $X = Y = \mathbb{A}^1_k$, with $f$ the identity and $g$ the morphism of $x \mapsto x^2$, and find the points where $f(x) = g(x)$ and the stalk maps differ. *Hint:* For the first part, use the lemma. For the second part, $f$ and $g$ agree at the closed points $x = 0$ and $x = 1$, and a stalk map determines the map on an affine neighbourhood.

### Notes and history

Restriction to opens is the basic tool of the local study of schemes in EGA I. The uniqueness lemma is Tag 0BX6 of the Stacks project.

The Mathlib Author of `AlgebraicGeometry.OpenImmersion`, `AlgebraicGeometry.Restrict`, `AlgebraicGeometry.ResidueField` and `AlgebraicGeometry.SpreadingOut` is Andrew Yang.

### Reference

<?reference?>
