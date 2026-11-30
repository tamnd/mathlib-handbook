---
title: Images, preimages and restrictions of linear maps
kind: theory
modules:
  - Mathlib.Algebra.Module.Submodule.Map
  - Mathlib.Algebra.Module.Submodule.LinearMap
  - Mathlib.Algebra.Module.Submodule.EqLocus
explains:
  E3: [Submodule.map, Submodule.comap]
  E2: [Submodule.giMapComap, Submodule.gciMapComap, Submodule.subtype, Submodule.inclusion, LinearMap.domRestrict, LinearMap.codRestrict, LinearMap.restrict, LinearMap.eqLocus]
  E1: auto
lower:
  Submodule.giMapComap: "the Galois insertion form of Submodule.map_comap_eq_of_surjective, a part of the API of Submodule.map and Submodule.comap"
  Submodule.gciMapComap: "the Galois coinsertion form of Submodule.comap_map_eq_of_injective, a part of the API of Submodule.map and Submodule.comap"
  Submodule.subtype: "the inclusion of a submodule as a linear map, a basic part of the API of Submodule"
  Submodule.inclusion: "the inclusion of nested submodules, the form of Submodule.subtype with a submodule as the target"
  LinearMap.domRestrict: "the composition of a linear map with Submodule.subtype, a basic construction of the API of LinearMap"
  LinearMap.codRestrict: "the corestriction of a linear map to a submodule that contains its values, the general form of LinearMap.rangeRestrict"
  LinearMap.restrict: "the restriction of a map to submodules p and q with f(p) in q, the combination of LinearMap.domRestrict and LinearMap.codRestrict"
  LinearMap.eqLocus: "the equalizer of two linear maps, equal to the kernel of the difference by LinearMap.eqLocus_eq_ker_sub"
families: []
requires: [V04, V05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Images, preimages and restrictions of linear maps

### Overview

A linear map $f : M \to N$ moves submodules in two directions. It pushes a submodule $p$ of $M$ forward to its image $f(p)$, and it pulls a submodule $q$ of $N$ back to its preimage $f^{-1}(q)$. The kernel is the preimage of $0$, and the range is the image of $M$, so these two operations contain the two submodules of Section 2. They also explain how the submodules of a quotient correspond to the submodules of the module, as in the correspondence theorem of Section 3.

A linear map also gives new linear maps when the domain or the codomain is made smaller. If $f$ sends a submodule $p$ into a submodule $q$, then $f$ restricts to a linear map $p \to q$. Chapter 5 uses this step all the time: an endomorphism that leaves a subspace invariant restricts to an endomorphism of the subspace, and the characteristic polynomial of the restriction divides the characteristic polynomial of the whole map.

This section defines the image and the preimage of submodules, proves that they form a Galois connection, and treats the cases of a surjective map and of an injective map. Then it defines the inclusions of submodules, the three kinds of restriction, and the set where two linear maps agree. Section 5 lists the library that computes with these objects. This section gives the statements and the proofs.

### Definitions

**Definition (Image of a submodule).** Let $f : M \to N$ be a linear map and let $p$ be a submodule of $M$. The image of $p$ is the set $f(p) = \{f(x) : x \in p\}$. It is a submodule of $N$.

The image is a submodule by the theorem on images of Section 2: $0 = f(0)$, $f(x) + f(y) = f(x + y)$ and $r f(x) = f(r x)$. The image answers the question "where does $f$ send $p$?", and it gives the range as the special case $\operatorname{im} f = f(M)$. Its first properties follow at once from the definition. The image is monotone: $p \le p'$ gives $f(p) \le f(p')$. It sends $0$ to $0$. The identity map sends $p$ to $p$, and the image along a composition is the image of the image, $(g \circ f)(p) = g(f(p))$. The image of a span is the span of the image, $f(\operatorname{span} S) = \operatorname{span} f(S)$, by Section 2.

::: mathlib
`Submodule.map` · `Mathlib.Algebra.Module.Submodule.Map`

The image `Submodule.map f p` of `p : Submodule R M` under a semilinear map `f : M →ₛₗ[σ₁₂] M₂`. The membership lemma `Submodule.mem_map` says `x ∈ map f p ↔ ∃ y ∈ p, f y = x`. For a semilinear map, the class `RingHomSurjective σ₁₂` is needed: the image of a submodule is closed under the scalars of the target only when each scalar of the target comes from a scalar of the source. A linear map has `σ₁₂ = RingHom.id R`, and this class is found at once.

<?decl Submodule.map?>
:::

**Definition (Preimage of a submodule).** Let $f : M \to N$ be linear and let $q$ be a submodule of $N$. The preimage of $q$ is the set $f^{-1}(q) = \{x \in M : f(x) \in q\}$. It is a submodule of $M$.

The preimage is a submodule: $f(0) = 0 \in q$, and if $f(x), f(y) \in q$, then $f(x + y) = f(x) + f(y) \in q$ and $f(r x) = r f(x) \in q$. The preimage gives the kernel as the special case $\ker f = f^{-1}(0)$, and the preimage of each $q$ contains the kernel. Its first properties are again direct. The preimage is monotone, $f^{-1}(N) = M$, the identity map pulls $q$ back to $q$, and $(g \circ f)^{-1}(q) = f^{-1}(g^{-1}(q))$. Unlike the image, the preimage needs no condition on the scalars, since it is defined by the condition $f(x) \in q$ on each vector.

::: mathlib
`Submodule.comap` · `Mathlib.Algebra.Module.Submodule.Map`

The preimage `Submodule.comap f q` of `q : Submodule R₂ M₂` under `f : M →ₛₗ[σ₁₂] M₂`. The membership lemma `Submodule.mem_comap` says `x ∈ comap f q ↔ f x ∈ q`, and it holds by definition. The kernel `LinearMap.ker f` is defined as `comap f ⊥`, and `Submodule.comap_bot` states this.

<?decl Submodule.comap?>
:::

**Definition (Inclusion of a submodule).** Let $p$ be a submodule of $M$. The inclusion of $p$ is the linear map $\iota_p : p \to M$, $x \mapsto x$. It is injective, and its range is $p$.

The inclusion lets a statement about $M$ apply to the elements of $p$. A submodule is a module of its own, so a map out of $p$ and a map out of $M$ live in different places, and the inclusion connects them.

**Definition (Inclusion of nested submodules).** Let $p \le p'$ be submodules of $M$. The inclusion of $p$ in $p'$ is the linear map $p \to p'$, $x \mapsto x$.

This map is the inclusion $\iota_p$ with its codomain made smaller. It is injective, and its composition with $\iota_{p'}$ is $\iota_p$.

**Definition (Restriction of the domain).** Let $f : M \to N$ be linear and let $p$ be a submodule of $M$. The restriction of $f$ to $p$ is $f|_p = f \circ \iota_p : p \to N$.

**Definition (Restriction of the codomain).** Let $f : M \to N$ be linear and let $q$ be a submodule of $N$ with $f(x) \in q$ for each $x \in M$. The corestriction of $f$ to $q$ is the linear map $M \to q$, $x \mapsto f(x)$.

The map $f$ with its codomain restricted to the range, of Section 2, is the case $q = \operatorname{im} f$.

**Definition (Restriction to a pair of submodules).** Let $f : M \to N$ be linear, $p$ a submodule of $M$ and $q$ a submodule of $N$ with $f(p) \subseteq q$. The restriction of $f$ to $p$ and $q$ is the linear map $p \to q$, $x \mapsto f(x)$.

This is the corestriction of $f|_p$ to $q$. The case $M = N$ and $p = q$ is the restriction of an endomorphism to an invariant submodule.

**Definition (Equalizer of two linear maps).** Let $f, g : M \to N$ be linear. The equalizer of $f$ and $g$ is the set $\{x \in M : f(x) = g(x)\}$. It is a submodule of $M$.

The equalizer contains $0$, since $f(0) = 0 = g(0)$. If $f(x) = g(x)$ and $f(y) = g(y)$, then $f(x + y) = g(x + y)$ and $f(r x) = r f(x) = r g(x) = g(r x)$. The equalizer is the tool behind the proofs that two linear maps agree on a span.

### Theorems and proofs

**Theorem (Galois connection).** Let $f : M \to N$ be linear, $p$ a submodule of $M$ and $q$ a submodule of $N$. Then $f(p) \le q$ if and only if $p \le f^{-1}(q)$. In particular, $p \le f^{-1}(f(p))$ and $f(f^{-1}(q)) \le q$.

*Proof.* The inclusion $f(p) \le q$ says that $f(x) \in q$ for each $x \in p$. The inclusion $p \le f^{-1}(q)$ says that each $x \in p$ satisfies $f(x) \in q$. These are the same condition. Put $q = f(p)$ to get $p \le f^{-1}(f(p))$, and put $p = f^{-1}(q)$ to get $f(f^{-1}(q)) \le q$. $\square$

A Galois connection has formal consequences. The image preserves sums, $f(p + p') = f(p) + f(p')$, and the preimage preserves intersections, $f^{-1}(q \cap q') = f^{-1}(q) \cap f^{-1}(q')$. Section 5 lists these lemmas.

**Proposition (Surjective maps).** Let $f : M \to N$ be a surjective linear map. Then $f(f^{-1}(q)) = q$ for each submodule $q$ of $N$. So the preimage is injective on submodules, and the image is surjective onto the submodules of $N$.

*Proof.* The Galois connection gives $f(f^{-1}(q)) \le q$. Let $y \in q$. The map $f$ is surjective, so $y = f(x)$ for some $x \in M$. Then $f(x) \in q$, so $x \in f^{-1}(q)$, and $y = f(x) \in f(f^{-1}(q))$. If $f^{-1}(q) = f^{-1}(q')$, apply $f$ to get $q = q'$. $\square$

**Proposition (Injective maps).** Let $f : M \to N$ be an injective linear map. Then $f^{-1}(f(p)) = p$ for each submodule $p$ of $M$. So the image is injective on submodules.

*Proof.* The Galois connection gives $p \le f^{-1}(f(p))$. Let $x \in f^{-1}(f(p))$. Then $f(x) = f(y)$ for some $y \in p$. The map $f$ is injective, so $x = y \in p$. If $f(p) = f(p')$, take preimages to get $p = p'$. $\square$

**Proposition (Preimage of an image).** Let $M$ and $N$ be modules over a ring and let $f : M \to N$ be linear. Then $f^{-1}(f(p)) = p + \ker f$ for each submodule $p$ of $M$. If $f$ is surjective, then $p \mapsto f(p)$ is a bijection from the submodules of $M$ that contain $\ker f$ to the submodules of $N$, with inverse $q \mapsto f^{-1}(q)$.

*Proof.* Let $x \in f^{-1}(f(p))$, so $f(x) = f(y)$ with $y \in p$. Then $x - y \in \ker f$, and $x = y + (x - y) \in p + \ker f$. Conversely, $f(y + k) = f(y)$ for $y \in p$ and $k \in \ker f$. For the second claim, a preimage $f^{-1}(q)$ contains $\ker f = f^{-1}(0)$. If $p \supseteq \ker f$, then $f^{-1}(f(p)) = p + \ker f = p$. If $f$ is surjective, then $f(f^{-1}(q)) = q$ by the proposition on surjective maps. So the two maps are inverse bijections. $\square$

The correspondence theorem of Section 3 is the case of the quotient map $\pi : M \to M / N$, whose kernel is $N$.

**Proposition (Kernel and range of a restriction).** Let $f : M \to N$ be linear and let $p$ be a submodule of $M$. Then $\ker(f|_p) = \{x \in p : f(x) = 0\}$, which is $p \cap \ker f$ seen inside $p$, and $\operatorname{im}(f|_p) = f(p)$. A corestriction of $f$ has the same kernel as $f$.

*Proof.* The value of $f|_p$ at $x \in p$ is $f(x)$. So $f|_p(x) = 0$ if and only if $x \in \ker f$, and the values of $f|_p$ form the set $f(p)$. A corestriction has the same values as $f$, and the inclusion of $q$ in $N$ is injective, so a corestriction sends $x$ to $0$ exactly when $f(x) = 0$. $\square$

**Proposition (Equalizer and span).** Let $f, g : M \to N$ be linear and let $S \subseteq M$. If $f(s) = g(s)$ for each $s \in S$, then $f(x) = g(x)$ for each $x \in \operatorname{span} S$. If $M$ and $N$ are modules over a ring, then the equalizer of $f$ and $g$ is $\ker(f - g)$.

*Proof.* The equalizer is a submodule that contains $S$, so it contains $\operatorname{span} S$, the smallest such submodule. Over a ring, $f(x) = g(x)$ if and only if $(f - g)(x) = f(x) - g(x) = 0$. $\square$

This is the second half of the theorem on extensionality of Section 2, now with a name for the submodule in its proof.

### Examples

**Example (The image of a plane under a projection).** Let $f : \mathbb{R}^3 \to \mathbb{R}^2$, $f(x, y, z) = (x, y)$. The plane $p = \{x + y + z = 0\}$ is spanned by $(1, -1, 0)$ and $(1, 0, -1)$. So $f(p)$ is spanned by $f(1, -1, 0) = (1, -1)$ and $f(1, 0, -1) = (1, 0)$. These two vectors span $\mathbb{R}^2$, so $f(p) = \mathbb{R}^2$. The line $L = \mathbb{R}(0, 0, 1)$ goes to $f(L) = 0$, since $L = \ker f$. The image can make a submodule smaller, and it can send a nonzero submodule to $0$.

**Example (Images in $\mathbb{Z}$).** Let $f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = 6x$, a $\mathbb{Z}$-linear map. Each submodule of $\mathbb{Z}$ is $n \mathbb{Z}$ for some $n \ge 0$, by Section 11. The image of $n \mathbb{Z}$ is $6n \mathbb{Z}$. In particular $f(\mathbb{Z}) = 6 \mathbb{Z} = \operatorname{im} f$, and $f(2 \mathbb{Z}) = 12 \mathbb{Z}$. The map $f$ is injective, so the image is injective on submodules: $6n \mathbb{Z} = 6m \mathbb{Z}$ forces $n = m$.

**Example (The preimage of a line).** Let $f$ be the projection $(x, y, z) \mapsto (x, y)$ of the first example, and let $q = \mathbb{R}(1, 1)$. Then $f^{-1}(q) = \{(x, y, z) : (x, y) \in \mathbb{R}(1, 1)\} = \{(x, y, z) : x = y\}$. This is the plane spanned by $(1, 1, 0)$ and $(0, 0, 1)$. It contains $\ker f = \mathbb{R}(0, 0, 1)$, as each preimage must. The map $f$ is surjective, and indeed $f(f^{-1}(q)) = q$.

**Example (Preimages in $\mathbb{Z}$ and a map that is not surjective).** Let $g : \mathbb{Z} \to \mathbb{Z}$, $g(x) = 2x$. Then $g^{-1}(3 \mathbb{Z}) = \{x : 2x \in 3 \mathbb{Z}\} = 3 \mathbb{Z}$, because $3$ divides $2x$ only when $3$ divides $x$. So $g(g^{-1}(3 \mathbb{Z})) = g(3 \mathbb{Z}) = 6 \mathbb{Z}$, a proper submodule of $3 \mathbb{Z}$. The equality $g(g^{-1}(q)) = q$ fails, because $g$ is not surjective. On the other side, $g^{-1}(g(3 \mathbb{Z})) = g^{-1}(6 \mathbb{Z}) = 3 \mathbb{Z}$, as the proposition on injective maps predicts.

**Example (The derivative on an invariant subspace).** Let $P_3$ be the real polynomials of degree at most $3$, with the derivative $D$. The subspace $P_1 = \{a + b x\}$ satisfies $D(P_1) = P_0 \subseteq P_1$. So $D$ restricts to an endomorphism $D_1 : P_1 \to P_1$, $a + b x \mapsto b$. In the basis $1, x$ the restriction has the matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. Its kernel is $P_0 = P_1 \cap \ker D$, as the proposition on restrictions says. The image $D(P_3) = P_2$ is a subspace of $P_3$, so $D$ also has a corestriction $P_3 \to P_2$, which is surjective.

**Example (An equalizer).** Let $f, g : \mathbb{R}^2 \to \mathbb{R}$, $f(x, y) = x + y$ and $g(x, y) = 2x$. The equalizer is $\{(x, y) : x + y = 2x\} = \{(x, y) : y = x\} = \mathbb{R}(1, 1)$. It is the kernel of $(f - g)(x, y) = y - x$. Two linear maps that agree on $(1, 1)$ agree on the whole line through it, but not on $\mathbb{R}^2$.

### The library around it

Section 5 gives the lemmas that compute with `Submodule.map` and `Submodule.comap`, such as `Submodule.map_sup`, `Submodule.comap_inf`, `Submodule.map_comp` and `Submodule.comap_comp`. The Galois connection is `Submodule.gc_map_comap`, and the two propositions on surjective and injective maps are `Submodule.map_comap_eq_of_surjective` and `Submodule.comap_map_eq_of_injective`. The formula for the preimage of an image is `Submodule.comap_map_eq`.

- `Submodule.giMapComap`: for a surjective `f`, the pair `map f` and `comap f` is a `GaloisInsertion`. This packs the proposition on surjective maps in the form of the order theory of Volume 4.
- `Submodule.gciMapComap`: for an injective `f`, the pair `map f` and `comap f` is a `GaloisCoinsertion`, the packed form of the proposition on injective maps.
- `Submodule.subtype`: the inclusion `p.subtype : ↥p →ₗ[R] M`. The lemmas `Submodule.injective_subtype`, `Submodule.ker_subtype` and `Submodule.range_subtype` state that it is injective, that its kernel is `⊥` and that its range is `p`.
- `Submodule.inclusion`: the map `↥p →ₗ[R] ↥p'` from a proof of `p ≤ p'`. The lemma `Submodule.subtype_comp_inclusion` states that its composition with `p'.subtype` is `p.subtype`.
- `LinearMap.domRestrict`: the restriction `f.domRestrict p : ↥p →ₗ[R] M₂`. The lemmas `LinearMap.ker_domRestrict` and `LinearMap.range_domRestrict` give its kernel and its range.
- `LinearMap.codRestrict`: the corestriction `LinearMap.codRestrict p f h : M →ₗ[R] ↥p` from a proof `h` that each value lies in `p`. The lemma `LinearMap.subtype_comp_codRestrict` states that the inclusion of `p` after it gives `f` back, and `LinearMap.ker_codRestrict` states that its kernel is `ker f`.
- `LinearMap.restrict`: the restriction `f.restrict h : ↥p →ₗ[R] ↥q` from a proof `h : ∀ x ∈ p, f x ∈ q`. The lemma `LinearMap.restrict_apply` gives its value. Chapter 5 uses it for endomorphisms and invariant submodules.
- `LinearMap.eqLocus`: the equalizer `f.eqLocus g : Submodule R M`, with the membership lemma `LinearMap.mem_eqLocus`. Over a ring, `LinearMap.eqLocus_eq_ker_sub` identifies it with the kernel of `f - g`, and `LinearMap.eqOn_span` is the proposition on spans.

### Exercises

1. (A) Let $f : \mathbb{Q}^3 \to \mathbb{Q}^2$, $f(x, y, z) = (x + y, y + z)$. Compute $f(p)$ for $p = \mathbb{Q}(1, -1, 1)$, and compute $f^{-1}(q)$ for $q = \mathbb{Q}(1, 0)$.
2. (A) Show that $f(f^{-1}(q)) = q \cap \operatorname{im} f$ for each linear map $f : M \to N$ and each submodule $q$ of $N$.
3. (A) Let $f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = 4x$. Compute $f^{-1}(6 \mathbb{Z})$ and $f(f^{-1}(6 \mathbb{Z}))$.
4. (B) Find a linear map $f$ and submodules $p, p'$ with $f(p \cap p') \ne f(p) \cap f(p')$. Show that equality holds when $f$ is injective.
5. (B) Let $f : M \to N$ be surjective, over a ring. Prove that $f$ induces a bijection between the submodules $p \supseteq \ker f$ of $M$ and the submodules of $N$ that preserves the order. Deduce the correspondence theorem of Section 3.
6. (B) Let $T$ be an endomorphism of $M$ and let $p$ be a submodule with $T(p) \subseteq p$. Show that the restriction $p \to p$ is injective when $T$ is injective. Show that it need not be surjective when $T$ is bijective. Hint: take $M = \mathbb{Q}[x, x^{-1}]$, $T$ the product by $x$, and $p = \mathbb{Q}[x]$.
7. (C) Let $V$ be a vector space and let $f, g : V \to W$ be linear maps that agree on a set $S$. Show that the equalizer of $f$ and $g$ is the largest submodule on which they agree, and give an example where it is strictly larger than $\operatorname{span} S$.

### Notes and history

The image and the preimage of a subspace appear in each textbook of linear algebra as soon as kernels and ranges do. The view of the pair as a Galois connection comes from lattice theory, and it explains at once why the image respects sums and the preimage respects intersections.

In Mathlib, the names `map` and `comap` are shared by many structures: subgroups, subrings, ideals, filters and measures. The same pattern of lemmas, with a Galois connection, a Galois insertion for surjective maps and a Galois coinsertion for injective maps, appears in each of them.

### Reference

<?reference?>
