---
title: The hull-kernel topology and the points of a frame
kind: theory
modules:
  - Mathlib.Topology.Order.HullKernel
  - Mathlib.Topology.Order.Category.FrameAdjunction
explains:
  E2: [PrimitiveSpectrum.hull, PrimitiveSpectrum.kernel, PrimitiveSpectrum.gc, PrimitiveSpectrum.gi, PrimitiveSpectrum.isTopologicalBasis_relativeLower, PrimitiveSpectrum.isOpen_iff, Locale.pt, Locale.adjunctionTopToLocalePT]
  E1: auto
lower:
  PrimitiveSpectrum.hull: "a set defined by one inequality, the order form of the zero set of an ideal"
  PrimitiveSpectrum.kernel: "an abbreviation for the infimum of a set of elements, with no property beyond the Galois connection"
  PrimitiveSpectrum.gc: "a one-line consequence of the definition of an infimum"
  PrimitiveSpectrum.gi: "a short refinement of PrimitiveSpectrum.gc under a generating hypothesis"
  PrimitiveSpectrum.isTopologicalBasis_relativeLower: "a direct computation of the basis of the lower topology on a set of prime elements, a step toward PrimitiveSpectrum.isOpen_iff"
  PrimitiveSpectrum.isOpen_iff: "the description of the open sets of the hull-kernel topology, a short consequence of the basis and of completeness"
  Locale.pt: "the construction of a functor from frame homomorphisms, whose content is the topology on the points"
  Locale.adjunctionTopToLocalePT: "an adjunction whose proof is a direct check that two maps are inverse, a tool for Stone-type dualities rather than a theorem of general topology"
families: []
requires: [V04, V13.C01, V13.C04, V13.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The hull-kernel topology and the points of a frame

### Overview

The Zariski topology on the prime ideals of a ring has a description by order alone. Its closed sets are the sets $V(I)$ of the prime ideals that contain a fixed ideal $I$. The same construction works in any complete lattice $\alpha$ with a chosen set $T$ of prime elements: the closed sets are the sets $\{p \in T : a \le p\}$ for $a \in \alpha$. This is the hull-kernel topology. It is also the lower topology of Section 6 of this chapter, restricted to $T$. The primitive spectrum of a C*-algebra and the spaces of M-ideals of a Banach space are other examples.

The second part of the section goes the other way, from lattices to spaces. A frame is a complete lattice in which finite meets distribute over arbitrary joins, such as the lattice of open sets of a space. A point of a frame is a frame homomorphism to the two-element lattice of truth values. The points of a frame form a space, and this construction is a right adjoint of the functor that takes the frame of open sets of a space.

The text uses the lower topology of Section 6 and the sober spaces of Section 7 of this chapter, and the Galois connections of Volume 4.

### Definitions

Let $\alpha$ be a lattice. An element $p$ is inf-prime if $p$ is not a largest element and, for all $a, b$,
$$a \sqcap b \le p \implies a \le p \text{ or } b \le p.$$
In the lattice of ideals of a commutative ring, each prime ideal is inf-prime: if $IJ \subseteq I \cap J \subseteq P$ and $I \not\subseteq P$, then $J \subseteq P$. In a chain, each element that is not the largest is inf-prime. In the library this is the predicate `InfPrime`.

**Definition (Hull and kernel).** Let $T \subseteq \alpha$. The hull of $a \in \alpha$ is the set $\mathrm{hull}(a) = \{p \in T : a \le p\}$. If $\alpha$ is a complete lattice, the kernel of $S \subseteq T$ is the infimum $\mathrm{ker}(S) = \bigsqcap S$ in $\alpha$.

For the ideals of a ring and $T$ the set of prime ideals, $\mathrm{hull}(I)$ is the set $V(I)$ of the primes that contain $I$, and $\mathrm{ker}(S)$ is the intersection of the primes in $S$. The hull is antitone: if $a \le b$, then $\mathrm{hull}(b) \subseteq \mathrm{hull}(a)$. The kernel is antitone too. The hull of a supremum is the intersection of the hulls, $\mathrm{hull}(\bigsqcup_i a_i) = \bigcap_i \mathrm{hull}(a_i)$, since $p$ is above a supremum exactly when it is above each term (`PrimitiveSpectrum.hull_iSup`).

- `PrimitiveSpectrum.hull`: the hull `hull T a`, as the preimage of `Set.Ici a` in the subtype of $T$.
- `PrimitiveSpectrum.kernel`: the kernel `kernel S`, for `S : Set T`, defined as `sInf (Subtype.val '' S)`.

**Definition (Hull-kernel topology).** Let $\alpha$ carry the lower topology of Section 6 of this chapter, the coarsest topology in which each set $[a, \infty)$ is closed. The hull-kernel topology on $T$ is the subspace topology from $\alpha$.

In this topology each hull $\mathrm{hull}(a) = T \cap [a, \infty)$ is closed. The theorems below show that, for a complete lattice and a set of inf-prime elements, the hulls are all the closed sets. The library does not give the topology a name of its own: it uses the class `Topology.IsLower` on $\alpha$ and the subspace topology on the subtype of $T$.

**Definition (Points of a frame).** Let $L$ be a complete lattice. A point of $L$ is a map $x : L \to \{\text{false}, \text{true}\}$ that preserves finite meets and arbitrary joins: $x(u \sqcap v) = x(u) \wedge x(v)$, $x(\top) = \text{true}$, and $x(\bigsqcup_i u_i)$ is true if and only if some $x(u_i)$ is true. The space of points $\mathrm{pt}(L)$ has as open sets the sets $\{x : x(u) = \text{true}\}$ for $u \in L$.

These sets form a topology: the set for $\top$ is the whole space, the set for $u \sqcap v$ is the intersection of the sets for $u$ and $v$, and the set for $\bigsqcup_i u_i$ is the union of the sets for the $u_i$. For a space $X$ and a point $x \in X$, the map $U \mapsto (x \in U)$ is a point of the frame of open sets of $X$. So each point of $X$ gives a point of its frame. A frame homomorphism $f : L \to M$ gives a continuous map $\mathrm{pt}(M) \to \mathrm{pt}(L)$, $x \mapsto x \circ f$, so $\mathrm{pt}$ is a functor from locales, the opposite of the category of frames, to topological spaces.

::: mathlib
`Locale.pt` · `Mathlib.Topology.Order.Category.FrameAdjunction`

The functor from `Locale`, the opposite category of `Frm`, to `TopCat`. The type of points is `Locale.PT L`, an abbreviation for `FrameHom L Prop`, and `Locale.PT.isOpen_iff` describes its open sets as above.

<?decl Locale.pt?>
:::

### Theorems and proofs

**Lemma.** If each element of $T$ is inf-prime, then $\mathrm{hull}(a \sqcap b) = \mathrm{hull}(a) \cup \mathrm{hull}(b)$ for all $a, b \in \alpha$.

*Proof.* If $a \le p$ or $b \le p$, then $a \sqcap b \le p$. Conversely, if $a \sqcap b \le p$ and $p$ is inf-prime, then $a \le p$ or $b \le p$. $\square$

This is `PrimitiveSpectrum.hull_inf`. It is the order form of the rule $V(I \cap J) = V(I) \cup V(J)$ of the Zariski topology.

**Proposition (A basis of the hull-kernel topology).** Let $\alpha$ be a lattice with a largest element $\top$ and the lower topology, and let each element of $T$ be inf-prime. Then the complements $T \setminus \mathrm{hull}(a)$, for $a \in \alpha$, form a basis of the hull-kernel topology on $T$.

*Proof.* The lower topology has as a basis the sets $\alpha \setminus (\uparrow a_1 \cup \dots \cup \uparrow a_k)$, where $\uparrow a = [a, \infty)$ and $k \ge 0$ (Section 6 of this chapter). The traces of a basis on a subspace form a basis of the subspace. The trace of such a set on $T$ is $T \setminus (\mathrm{hull}(a_1) \cup \dots \cup \mathrm{hull}(a_k))$. By the lemma and induction on $k$, this is $T \setminus \mathrm{hull}(a_1 \sqcap \dots \sqcap a_k)$. For $k = 0$, the meet is $\top$, and $\mathrm{hull}(\top) = \emptyset$, since an inf-prime element is not the largest element. So the trace is $T = T \setminus \mathrm{hull}(\top)$ also in this case. Conversely each set $T \setminus \mathrm{hull}(a)$ is the trace of the basic set with $k = 1$. $\square$

- `PrimitiveSpectrum.isTopologicalBasis_relativeLower`: the proposition, for a `SemilatticeInf` with `OrderTop` and `[Topology.IsLower α]`. The proof uses `Topology.IsLower.isTopologicalBasis` and `PrimitiveSpectrum.hull_finsetInf`.

**Proposition (The open sets).** Let $\alpha$ be a complete lattice with the lower topology, and let each element of $T$ be inf-prime. A set $S \subseteq T$ is open in the hull-kernel topology if and only if $S = T \setminus \mathrm{hull}(a)$ for some $a \in \alpha$. Equivalently, the closed sets of $T$ are exactly the hulls.

*Proof.* Each hull $T \cap [a, \infty)$ is closed, so its complement is open. Conversely, let $S$ be open. By the last proposition, $S$ is a union of basic sets, $S = \bigcup_{i \in I} (T \setminus \mathrm{hull}(a_i))$. Let $a = \bigsqcup_i a_i$, which exists since $\alpha$ is complete. The hull of a supremum is the intersection of the hulls, so $T \setminus \mathrm{hull}(a) = \bigcup_i (T \setminus \mathrm{hull}(a_i)) = S$. $\square$

- `PrimitiveSpectrum.isOpen_iff`: the open sets, with `PrimitiveSpectrum.isClosed_iff` for the closed sets.

**Proposition (Galois connection).** Let $\alpha$ be a complete lattice and $T \subseteq \alpha$. For each $S \subseteq T$ and $a \in \alpha$,
$$a \le \mathrm{ker}(S) \iff S \subseteq \mathrm{hull}(a).$$

*Proof.* By the definition of an infimum, $a \le \bigsqcap S$ if and only if $a \le p$ for each $p \in S$. This says that each $p \in S$ is in $\mathrm{hull}(a)$. $\square$

So $\mathrm{hull}$ and $\mathrm{ker}$ form an antitone Galois connection. The composite $S \mapsto \mathrm{hull}(\mathrm{ker}(S))$ is a closure operator on the subsets of $T$. If the elements of $T$ are inf-prime, it is the topological closure: the closed sets that contain $S$ are the hulls $\mathrm{hull}(a)$ with $S \subseteq \mathrm{hull}(a)$, that is with $a \le \mathrm{ker}(S)$, and the smallest of them is $\mathrm{hull}(\mathrm{ker}(S))$, since the hull is antitone.

::: mathlib
`PrimitiveSpectrum.gc` · `Mathlib.Topology.Order.HullKernel`

The library has only monotone Galois connections, so it states the result between `Set T` and the order dual `αᵒᵈ`, with the maps `S ↦ toDual (kernel S)` and `a ↦ hull T (ofDual a)`. The closure operator is `PrimitiveSpectrum.gc_closureOperator`.

<?decl PrimitiveSpectrum.gc?>
:::

**Proposition (Galois insertion).** Suppose that $T$ generates $\alpha$ by infima: each $a \in \alpha$ is $\mathrm{ker}(S)$ for some $S \subseteq T$. Then $\mathrm{ker}(\mathrm{hull}(a)) = a$ for each $a$. So $a \mapsto \mathrm{hull}(a)$ is injective, and it reverses the order.

*Proof.* The Galois connection with $S = \mathrm{hull}(a)$ gives $a \le \mathrm{ker}(\mathrm{hull}(a))$. Write $a = \mathrm{ker}(S)$. Each $p \in S$ satisfies $a \le p$, so $S \subseteq \mathrm{hull}(a)$. The kernel is antitone, so $\mathrm{ker}(\mathrm{hull}(a)) \le \mathrm{ker}(S) = a$. $\square$

With the last two propositions, if $T$ consists of inf-prime elements and generates $\alpha$, then $a \mapsto \mathrm{hull}(a)$ is an order-reversing bijection from $\alpha$ onto the closed sets of $T$.

- `PrimitiveSpectrum.gi`: the Galois insertion, under the hypothesis `PrimitiveSpectrum.OrderGenerates T`, with `PrimitiveSpectrum.kernel_hull` for the equation.

**Proposition (The points functor is a right adjoint).** Let $X$ be a space and $L$ a frame. The continuous maps $X \to \mathrm{pt}(L)$ correspond to the frame homomorphisms $L \to \mathcal{O}(X)$, where $\mathcal{O}(X)$ is the frame of open sets of $X$. The correspondence is natural in $X$ and $L$.

*Proof.* Let $\varphi : L \to \mathcal{O}(X)$ be a frame homomorphism. For $x \in X$, let $g(x)$ be the map $u \mapsto (x \in \varphi(u))$. It is a point of $L$, since $\varphi$ preserves finite meets and arbitrary joins, and membership of $x$ turns intersections into conjunctions and unions into disjunctions. The map $g$ is continuous, since the preimage of the basic open set of $u$ is $\varphi(u)$. Conversely, a continuous $g : X \to \mathrm{pt}(L)$ gives $\varphi(u) = g^{-1}(\{y : y(u) = \text{true}\})$, which is open. It is a frame homomorphism, since $u \mapsto \{y : y(u) = \text{true}\}$ is one and preimages preserve intersections and unions. The two constructions are inverse to each other, and both commute with composition. $\square$

The unit of the adjunction sends $x \in X$ to the point $U \mapsto (x \in U)$ of $\mathcal{O}(X)$. Section 7 of this chapter notes that the spaces for which the unit is a homeomorphism are the sober spaces.

::: mathlib
`Locale.adjunctionTopToLocalePT` · `Mathlib.Topology.Order.Category.FrameAdjunction`

The adjunction `topToLocale ⊣ Locale.pt`, where `topToLocale` takes a space to the locale of its open sets. The unit uses `Locale.localePointOfSpacePoint` and the counit uses `Locale.counitAppCont`. Since a locale is a frame in the opposite category, a map of locales from $X$ to $L$ is a frame homomorphism from $L$ to $\mathcal{O}(X)$.

<?decl Locale.adjunctionTopToLocalePT?>
:::

### Examples

**Example (A chain gives the Sierpinski space).** Let $\alpha = \{0 < 1 < 2\}$ and $T = \{0, 1\}$, the elements that are not the largest. Both are inf-prime, since in a chain $a \sqcap b = \min(a, b)$. The hulls are $\mathrm{hull}(0) = \{0, 1\}$, $\mathrm{hull}(1) = \{1\}$ and $\mathrm{hull}(2) = \emptyset$. So the closed sets of $T$ are $\emptyset$, $\{1\}$ and $T$, and the open sets are $T$, $\{0\}$ and $\emptyset$. This is the Sierpinski space. Each element is a kernel: $0 = \mathrm{ker}(\{0\})$, $1 = \mathrm{ker}(\{1\})$ and $2 = \mathrm{ker}(\emptyset)$. So the Galois insertion applies, and $a \mapsto \mathrm{hull}(a)$ is a bijection from the three elements of $\alpha$ onto the three closed sets.

**Example (The Zariski topology).** Let $R$ be a commutative ring, $\alpha$ the complete lattice of its ideals, and $T$ the set of its prime ideals. Each prime ideal is inf-prime, as the definitions show. The hulls are the sets $V(I)$, so the hull-kernel topology is the Zariski topology on the prime spectrum. The kernel of $V(I)$ is the intersection of the primes that contain $I$, which is the radical $\sqrt{I}$ by a theorem of commutative algebra. So $\mathrm{ker}(\mathrm{hull}(I)) = I$ fails for $I = (4)$ in $\mathbb{Z}$, where the kernel is $(2)$, and $T$ does not generate the lattice of all ideals. It generates the lattice of the radical ideals, and there the Galois insertion gives the bijection between radical ideals and closed sets of the spectrum.

**Example (Each T0 space is a hull-kernel space).** Let $X$ be a space, $\alpha = \mathcal{O}(X)$ its frame of open sets, and $p_x = X \setminus \overline{\{x\}}$ for $x \in X$. The set $p_x$ is open and does not contain $x$, so $p_x \ne X$. It is inf-prime: an open set $U$ meets $\overline{\{x\}}$ if and only if $x \in U$, so $U \subseteq p_x$ if and only if $x \notin U$. If $U \cap V \subseteq p_x$, then $x \notin U \cap V$, so $U \subseteq p_x$ or $V \subseteq p_x$. Let $T = \{p_x : x \in X\}$. Then $T \setminus \mathrm{hull}(U) = \{p_x : x \in U\}$. So the map $x \mapsto p_x$ takes the open sets of $X$ to the open sets of $T$. If $X$ is T0, the map is injective, and it is a homeomorphism of $X$ onto $T$.

**Example (A point of a frame that is not a point of the space).** Let $X$ be an infinite set with the cofinite topology. Define $x(U) = \text{true}$ if and only if $U \ne \emptyset$. Two nonempty open sets meet, so $x(U \cap V) = x(U) \wedge x(V)$. A union is nonempty if and only if some term is nonempty. So $x$ is a point of $\mathcal{O}(X)$. It is not of the form $U \mapsto (a \in U)$: the open set $X \setminus \{a\}$ is nonempty and does not contain $a$. So the unit $X \to \mathrm{pt}(\mathcal{O}(X))$ is not onto. The new point is a generic point of the irreducible space $X$, and $X$ is not sober.

### The library around it

The module `Mathlib.Topology.Order.HullKernel` contains the results of the first part, in the namespace `PrimitiveSpectrum`:

- `PrimitiveSpectrum.hull` and `PrimitiveSpectrum.kernel`, with `PrimitiveSpectrum.hull_inf` and `PrimitiveSpectrum.hull_iSup`.
- `PrimitiveSpectrum.isTopologicalBasis_relativeLower`, `PrimitiveSpectrum.isOpen_iff` and `PrimitiveSpectrum.isClosed_iff` for the topology.
- `PrimitiveSpectrum.gc` and `PrimitiveSpectrum.gi` for the Galois connection and insertion, and `PrimitiveSpectrum.closedsGC_closureOperator`, which says that the closure in the topology is $\mathrm{hull}(\mathrm{ker}(S))$.

The module `Mathlib.Topology.Order.Category.FrameAdjunction` contains `Locale.PT`, `Locale.pt` and `Locale.adjunctionTopToLocalePT`. The category of locales and the functor `topToLocale` are in `Mathlib.Topology.Category.Locale`.

### Exercises

1. (A) Let $\alpha = \{0 < 1 < 2 < 3\}$. Find the inf-prime elements, the hulls and the open sets of the hull-kernel topology on the set of inf-prime elements.
2. (A) Let $\alpha = \{0, a, b, 1\}$ with $a$ and $b$ incomparable, and $T = \{0\}$. Show that $\mathrm{hull}(a \sqcap b) \ne \mathrm{hull}(a) \cup \mathrm{hull}(b)$, and say which hypothesis of the lemma fails.
3. (A) Prove that the kernel is antitone and that $S \subseteq \mathrm{hull}(\mathrm{ker}(S))$ for each $S \subseteq T$.
4. (B) In the example of a T0 space, prove that $x \mapsto p_x$ is injective if and only if $X$ is T0.
5. (B) Let $L$ be a complete lattice. Prove that the points of $L$ correspond to the inf-prime elements of $L$. Hint: send $x$ to the join $p$ of the $u$ with $x(u)$ false, and show that $x(u)$ is false if and only if $u \le p$.
6. (B) Find all points of the frame $\mathcal{O}(\mathbb{R})$ for the usual topology of $\mathbb{R}$, and show that the unit $\mathbb{R} \to \mathrm{pt}(\mathcal{O}(\mathbb{R}))$ is a homeomorphism.
7. (C) Prove that for each sober space $X$ the unit $X \to \mathrm{pt}(\mathcal{O}(X))$ is a homeomorphism. Use the irreducible closed sets $X \setminus \bigcup \{U : x(U) = \text{false}\}$.

### Notes and history

The hull-kernel topology is also called the Jacobson topology or the structure topology. It appears in the theory of the primitive spectrum of a ring and of a C*-algebra, and in the theory of M-ideals of Banach spaces. Gierz, Hofmann, Keimel, Lawson, Mislove and Scott, *Continuous Lattices and Domains*, treat it as a lower topology. The adjunction between spaces and locales is the frame of Stone-type dualities. Johnstone, *Stone Spaces*, and Picado and Pultr, *Frames and Locales*, give the full theory.

### Reference

<?reference?>
