---
title: Group actions, orbits and stabilizers
kind: theory
modules:
  - Mathlib.Algebra.Group.Action.Defs
  - Mathlib.GroupTheory.GroupAction.Defs
  - Mathlib.GroupTheory.GroupAction.Quotient
  - Mathlib.Algebra.Pointwise.Stabilizer
  - Mathlib.GroupTheory.GroupAction.Basic
  - Mathlib.GroupTheory.GroupAction.Transitive
  - Mathlib.GroupTheory.GroupAction.OfQuotient
  - Mathlib.GroupTheory.GroupAction.Support
  - Mathlib.GroupTheory.GroupAction.Ring
  - Mathlib.Algebra.Torsor.Defs
explains:
  E3: [MulAction.card_orbit_mul_card_stabilizer_eq_card_group, MulAction, MulAction.orbit, MulAction.stabilizer, MulAction.orbitEquivQuotientStabilizer, MulAction.selfEquivSigmaOrbitsQuotientStabilizer, IsScalarTower, SMulCommClass, AddTorsor]
  E2: [MulAction.mem_orbit_iff, MulAction.mem_stabilizer_iff, MulAction.orbitRel, MulAction.toPermHom, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  E1: auto
families: []
requires: [V05.C04]
reads_with: ["MIL"]
lean:
  - MathlibHandbook/V05/C06/Examples.lean
  - MathlibHandbook/V05/C06/Exercises.lean
  - MathlibHandbook/V05/C06/Solutions.lean
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Group actions, orbits and stabilizers

### Overview

Groups arise as groups of symmetries: the rotations of a cube, the permutations of a set, the invertible linear maps of a space. A group action makes this precise. It is a rule by which each element of a group $G$ moves the points of a set $X$. An action splits $X$ into orbits, and it gives each point a stabilizer, the subgroup of the elements that fix it. The orbit-stabilizer theorem relates the two: the size of an orbit is the index of the stabilizer.

This theorem is the main counting tool of finite group theory. The next section applies it to the action of $G$ on itself by conjugation, which gives the class equation. Chapter 8 applies it to actions on sets of subgroups and of cosets, which gives the Sylow theorems.

### Definitions

**Definition (Action).** An action of a group $G$ on a set $X$ is a map $G \times X \to X$, $(g, x) \mapsto g \cdot x$, with $1 \cdot x = x$ and $g \cdot (h \cdot x) = (g h) \cdot x$ for all $g, h \in G$ and $x \in X$.

::: mathlib
`MulAction` · `Mathlib.Algebra.Group.Action.Defs`

The class `MulAction G X` gives the notation `g • x`, with the axioms `one_smul` and `SemigroupAction.mul_smul`; `MulAction` extends `SemigroupAction`. The form `smul_smul : g • h • x = (g * h) • x` is the second axiom read from left to right. It needs only a monoid `G`. The additive form is `AddAction`, with the notation `g +ᵥ x`.

<?decl MulAction?>
:::

**Definition (Orbit and stabilizer).** Let $G$ act on $X$ and let $x \in X$. The orbit of $x$ is $G x = \{g \cdot x : g \in G\}$. The stabilizer of $x$ is $G_x = \{g \in G : g \cdot x = x\}$.

::: mathlib
`MulAction.orbit` · `Mathlib.GroupTheory.GroupAction.Defs`

The orbit as a set, `MulAction.orbit G x : Set X`. It is the range of the map `fun g => g • x`.

<?decl MulAction.orbit?>
:::

::: mathlib
`MulAction.mem_orbit_iff` · `Mathlib.GroupTheory.GroupAction.Defs`

The membership: `y ∈ orbit G x ↔ ∃ g, g • x = y`. The lemma `MulAction.mem_orbit_self` gives `x ∈ orbit G x`.

<?decl MulAction.mem_orbit_iff?>
:::

::: mathlib
`MulAction.stabilizer` · `Mathlib.GroupTheory.GroupAction.Defs`

The stabilizer as a `Subgroup G`, when `G` is a group. For a monoid there is `MulAction.stabilizerSubmonoid`.

<?decl MulAction.stabilizer?>
:::

::: mathlib
`MulAction.mem_stabilizer_iff` · `Mathlib.GroupTheory.GroupAction.Defs`

The membership: `g ∈ stabilizer G x ↔ g • x = x`. It is a `simp` lemma.

<?decl MulAction.mem_stabilizer_iff?>
:::

**Definition (Transitive and faithful).** The action is transitive if $X$ is one orbit. It is faithful if only $g = 1$ fixes each point. The kernel of the action is the set of the $g$ that fix each point.

In Mathlib these are the classes `MulAction.IsPretransitive` and `FaithfulSMul`. The prefix "pre" means that $X$ may be empty.

The same set often carries several actions at once. A vector space over $\mathbb{R}$ is also acted on by $\mathbb{Z}$ and by $\mathbb{Q}$, and a group acts on itself from the left and from the right. The next two definitions say when such actions fit together.

**Definition (Scalar tower).** Let $M$ act on $N$, let $N$ act on $X$, and let $M$ act on $X$. The three actions form a scalar tower if $(m \cdot n) \cdot x = m \cdot (n \cdot x)$ for all $m \in M$, $n \in N$ and $x \in X$.

The condition says that the action of $M$ on $X$ is the action of $N$, seen through the action of $M$ on $N$. A first case is $N = M$, with $M$ acting on itself by multiplication: then the condition is $(m n) \cdot x = m \cdot (n \cdot x)$, which is the second axiom of an action. A second case is $N = X$ a monoid on which $M$ acts: then the condition is $(m \cdot y) z = m \cdot (y z)$, so a scalar moves out of a product on the left.

::: mathlib
`IsScalarTower` · `Mathlib.Algebra.Group.Action.Defs`

A class in `Prop` over three `SMul` instances, with the field `smul_assoc : (x • y) • z = x • y • z`. Mathlib asks only for `SMul`, not for actions, so the class also serves for modules and algebras. The instance `IsScalarTower.left` is the first case above, and `smul_mul_assoc` is the second.

<?decl IsScalarTower?>
:::

**Definition (Commuting actions).** Let $M$ and $N$ act on the same set $X$. The actions commute if $m \cdot (n \cdot x) = n \cdot (m \cdot x)$ for all $m \in M$, $n \in N$ and $x \in X$.

The condition says that each map $x \mapsto m \cdot x$ respects the action of $N$. The relation is symmetric in $M$ and $N$. If $M$ is commutative, then the action of $M$ commutes with itself. If the actions commute, then $M$ maps the fixed points of $N$ to fixed points of $N$: if $n \cdot x = x$ for each $n$, then $n \cdot (m \cdot x) = m \cdot (n \cdot x) = m \cdot x$.

::: mathlib
`SMulCommClass` · `Mathlib.Algebra.Group.Action.Defs`

A class in `Prop` over two `SMul` instances on the same type, with the field `SMulCommClass.smul_comm`. The symmetry is `SMulCommClass.symm`. For a monoid with an action, `SMulCommClass M β β` gives `mul_smul_comm : x * s • y = s • (x * y)`.

<?decl SMulCommClass?>
:::

**Definition (Torsor).** Let $G$ be an additive group. A torsor of $G$ is a nonempty set $P$ with an action $(g, p) \mapsto g +_v p$ of $G$ and a difference map $P \times P \to G$, $(p, q) \mapsto p -_v q$, such that
$$(p -_v q) +_v q = p \quad \text{and} \quad (g +_v p) -_v p = g$$
for all $p, q \in P$ and $g \in G$.

A torsor is a copy of $G$ with no chosen zero. The model is the plane of points, acted on by the vectors: two points have a difference vector, a vector moves a point, but two points have no sum. The first properties: $p -_v p = 0$, $(p_1 -_v p_2) + (p_2 -_v p_3) = p_1 -_v p_3$, and for a fixed $p_0 \in P$ the map $g \mapsto g +_v p_0$ is a bijection $G \to P$. The theorem on torsors below proves them, and shows that a torsor is the same thing as a free and transitive action on a nonempty set.

::: mathlib
`AddTorsor` · `Mathlib.Algebra.Torsor.Defs`

The class `AddTorsor G P` extends `AddAction G P` and `VSub G P` and asks for `Nonempty P`, with the axioms `vsub_vadd` and `vadd_vsub`. The group `G` is an `outParam`, so instance search finds it from `P`. Each additive group is a torsor of itself by `AddGroup.instAddTorsor`, and the multiplicative form `Torsor` is the subject of Section 3 of this chapter.

<?decl AddTorsor?>
:::

### Theorems and proofs

**Theorem (Actions are homomorphisms).** Let $G$ act on $X$. For $g \in G$, the map $\sigma_g : X \to X$, $x \mapsto g \cdot x$, is a bijection, and $g \mapsto \sigma_g$ is a homomorphism $G \to \operatorname{Sym}(X)$. Its kernel is the kernel of the action. Conversely, each homomorphism $\rho : G \to \operatorname{Sym}(X)$ gives an action $g \cdot x = \rho(g)(x)$.

*Proof.* The axioms give $\sigma_g \circ \sigma_{g^{-1}} = \sigma_{g g^{-1}} = \sigma_1 = \mathrm{id}$, and also $\sigma_{g^{-1}} \circ \sigma_g = \mathrm{id}$. So $\sigma_g$ is a bijection with inverse $\sigma_{g^{-1}}$. The second axiom says $\sigma_g \circ \sigma_h = \sigma_{g h}$, so $g \mapsto \sigma_g$ is a homomorphism. Its kernel is the set of the $g$ with $\sigma_g = \mathrm{id}$, which is the kernel of the action. For the converse, $\rho(1) = \mathrm{id}$ and $\rho(g) \circ \rho(h) = \rho(g h)$ are the two axioms. $\square$

::: mathlib
`MulAction.toPermHom` · `Mathlib.Algebra.Group.Action.End`

The homomorphism `G →* Equiv.Perm X` of the theorem. The single bijection $\sigma_g$ is `MulAction.toPerm g`. The action is faithful exactly when this map is injective, by `MulAction.toPerm_injective` in one direction.

<?decl MulAction.toPermHom?>
:::

**Theorem (Orbits partition the set).** The relation $x \sim y$ if $y \in G x$ is an equivalence relation on $X$. Its classes are the orbits. So two orbits are equal or disjoint.

*Proof.* Reflexive: $x = 1 \cdot x$. Symmetric: if $y = g \cdot x$, then $g^{-1} \cdot y = (g^{-1} g) \cdot x = x$. Transitive: if $y = g \cdot x$ and $z = h \cdot y$, then $z = (h g) \cdot x$. The class of $x$ is the set of the $y$ with $y \in G x$, which is $G x$. $\square$

::: mathlib
`MulAction.orbitRel` · `Mathlib.GroupTheory.GroupAction.Defs`

The relation as a `Setoid X`. The type of orbits is `MulAction.orbitRel.Quotient G X`. The equivalence `MulAction.selfEquivSigmaOrbits` writes `X` as the disjoint union of its orbits, which is the form used to count.

<?decl MulAction.orbitRel?>
:::

**Theorem (Stabilizers).** Each stabilizer $G_x$ is a subgroup of $G$. Points of the same orbit have conjugate stabilizers: $G_{g \cdot x} = g G_x g^{-1}$.

*Proof.* $1 \cdot x = x$. If $g \cdot x = x$ and $h \cdot x = x$, then $(g h) \cdot x = g \cdot (h \cdot x) = x$ and $g^{-1} \cdot x = g^{-1} \cdot (g \cdot x) = x$. For the second claim, let $k \in G_x$. Then $(g k g^{-1}) \cdot (g \cdot x) = g \cdot (k \cdot x) = g \cdot x$, so $g G_x g^{-1} \subseteq G_{g \cdot x}$. Apply this to the point $g \cdot x$ and the element $g^{-1}$: $g^{-1} G_{g \cdot x} g \subseteq G_x$, which gives the other inclusion. $\square$

::: mathlib
`MulAction.stabilizer_smul_eq_stabilizer_map_conj` · `Mathlib.GroupTheory.GroupAction.Basic`

The second claim: the stabilizer of `g • x` is the image of the stabilizer of `x` under `MulAut.conj g`.

<?decl MulAction.stabilizer_smul_eq_stabilizer_map_conj?>
:::

**Theorem (Orbit-stabilizer).** Let $G$ act on $X$ and let $x \in X$. The map $\Phi : G/G_x \to G x$, $\Phi(g G_x) = g \cdot x$, is a well defined bijection from the left cosets of $G_x$ to the orbit. So $|G x| = [G : G_x]$, and if $G$ is finite, then
$$|G x| \cdot |G_x| = |G|.$$

*Proof.* For $g, h \in G$:
$$g \cdot x = h \cdot x \iff (g^{-1} h) \cdot x = x \iff g^{-1} h \in G_x \iff g G_x = h G_x.$$
The first step applies $g^{-1}$ to both sides, or $g$ in the other direction. The last step is the theorem on cosets of Chapter 4. Read from right to left, the chain says that $\Phi$ is well defined. Read from left to right, it says that $\Phi$ is injective. It is onto, since each point of the orbit is some $g \cdot x = \Phi(g G_x)$. So $|G x|$ is the number of cosets, $[G : G_x]$. For finite $G$, Lagrange's theorem gives $[G : G_x] \cdot |G_x| = |G|$. $\square$

::: mathlib
`MulAction.orbitEquivQuotientStabilizer` · `Mathlib.GroupTheory.GroupAction.Quotient`

The bijection of the theorem, as an equivalence of types between `orbit G x` and `G ⧸ stabilizer G x`. The lemma `MulAction.index_stabilizer` gives the form with the index.

<?decl MulAction.orbitEquivQuotientStabilizer?>
:::

::: mathlib
`MulAction.card_orbit_mul_card_stabilizer_eq_card_group` · `Mathlib.GroupTheory.GroupAction.Quotient`

The counting form: `card (orbit G x) * card (stabilizer G x) = card G`, with `Fintype` instances for the three types.

<?decl MulAction.card_orbit_mul_card_stabilizer_eq_card_group?>
:::

**Theorem (Decomposition into orbits).** Let $G$ act on $X$. Choose a point $x_\omega$ in each orbit $\omega$. Then the map
$$X \to \bigsqcup_{\omega} G/G_{x_\omega}, \qquad x \mapsto (\omega, g G_{x_\omega}) \text{ where } \omega = G x \text{ and } g \cdot x_\omega = x,$$
is a well defined bijection onto the disjoint union of the coset spaces.

*Proof.* By the theorem that orbits partition the set, each $x$ lies in exactly one orbit $\omega$. Then $x \in G x_\omega$, so some $g$ has $g \cdot x_\omega = x$. By the theorem of orbit and stabilizer, the class $g G_{x_\omega}$ does not depend on the choice of $g$, and $\Phi_\omega : G/G_{x_\omega} \to \omega$, $g G_{x_\omega} \mapsto g \cdot x_\omega$, is a bijection. So the map of the theorem sends $x \in \omega$ to $(\omega, \Phi_\omega^{-1}(x))$. Its inverse sends $(\omega, g G_{x_\omega})$ to $g \cdot x_\omega$. Both composites are the identity, because each $\Phi_\omega$ is a bijection and the orbits are disjoint. $\square$

::: mathlib
`MulAction.selfEquivSigmaOrbitsQuotientStabilizer` · `Mathlib.GroupTheory.GroupAction.Quotient`

The bijection as an equivalence `X ≃ Σ ω, G ⧸ stabilizer G ω.out`, where `ω` runs over `Quotient (MulAction.orbitRel G X)` and `ω.out` is the chosen point. The variant `MulAction.selfEquivSigmaOrbitsQuotientStabilizer'` takes any choice of points, and `MulAction.selfEquivSigmaOrbits` uses the orbits themselves in place of the coset spaces.

<?decl MulAction.selfEquivSigmaOrbitsQuotientStabilizer?>
:::

**Corollary (Orbit sizes divide).** If $G$ is finite, the size of each orbit divides $|G|$. If $X$ is finite with orbits $G x_1, \ldots, G x_k$, then $|X| = \sum_{i=1}^{k} [G : G_{x_i}]$.

*Proof.* The first claim is the theorem with Lagrange's theorem. The second claim follows because the orbits partition $X$. $\square$

**Theorem (Cayley).** Each group $G$ is isomorphic to a subgroup of $\operatorname{Sym}(G)$. A group of order $n$ is isomorphic to a subgroup of $S_n$.

*Proof.* The group $G$ acts on itself by $g \cdot x = g x$: this is associativity and the unit axiom. The action is faithful, because $g \cdot 1 = g$, so only $g = 1$ fixes $1$. So the homomorphism $G \to \operatorname{Sym}(G)$ is injective, and $G$ is isomorphic to its range by the first isomorphism theorem. If $|G| = n$, a bijection $G \to \{1, \ldots, n\}$ identifies $\operatorname{Sym}(G)$ with $S_n$. $\square$

**Theorem (Action on cosets).** Let $H \le G$ have index $n$. Then $G$ acts on $G/H$ by $g \cdot (x H) = (g x) H$. This gives a homomorphism $\rho : G \to \operatorname{Sym}(G/H) \cong S_n$ with $\ker \rho \le H$.

*Proof.* The rule is well defined: if $x H = y H$, then $x^{-1} y \in H$, and $(g x)^{-1}(g y) = x^{-1} y \in H$. The axioms hold by associativity. If $g \in \ker \rho$, then $g H = H$, so $g \in H$. $\square$

**Theorem (Torsors).** Let $G$ be an additive group and $P$ a torsor of $G$. (1) $p -_v p = 0$ and $(p_1 -_v p_2) + (p_2 -_v p_3) = p_1 -_v p_3$ for all points. (2) The action of $G$ on $P$ is free and transitive, and for each $p_0 \in P$ the map $g \mapsto g +_v p_0$ is a bijection $G \to P$. (3) Conversely, let $G$ act freely and transitively on a nonempty set $P$. For $p, q \in P$ let $p -_v q$ be the unique $g$ with $g +_v q = p$. This makes $P$ a torsor of $G$.

*Proof.* (1) The second axiom with $g = 0$ gives $p -_v p = (0 +_v p) -_v p = 0$. For the second identity, put $g = p_1 -_v p_2$ and $h = p_2 -_v p_3$. By the first axiom twice, $(g + h) +_v p_3 = g +_v (h +_v p_3) = g +_v p_2 = p_1$. Apply $-_v\, p_3$ and the second axiom: $g + h = ((g + h) +_v p_3) -_v p_3 = p_1 -_v p_3$.

(2) Transitive: for $p, q \in P$ the element $p -_v q$ moves $q$ to $p$, by the first axiom. Free: if $g +_v p = h +_v p$, then $g = (g +_v p) -_v p = (h +_v p) -_v p = h$, by the second axiom. So the map $g \mapsto g +_v p_0$ is injective, and it is onto because the action is transitive.

(3) The element $p -_v q$ exists because the action is transitive, and it is unique because the action is free. The first axiom is its definition. For the second, $g$ is an element that moves $p$ to $g +_v p$, so by uniqueness $(g +_v p) -_v p = g$. $\square$

### Examples

**Example (Scalar towers of numbers).** The integers act on $\mathbb{Q}$ by multiplication, $\mathbb{Q}$ acts on $\mathbb{R}^2$ by scalars, and $\mathbb{Z}$ acts on $\mathbb{R}^2$ by scalars. For $n \in \mathbb{Z}$, $q \in \mathbb{Q}$ and $v \in \mathbb{R}^2$, $(n q) v = n (q v)$ by the associativity of the product of real numbers. So the three actions form a scalar tower. The tower says that the action of $\mathbb{Z}$ on $\mathbb{R}^2$ is the restriction of the action of $\mathbb{Q}$.

**Counterexample (Three actions that are not a tower).** Let $M = N = X = \mathbb{Z}$ as monoids under multiplication. Let $M$ act on $N$ and $N$ act on $X$ by multiplication, and let $M$ act on $X$ trivially, $m \cdot x = x$. This last rule is an action: $1 \cdot x = x$ and $m \cdot (m' \cdot x) = x = (m m') \cdot x$. For $m = 2$, $n = 1$ and $x = 1$, the left side of the tower condition is $(2 \cdot 1) \cdot 1 = 2$ and the right side is $2 \cdot (1 \cdot 1) = 1$. So the condition fails. A tower depends on all three actions, not only on two of them.

**Example (Left and right multiplication commute).** Let $G$ act on itself from the left by $g \cdot x = g x$, and let a second copy of $G$ act by $h * x = x h^{-1}$. The second rule is an action: $h * (k * x) = x k^{-1} h^{-1} = x (h k)^{-1} = (h k) * x$. The two actions commute: $g \cdot (h * x) = g x h^{-1} = h * (g \cdot x)$, by associativity. In the same way, the scalars of $\mathbb{R}$ and the matrices of $\mathrm{GL}_2(\mathbb{R})$ act on $\mathbb{R}^2$, and the two actions commute, since $A (c v) = c (A v)$.

**Counterexample (An action that does not commute with itself).** Let $S_3$ act on itself by left multiplication, twice. With $g = (1\,2)$, $h = (1\,3)$ and $x = e$, the two sides of the condition are $g h = (1\,3\,2)$ and $h g = (1\,2\,3)$, as in the counterexample on right multiplication below. So the action does not commute with itself. In general the left action of a monoid commutes with itself if and only if the monoid is commutative.

**Example (Torsors).** The plane $P = \mathbb{R}^2$ of points is a torsor of $G = \mathbb{R}^2$, with $g +_v p = g + p$ and $p -_v q = p - q$. The line $L = \{(x, y) \in \mathbb{R}^2 : x + y = 1\}$ is a torsor of $V = \{(a, b) : a + b = 0\}$ under translation. Indeed, $v + p \in L$ for $v \in V$ and $p \in L$, and $p - q \in V$ for $p, q \in L$, so the two axioms are the identities of vector addition. The set $1 + 3\mathbb{Z}$ is a torsor of $3\mathbb{Z}$ in the same way. In each case no point is special: $L$ has no natural origin.

**Counterexample (Transitive but not a torsor).** The group $(\mathbb{Z}, +)$ acts on $\mathbb{Z}/5$ by $n \cdot x = x + n$. The action is transitive, but it is not free: $0$ and $5$ move each point in the same way. So the element that moves $q$ to $p$ is not unique, and there is no difference map with $(g +_v p) -_v p = g$ for all $g$. The same set is a torsor of $\mathbb{Z}/5$.

**Example (A decomposition into orbits).** Let $S_3$ act on $X = \{1, 2, 3, 4\}$, with $\sigma \cdot 4 = 4$. The orbits are $\{1, 2, 3\}$ and $\{4\}$. Choose the points $1$ and $4$. The stabilizer of $1$ is $\{e, (2\,3)\}$ and the stabilizer of $4$ is $S_3$. The theorem on the decomposition gives a bijection of $X$ with $S_3/\{e, (2\,3)\} \sqcup S_3/S_3$. The two coset spaces have $3$ and $1$ elements, and $3 + 1 = 4 = |X|$. The point $2$ goes to the coset $(1\,2) \{e, (2\,3)\}$, since $(1\,2) \cdot 1 = 2$.

**Example (Symmetric groups and dihedral groups).** The group $S_n$ acts on $\{1, \ldots, n\}$ by $\sigma \cdot i = \sigma(i)$. The action is transitive. The stabilizer of $n$ is the group of the permutations of $\{1, \ldots, n-1\}$, a copy of $S_{n-1}$. The theorem gives $n \cdot (n-1)! = n!$. The group $D_n$ acts on the $n$ vertices of the regular $n$-gon, transitively. The stabilizer of a vertex is $\{1, t\}$, where $t$ is the reflection in the line through that vertex and the center. So $|D_n| = n \cdot 2 = 2 n$.

**Example (Rotations of the cube).** Let $G$ be the group of rotations of a cube. It acts on the $6$ faces, transitively. The stabilizer of the top face is the group of the $4$ rotations about the vertical axis. So $|G| = 6 \cdot 4 = 24$. With the $8$ vertices instead, the stabilizer of a vertex has the $3$ rotations about a long diagonal, and $8 \cdot 3 = 24$ again.

**Example (Conjugation and cosets).** The group $G$ acts on itself by conjugation, $g \cdot x = g x g^{-1}$. The axioms are $c_1 = \mathrm{id}$ and $c_g c_h = c_{g h}$ of Chapter 2. The orbits are the conjugacy classes and the stabilizer of $x$ is the centralizer of $x$; the next section studies them. The action of $S_3$ on the cosets of $H = \{e, (1\,2)\}$ has kernel $\{e\}$: the kernel is a normal subgroup inside $H$, and $H$ is not normal. So $S_3 \to \operatorname{Sym}(S_3/H) \cong S_3$ is an isomorphism.

**Counterexample (Right multiplication is not a left action).** The rule $g \cdot x = x g$ fails the second axiom when $G$ is not commutative: $g \cdot (h \cdot x) = x h g$, while $(g h) \cdot x = x g h$. In $S_3$, with $x = e$, $g = (1\,2)$ and $h = (1\,3)$, the two sides are $(1\,3)(1\,2) = (1\,2\,3)$ and $(1\,2)(1\,3) = (1\,3\,2)$. The rule $g \cdot x = x g^{-1}$ is a left action.

**Counterexample (Orbit-stabilizer with an infinite group).** The group $(\mathbb{Z}, +)$ acts on $\mathbb{Z}/5$ by $n \cdot x = x + n$. There is one orbit, of size $5$, and the stabilizer of each point is $5\mathbb{Z}$. The bijection $\mathbb{Z}/5\mathbb{Z} \to \mathbb{Z}/5$ holds, but the product formula has no meaning: $|G_x|$ and $|G|$ are infinite. Only the index form $|G x| = [G : G_x]$ survives.

**Example (An action in Lean).**

<?lean MathlibHandbook/V05/C06/Examples.lean#action?>

**Example (Orbits in Lean).**

<?lean MathlibHandbook/V05/C06/Examples.lean#orbit?>

**Example (Stabilizers in Lean).**

<?lean MathlibHandbook/V05/C06/Examples.lean#stabilizer?>

**Example (The orbit-stabilizer theorem in Lean).**

<?lean MathlibHandbook/V05/C06/Examples.lean#orbit_stabilizer?>

**Example (The regular action).**

<?lean MathlibHandbook/V05/C06/Examples.lean#regular?>

### The library around it

The instance `Monoid.toMulAction` makes each monoid act on itself by left multiplication, so `g • x = g * x` for `g x : G` by `smul_eq_mul`. The conjugation action uses the type `ConjAct G` of the next section, to avoid a clash with this instance. The action on cosets is the instance `MulAction.quotient`, and Cayley's theorem is `Equiv.Perm.subgroupOfMulAction`. Fixed points and the sets fixed by one element are `MulAction.fixedPoints` and `MulAction.fixedBy`.

A group that acts on $X$ also acts on the subsets of $X$, by $g \cdot s = \{g x : x \in s\}$. The module `Mathlib.Algebra.Pointwise.Stabilizer` studies the stabilizer of a set under this pointwise action. An element $g$ lies in `MulAction.stabilizer G s` if and only if $g x \in s \iff x \in s$ for each $x$, by `MulAction.mem_stabilizer_set`. For a finite set the inclusion $g \cdot s \subseteq s$ is enough (`MulAction.mem_stabilizer_set_iff_smul_set_subset`), because $g \cdot s$ and $s$ have the same number of elements. The stabilizer of a singleton is the stabilizer of the point (`MulAction.stabilizer_singleton`), and the empty set and the whole set have the stabilizer $\top$. The stabilizers of $s$ and $t$ meet inside the stabilizers of $s \cap t$, $s \cup t$ and $s \setminus t$, by `MulAction.stabilizer_inf_stabilizer_le_stabilizer_inter` and its relatives. For the action of $G$ on itself, a subgroup is its own stabilizer (`MulAction.stabilizer_subgroup`), and the stabilizer $S$ of a set $s$ satisfies $S s = s$ (`MulAction.stabilizer_mul_self`). The lemmas for a `Finset` carry the word finset in the name, as `MulAction.mem_stabilizer_finset`.

The module `Mathlib.GroupTheory.GroupAction.Basic` holds the lemmas on orbits and stabilizers that need a group. A group element maps an orbit onto itself (`MulAction.smul_orbit`). The stabilizers of two points of one orbit are conjugate: `MulAction.stabilizer_smul_eq_stabilizer_map_conj` gives $\operatorname{Stab}(g a) = g \operatorname{Stab}(a) g^{-1}$, and `MulAction.stabilizerEquivStabilizer` is the resulting isomorphism. An action is transitive if and only if the type of orbits has at most one element (`MulAction.pretransitive_iff_subsingleton_quotient`), and each group acts transitively on each of its orbits (`MulAction.instIsPretransitiveElemOrbit`). A point is fixed if and only if its orbit has one element (`MulAction.mem_fixedPoints_iff_card_orbit_eq_one`). An action with trivial stabilizers is a cancellative action, by `isCancelSMul_iff_stabilizer_eq_bot`. For the permutations of a type, a transposition $(a\,b)$ stabilizes a set $S$ if and only if $a$ and $b$ are both in $S$ or both outside it (`Equiv.swap_mem_stabilizer`). The module `Mathlib.GroupTheory.GroupAction.Transitive` gives more forms of transitivity: `MulAction.isPretransitive_iff_base` (each point is $g a$ for a fixed $a$), `MulAction.isPretransitive_iff_orbit_eq_univ`, and `MulAction.IsPretransitive.of_surjective_map`, which carries transitivity along a surjective equivariant map.

Three small modules finish the picture. In `Mathlib.GroupTheory.GroupAction.OfQuotient`, a normal subgroup $H$ acts trivially on its fixed points, so the quotient $G/H$ acts on them; `MulAction.coe_quotient_smul_fixedPoints` computes this action. In `Mathlib.GroupTheory.GroupAction.Support`, `MulAction.Supports G s b` says that each element of $G$ that fixes each point of $s$ also fixes $b$; the lemma `MulAction.Supports.mono` lets $s$ grow. The module `Mathlib.GroupTheory.GroupAction.Ring` gives the instances that make a ring act on itself: `NonUnitalNonAssocSemiring.toDistribSMul` and the scalar towers `NonUnitalNonAssocSemiring.nat_isScalarTower` and `NonUnitalNonAssocRing.int_isScalarTower`.

Common errors of a learner:

- `g • x` and `g * x` are different terms even when `X = G`. Rewrite with `smul_eq_mul` to pass from one to the other.
- `MulAction.orbit G x` is a `Set X`. Its cardinality needs a `Fintype` instance on the subtype, or the use of `Nat.card`.
- The stabilizer depends on the action. When two actions of `G` on `X` are in scope, the instance search chooses one, and type synonyms such as `ConjAct G` select the other.

### Exercises

1. (A) Show that $\mathrm{GL}_2(\mathbb{R})$ acts on $\mathbb{R}^2$ and find the orbits.
2. (A) Find the orbits and the stabilizers of the action of $\langle (1\,2\,3) \rangle$ on $\{1, 2, 3, 4\}$.
3. (B) Use the action on the $12$ edges of a cube to recompute the order of its rotation group.
4. (B) Let $H \le G$ with $[G : H] = n$ and $|G|$ not a divisor of $n!$. Show that $G$ has a normal subgroup $N \ne \{1\}$ with $N \le H$. Hint: use the action on cosets.
5. (L) Prove that $x$ is in its orbit. The solution is `mem_orbit_self_example`.
6. (L) Prove that $g \cdot x$ is in the orbit of $x$. The solution is `smul_mem_orbit_example`.
7. (L) Prove that $1$ is in the stabilizer of $x$. The solution is `one_mem_stabilizer_example`.
8. (C) Let $G$ be finite and let $p$ be the least prime that divides $|G|$. Show that a subgroup of index $p$ is normal. Hint: the image of $G$ in $S_p$ has order dividing $p!$ and $|G|$.
9. (A) Write the bijection of the theorem on the decomposition into orbits for the action of $D_4$ on the set of the $4$ vertices and the $4$ edges of a square.
10. (A) Let $M$ act on a monoid $\beta$, and suppose that $M$, $\beta$, $\beta$ form a scalar tower. Show that $(m \cdot y)(z w) = m \cdot (y z w)$ for $m \in M$ and $y, z, w \in \beta$.
11. (B) Let $M$ and $N$ act on $X$ with commuting actions. Show that $M$ acts on the set of the orbits of $N$ by $m \cdot (N x) = N (m \cdot x)$.
12. (B) Let $P$ be a torsor of an additive group $G$. Prove that $(g +_v p) -_v q = g + (p -_v q)$ and $p -_v (g +_v q) = (p -_v q) - g$ for all $g \in G$ and $p, q \in P$.

### Notes and history

Cayley proved in 1854 that each group is a group of permutations, in the paper that defined abstract groups. Jordan used actions on sets in his Traité of 1870, and the orbit-stabilizer theorem appears there in the form of the counting of the values of functions under permutations. Frobenius made actions of groups a central tool in the 1880s. The word "orbit" comes from the study of transformation groups in geometry.

In Mathlib, `MulAction` is a class over the notation `•`. The same notation serves for scalar multiplication in modules, which are additive groups with an action of a ring, so the theory of this section applies to them without change.

### Reference

<?reference?>
