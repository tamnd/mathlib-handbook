---
title: Irreducible sets, locally closed sets and Jacobson spaces
kind: theory
modules:
  - Mathlib.Topology.Irreducible
  - Mathlib.Topology.LocallyClosed
  - Mathlib.Topology.JacobsonSpace
  - Mathlib.Topology.KrullDimension
explains:
  E3: [IsIrreducible]
  E2: [IrreducibleSpace, JacobsonSpace, isLocallyClosedAt_tfae, isLocallyClosed_tfae, jacobsonSpace_iff_locallyClosed, JacobsonSpace.discreteTopology, topologicalKrullDim_subspace_le]
  E1: auto
lower:
  IrreducibleSpace: "the class form of IsIrreducible for the set univ, as irreducibleSpace_def states"
  JacobsonSpace: "a notion from commutative algebra, the topological form of a Jacobson ring; this volume needs only its characterisation jacobsonSpace_iff_locallyClosed and its first consequences"
  isLocallyClosedAt_tfae: "a list of equivalent forms of the definition IsLocallyClosedAt, each a short rewriting of the others"
  isLocallyClosed_tfae: "a list of equivalent forms of IsLocallyClosed; the main one is isLocallyClosed_iff_isOpen_coborder of Section 3"
  jacobsonSpace_iff_locallyClosed: "a characterisation of the definition JacobsonSpace by locally closed sets"
  JacobsonSpace.discreteTopology: "a short consequence of the definition JacobsonSpace for spaces with finitely many closed points"
  topologicalKrullDim_subspace_le: "the case of an inclusion of Topology.IsInducing.topologicalKrullDim_le, the monotonicity of the Krull dimension"
families: []
requires: [V04, V13.C01, V13.C02, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Irreducible sets, locally closed sets and Jacobson spaces

### Overview

Section 3 describes the library of irreducible sets, locally closed sets, Jacobson spaces and dimension. This section gives the definitions and the proofs. The spaces of interest here are far from Hausdorff. They are the spaces of algebraic geometry, such as the spectrum of a ring with the Zariski topology, where points need not be closed and two nonempty open sets usually meet.

The section has three parts. The first part defines irreducible sets and proves their first properties: they are connected, their closures are irreducible, and in a Hausdorff space they are points. The second part proves the lists of equivalent forms of local closedness, at a point and globally. The coborder of a set is the tool: a set is locally closed if and only if its coborder is open. The third part uses local closedness to characterise Jacobson spaces, the spaces in which the closed points are dense in each closed set, and it proves that the Krull dimension does not grow on subspaces.

The results fit together as follows. Locally closed sets are the sets that the Jacobson property controls, and irreducible closed sets are the sets that the Krull dimension counts. A student who meets schemes later uses each of these facts without comment.

### Definitions

**Definition (Irreducible set).** A subset $s$ of a topological space $X$ is *irreducible* if $s$ is nonempty and for all open sets $U, V$ that meet $s$, the set $s \cap U \cap V$ is nonempty. It is *preirreducible* if the second condition holds, with no condition of nonemptiness.

The definition is the open form of a condition on closed sets. Take complements: $s$ is preirreducible if and only if, whenever $s \subseteq Z_1 \cup Z_2$ with $Z_1, Z_2$ closed, $s \subseteq Z_1$ or $s \subseteq Z_2$. So an irreducible set is not the union of two proper relatively closed subsets. This is the condition that makes an algebraic variety irreducible, and it is the reason for the name.

The first properties have short proofs.

1. An irreducible set is connected. The condition of preconnectedness asks that $s \cap U \cap V \neq \emptyset$ for open sets $U$ and $V$ that meet $s$ and cover $s$. Irreducibility gives this without the condition of a cover, and $s$ is nonempty.
2. The closure of an irreducible set is irreducible. An open set meets $\overline{s}$ if and only if it meets $s$. So if $U$ and $V$ meet $\overline{s}$, they meet $s$, and $s \cap U \cap V \subseteq \overline{s} \cap U \cap V$ is nonempty.
3. A continuous image of an irreducible set is irreducible. If $U$ and $V$ are open and meet $f(s)$, then $f^{-1}(U)$ and $f^{-1}(V)$ are open and meet $s$. A point of $s \cap f^{-1}(U) \cap f^{-1}(V)$ maps to a point of $f(s) \cap U \cap V$.
4. In a Hausdorff space each irreducible set is a point. Two distinct points of $s$ have disjoint open neighbourhoods $U$ and $V$, which meet $s$, and $s \cap U \cap V = \emptyset$.

Property 4 shows that irreducibility carries no information in analysis. Its home is the topology of algebraic geometry.

::: mathlib
`IsIrreducible` · `Mathlib.Topology.Irreducible`

The definition is `s.Nonempty ∧ IsPreirreducible s`, and `IsPreirreducible s` is the open form of the condition. The closed form is `isPreirreducible_iff_isClosed_union_isClosed`. Properties 1 to 4 are `IsIrreducible.isConnected`, `IsIrreducible.closure`, `IsIrreducible.image` and `IsPreirreducible.subsingleton`.

<?decl IsIrreducible?>
:::

**Definition (Irreducible space).** A space $X$ is *irreducible* if the set $X$ is irreducible. Equivalently, $X$ is nonempty and each two nonempty open sets of $X$ meet, so each nonempty open set is dense.

The class form is convenient for instances. The spectrum of an integral domain with the Zariski topology and an infinite set with the cofinite topology are irreducible spaces. A nonempty open subset of an irreducible space is irreducible, and it is dense.

::: mathlib
`IrreducibleSpace` · `Mathlib.Topology.Irreducible`

The class extends `PreirreducibleSpace X` with the field `toNonempty`. The lemma `irreducibleSpace_def` says that `IrreducibleSpace X` holds if and only if `univ` is irreducible, and `IrreducibleSpace.isIrreducible_univ` gives the set form.

<?decl IrreducibleSpace?>
:::

A point $x$ is *closed* if $\{x\}$ is closed. Let $C(X)$ be the set of closed points.

**Definition (Jacobson space).** A space $X$ is a *Jacobson space* if for each closed set $Z$, the closed points of $Z$ are dense in $Z$: $\overline{Z \cap C(X)} = Z$.

The definition comes from commutative algebra. For a Jacobson ring, such as a field or a polynomial ring over a field, the closed points of the spectrum are the maximal ideals, and they are dense in each closed set. In a $T_1$ space each point is closed, so each $T_1$ space is a Jacobson space. The definition is interesting only for spaces with points that are not closed.

::: mathlib
`JacobsonSpace` · `Mathlib.Topology.JacobsonSpace`

The class has the field `JacobsonSpace.closure_inter_closedPoints`, with the set of closed points `closedPoints X`. The instance `instJacobsonSpaceOfT1Space` covers $T_1$ spaces.

<?decl JacobsonSpace?>
:::

### Theorems and proofs

#### Locally closed sets

A set $s$ is *locally closed* if $s = U \cap Z$ with $U$ open and $Z$ closed. It is *locally closed at* a point $x$ if there are a neighbourhood $U$ of $x$ and a closed set $Z$ with $U \cap s = U \cap Z$. The *coborder* of $s$ is $\mathrm{coborder}(s) = (\overline{s} \setminus s)^c = s \cup (\overline{s})^c$. Section 3 introduces these notions.

**Proposition.** Let $s \subseteq X$ and $x \in X$. The following are equivalent.

1. $s$ is locally closed at $x$.
2. For some neighbourhood $U$ of $x$, the set $U \cap s$ is closed in the subspace $U$.
3. For some neighbourhood $U$ of $x$, $U \cap \overline{s} \subseteq s$.
4. For some neighbourhood $U$ of $x$, $U \cap s = U \cap \overline{s}$.
5. Some closed set $Z$ agrees with $s$ on a neighbourhood of $x$.
6. The sets $s$ and $\overline{s}$ agree on a neighbourhood of $x$.
7. On a neighbourhood of $x$, each point of $\overline{s}$ is in $s$.
8. The set $s$ is a neighbourhood of $x$ in the subspace $\overline{s}$.
9. The coborder of $s$ is a neighbourhood of $x$.

*Proof.* Conditions 1 and 2 are equivalent by the definition of the subspace topology: the closed sets of $U$ are the sets $U \cap Z$ with $Z$ closed. Conditions 5, 6 and 7 are 1, 4 and 3 written with the words "on a neighbourhood of $x$", and condition 8 is condition 3 in the subspace $\overline{s}$. For $1 \Rightarrow 3$, let $U \cap s = U \cap Z$ and let $V \subseteq U$ be an open neighbourhood of $x$. Since $V$ is open, $V \cap \overline{s} \subseteq \overline{V \cap s} \subseteq Z$, so $V \cap \overline{s} \subseteq V \cap Z \subseteq U \cap s \subseteq s$. For $3 \Rightarrow 4$, use $s \subseteq \overline{s}$. For $4 \Rightarrow 1$, take $Z = \overline{s}$. Finally, $U \cap \overline{s} \subseteq s$ says exactly that $U$ does not meet $\overline{s} \setminus s$, that is $U \subseteq \mathrm{coborder}(s)$. So 3 and 9 are equivalent. $\square$

::: mathlib
`isLocallyClosedAt_tfae` · `Mathlib.Topology.LocallyClosed`

The nine conditions are a `List.TFAE` in the order above. Condition 2 uses the preimage of $s$ in the subtype of $U$, and conditions 5 to 7 use `=ᶠ[𝓝 x]` and `≤ᶠ[𝓝 x]`. Single equivalences have names such as `isLocallyClosedAt_iff_exists_inter_closure_subset`.

<?decl isLocallyClosedAt_tfae?>
:::

**Proposition.** Let $s \subseteq X$. The following are equivalent.

1. $s$ is locally closed.
2. $s$ is locally closed at each point of $s$.
3. $s$ is locally closed at each point of $\mathrm{coborder}(s)$.
4. $\mathrm{coborder}(s)$ is open.
5. $s = U \cap \overline{s}$ for some open set $U$.
6. $s$ is open in the subspace $\overline{s}$.

*Proof.* For $1 \Rightarrow 2$, if $s = U \cap Z$ with $U$ open, then $U$ is a neighbourhood of each point of $s$ and $U \cap s = U \cap Z$. For $2 \Rightarrow 3$, let $x \in \mathrm{coborder}(s)$. If $x \in s$, use 2. Otherwise $x \notin \overline{s}$, and the open set $U = (\overline{s})^c$ satisfies $U \cap s = \emptyset = U \cap \emptyset$. For $3 \Rightarrow 4$, the last proposition (condition 9) makes $\mathrm{coborder}(s)$ a neighbourhood of each of its points, so it is open. For $4 \Rightarrow 5$, take $U = \mathrm{coborder}(s)$: then $U \cap \overline{s} = (s \cup (\overline{s})^c) \cap \overline{s} = s$. Conditions 5 and 6 are equivalent by the definition of the subspace topology, and $5 \Rightarrow 1$ is clear. $\square$

::: mathlib
`isLocallyClosed_tfae` · `Mathlib.Topology.LocallyClosed`

The six conditions as a `List.TFAE`. The equivalence of 1 and 4 is also `isLocallyClosed_iff_isOpen_coborder`, which Section 3 proves directly.

<?decl isLocallyClosed_tfae?>
:::

#### Jacobson spaces

**Proposition.** A space $X$ is a Jacobson space if and only if each nonempty locally closed subset of $X$ contains a closed point.

*Proof.* Let $X$ be Jacobson and let $s$ be nonempty and locally closed. By the last proposition, $s = U \cap \overline{s}$ with $U$ open. The open set $U$ meets $\overline{s}$, and $\overline{s}$ is the closure of $\overline{s} \cap C(X)$. So $U$ meets $\overline{s} \cap C(X)$, at a closed point of $U \cap \overline{s} = s$. Conversely, let $Z$ be closed, and suppose that some $x \in Z$ is not in $\overline{Z \cap C(X)}$. The set $s = Z \setminus \overline{Z \cap C(X)}$ is the intersection of the closed set $Z$ and an open set, so it is locally closed, and it contains $x$. By hypothesis it contains a closed point $c$. Then $c \in Z \cap C(X)$, and $c \notin \overline{Z \cap C(X)}$, a contradiction. So $Z \subseteq \overline{Z \cap C(X)} \subseteq Z$. $\square$

::: mathlib
`jacobsonSpace_iff_locallyClosed` · `Mathlib.Topology.JacobsonSpace`

The condition is `(Z ∩ closedPoints X).Nonempty` for each nonempty `Z` with `IsLocallyClosed Z`.

<?decl jacobsonSpace_iff_locallyClosed?>
:::

**Corollary.** A Jacobson space with finitely many closed points is finite and discrete.

*Proof.* Let $F = C(X)$ be finite. The set $X$ is closed, so $X = \overline{X \cap F} = \overline{F}$. A finite union of closed points is closed, so $\overline{F} = F$. Thus $X = F$: the space is finite and each point is closed. In a finite space in which each point is closed, each subset is a finite union of points, so each subset is closed, and the topology is discrete. $\square$

::: mathlib
`JacobsonSpace.discreteTopology` · `Mathlib.Topology.JacobsonSpace`

The hypothesis is `(closedPoints X).Finite`, and the conclusion is the class `DiscreteTopology X`.

<?decl JacobsonSpace.discreteTopology?>
:::

#### The Krull dimension of a subspace

The *Krull dimension* of $X$ is the supremum of the lengths $n$ of the chains $Z_0 \subsetneq Z_1 \subsetneq \dots \subsetneq Z_n$ of irreducible closed subsets of $X$. Section 3 describes the library.

**Proposition.** For each subset $Y$ of $X$, with the subspace topology, $\dim Y \le \dim X$.

*Proof.* Let $Z$ be an irreducible closed subset of $Y$, and let $\overline{Z}$ be its closure in $X$. Then $\overline{Z}$ is closed in $X$, and it is irreducible by properties 2 and 3 of the definition, applied to the inclusion $Y \to X$. Since $Z$ is closed in $Y$, $\overline{Z} \cap Y = Z$. So $Z \subsetneq Z'$ implies $\overline{Z} \subsetneq \overline{Z'}$: the inclusion is clear, and equality would give $Z = Z'$ after intersection with $Y$. Thus each chain of length $n$ in $Y$ gives a chain of length $n$ in $X$. $\square$

::: mathlib
`topologicalKrullDim_subspace_le` · `Mathlib.Topology.KrullDimension`

The dimension `topologicalKrullDim` takes values in `WithBot ℕ∞`. The general form for an inducing map is `Topology.IsInducing.topologicalKrullDim_le`.

<?decl topologicalKrullDim_subspace_le?>
:::

### Examples

**Example (The cofinite topology).** Let $X$ be an infinite set with the cofinite topology. Two nonempty open sets have finite complements, so their intersection has a finite complement and is nonempty. So $X$ is an irreducible space. The same argument shows that each infinite subset $s$ is irreducible: if $U$ and $V$ meet $s$, then $s \cap U \cap V$ is $s$ minus a finite set, and it is nonempty. A finite subset with two points is not irreducible: it is the union of two proper closed subsets, its points. The space is $T_1$, so it is a Jacobson space, and its closed points are all its points.

**Example (Two lines in the plane).** Let $k$ be an infinite field and give $k^2$ the Zariski topology, whose closed sets are the common zero sets of families of polynomials. The set $V(xy) = \{(a, b) : ab = 0\}$ is the union of the axes $V(x)$ and $V(y)$. Both axes are closed, and neither contains $V(xy)$. So $V(xy)$ is not irreducible. Each axis is a copy of the line $k$ with the cofinite topology, since a nonzero polynomial in one variable has finitely many zeros. So each axis is irreducible by the last example, and the axes are the irreducible components of $V(xy)$. They meet at the origin, unlike connected components.

**Example (The Sierpiński space).** Let $X = \{0, 1\}$ with the open sets $\emptyset$, $\{1\}$ and $X$. The two nonempty open sets meet at $1$, so $X$ is irreducible. The point $0$ is closed and the point $1$ is not, since $\overline{\{1\}} = X$. So $C(X) = \{0\}$, and $\overline{X \cap C(X)} = \{0\} \neq X$: the space is not Jacobson. The criterion by locally closed sets gives the same answer: $\{1\}$ is open, so it is locally closed, and it contains no closed point. The irreducible closed sets are $\{0\}$ and $X$, so the longest chain is $\{0\} \subsetneq X$, and $X$ has Krull dimension $1$. The subspace $\{1\}$ has dimension $0 \le 1$, as the proposition on subspaces says.

**Example (A locally closed set that is neither open nor closed).** In $\mathbb{R}$, the set $s = [0, 1)$ is the intersection of the open set $(-1, 1)$ and the closed set $[0, 2]$, so it is locally closed. Its closure is $[0, 1]$, and $\mathrm{coborder}(s) = \mathbb{R} \setminus \{1\}$, which is open. The set $\mathbb{Q}$ is not locally closed: its closure is $\mathbb{R}$, and its coborder is $\mathbb{Q}$, which is not open.

### The library around it

- `IsIrreducible`: a set is irreducible if it is nonempty and each two open sets that meet it meet inside it.
- `IrreducibleSpace`: the class of spaces in which `univ` is irreducible.
- `JacobsonSpace`: the class of spaces in which the closed points are dense in each closed set.
- `isLocallyClosedAt_tfae`: nine equivalent forms of local closedness at a point.
- `isLocallyClosed_tfae`: six equivalent forms of local closedness, among them the openness of the coborder.
- `jacobsonSpace_iff_locallyClosed`: a space is Jacobson if and only if each nonempty locally closed set contains a closed point.
- `JacobsonSpace.discreteTopology`: a Jacobson space with finitely many closed points is discrete.
- `topologicalKrullDim_subspace_le`: a subspace has Krull dimension at most that of the space.

Section 3 lists the rest of the library: irreducible components, the closed forms of irreducibility, the stability of the Jacobson property under open and closed embeddings, and the small inductive dimension.

### Exercises

1. (A) Show that a subset $s$ is irreducible if and only if $\overline{s}$ is irreducible.
2. (A) Show that each nonempty open subset of an irreducible space is irreducible and dense.
3. (B) Show that a set $s$ is irreducible if and only if it is nonempty and each nonempty relatively open subset of $s$ is dense in $s$.
4. (B) Show that the union of an irreducible set $s$ and a point of $\overline{s}$ is irreducible. Deduce that each irreducible set is in a maximal one, with the lemma of Zorn.
5. (B) Let $s$ be locally closed and let $t$ be closed. Show that $s \cap t$ and $s \setminus t$ are locally closed.
6. (B) Show that a finite union of locally closed sets need not be locally closed. Hint: in $\mathbb{R}^2$, try an open disc and one point of its boundary circle.
7. (A) Let $X$ be a Jacobson space and $Z \subseteq X$ closed. Show that the closed points of the subspace $Z$ are the closed points of $X$ in $Z$, and that $Z$ is a Jacobson space.
8. (C) A space is Noetherian if each decreasing sequence of closed sets is eventually constant. Show that a Noetherian Hausdorff space is finite, and deduce that its Krull dimension is at most $0$.

### Notes and history

Irreducible sets come from algebraic geometry, where an affine variety is irreducible when it is not the union of two proper subvarieties. Jacobson spaces take their name from Jacobson rings, the rings in which each prime ideal is an intersection of maximal ideals. The Krull dimension of a space generalises the Krull dimension of a ring: the dimension of the spectrum of a ring is the dimension of the ring.

### Reference

<?reference?>
