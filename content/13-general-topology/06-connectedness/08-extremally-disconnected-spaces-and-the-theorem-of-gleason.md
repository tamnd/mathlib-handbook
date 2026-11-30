---
title: Extremally disconnected spaces and the theorem of Gleason
kind: theory
modules:
  - Mathlib.Topology.ExtremallyDisconnected
explains:
  E3: [ExtremallyDisconnected, CompactT2.ExtremallyDisconnected.projective]
  E2: [CompactT2.Projective, CompactT2.Projective.extremallyDisconnected]
  E1: auto
lower:
  CompactT2.Projective: "the lifting property that the theorem of Gleason, CompactT2.ExtremallyDisconnected.projective, characterises; the section uses it only as the hypothesis of that theorem and of its converse"
  CompactT2.Projective.extremallyDisconnected: "the easy converse of CompactT2.ExtremallyDisconnected.projective, with a proof of a few lines"
families: []
requires: [V04, V13.C01, V13.C02, V13.C04, V13.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Extremally disconnected spaces and the theorem of Gleason

### Overview

A totally disconnected space has no connected subsets with two points. An extremally disconnected space is disconnected in a much stronger sense: the closure of each open set is open. In a connected space the closure of a nonempty open set is then the whole space, so the notion is not visible in analysis on $\mathbb{R}^n$. It appears in two other places. The Stone-Čech compactification $\beta D$ of a discrete space $D$ is extremally disconnected, and the Stone space of a complete Boolean algebra is extremally disconnected.

The main theorem of the section is the theorem of Gleason. In the category of compact Hausdorff spaces, a space $A$ is *projective* if each continuous map from $A$ lifts along each continuous surjection. The theorem says that the projective compact Hausdorff spaces are exactly the extremally disconnected ones. This is the topological analogue of the fact that projective modules are the summands of free modules: the space $\beta D$ plays the role of a free module, and each compact Hausdorff space is a quotient of some $\beta D$.

The section first defines extremally disconnected spaces and proves their first properties. It then defines projectivity, proves the hard direction of the theorem of Gleason with two lemmas, and proves the easy converse. The examples compute the property for discrete spaces, for $\beta \mathbb{N}$, for the real line and for the Cantor set.

### Definitions

**Definition (Extremally disconnected space).** A topological space $X$ is *extremally disconnected* if the closure of each open subset of $X$ is open.

In each space the closure of an open set is closed. So in an extremally disconnected space the closure of an open set is clopen. The definition says that the space has many clopen sets: each open set has a clopen hull. The first properties are these.

1. $X$ is extremally disconnected if and only if each two disjoint open sets have disjoint closures. Let $X$ be extremally disconnected and let $U, V$ be open and disjoint. Then $V \cap \overline{U} = \emptyset$, since $V$ is open and misses $U$. The set $\overline{U}$ is open, and it misses $V$, so it misses $\overline{V}$. Conversely, let $U$ be open and let $V = X \setminus \overline{U}$. Then $U$ and $V$ are disjoint and open, so $\overline{U} \cap \overline{V} = \emptyset$. Since $\overline{U} \cup V = X$, the set $\overline{U}$ is the complement of $\overline{V}$, which is open.
2. A Hausdorff extremally disconnected space is totally separated. For $x \neq y$, choose disjoint open neighbourhoods $U \ni x$ and $V \ni y$. The set $\overline{U}$ is clopen, contains $x$, and misses $V$, so it does not contain $y$. So a clopen set separates $x$ and $y$.
3. A discrete space is extremally disconnected, since each set is open. A preirreducible space is extremally disconnected, since the closure of a nonempty open set is the whole space.
4. A homeomorphism carries the property from one space to the other, since it maps open sets to open sets and closures to closures.

::: mathlib
`ExtremallyDisconnected` · `Mathlib.Topology.ExtremallyDisconnected`

A class with the one field `ExtremallyDisconnected.open_closure`. Property 1 is `ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen` in one direction. Property 2 is the instance `instTotallySeparatedSpaceOfExtremallyDisconnectedOfT2Space`, the second half of property 3 is `instExtremallyDisconnectedOfPreirreducibleSpace`, and property 4 is `extremallyDisconnected_of_homeo`.

<?decl ExtremallyDisconnected?>
:::

**Definition (Projective compact Hausdorff space).** A compact Hausdorff space $A$ is *projective* if for all compact Hausdorff spaces $Y$ and $Z$, each continuous surjection $g : Y \to Z$ and each continuous map $f : A \to Z$, there is a continuous map $h : A \to Y$ with $g \circ h = f$.

The definition is the lifting property of projective objects in the category of compact Hausdorff spaces. A finite discrete space is projective: lift each point by a choice of preimage. The theorem of Gleason identifies all projective spaces.

::: mathlib
`CompactT2.Projective` · `Mathlib.Topology.ExtremallyDisconnected`

A predicate on a topological space $X$ with no hypothesis of compactness. The spaces $Y$ and $Z$ range over one universe, the universe of $X$. The space $\beta D$ of a discrete space is projective by `StoneCech.projective`.

<?decl CompactT2.Projective?>
:::

### Theorems and proofs

#### The theorem of Gleason

The proof of the hard direction has an idea that is easy to state. Given $f : A \to Z$ and $g : Y \to Z$, form the space $D$ of pairs $(a, y)$ with $f(a) = g(y)$. The projection $D \to A$ is onto, and a lift of $f$ is a continuous section of this projection. A section need not exist on $D$, but $D$ contains a smallest closed piece $E$ that still maps onto $A$. Over an extremally disconnected space, this smallest piece maps homeomorphically onto $A$, and the inverse map is the section. Lemma 1 finds $E$ and Lemma 2 proves that the map is a homeomorphism.

**Lemma 1.** Let $D$ be a compact space, let $A$ be a $T_1$ space, and let $\pi : D \to A$ be a continuous surjection. Then there is a closed set $E \subseteq D$ with $\pi(E) = A$ such that no closed proper subset $E' \subsetneq E$ has $\pi(E') = A$.

*Proof.* Let $\mathcal{F}$ be the family of closed sets $E \subseteq D$ with $\pi(E) = A$. It contains $D$. Order it by reverse inclusion. Let $(E_i)$ be a nonempty chain in $\mathcal{F}$ and let $E = \bigcap_i E_i$. The set $E$ is closed. Let $a \in A$. The point $a$ is closed, since $A$ is $T_1$, so each set $E_i \cap \pi^{-1}(a)$ is closed. Each one is nonempty, since $\pi(E_i) = A$. They form a chain, so each finite intersection of them is the smallest one, and it is nonempty. Since $D$ is compact, the intersection of all of them is nonempty. A point of this intersection lies in $E$ and maps to $a$. So $\pi(E) = A$ and $E \in \mathcal{F}$. By the lemma of Zorn, $\mathcal{F}$ has a minimal element for inclusion, and it is the set $E$ of the lemma. $\square$

**Lemma 2.** Let $E$ be a compact Hausdorff space, let $A$ be an extremally disconnected Hausdorff space, and let $\rho : E \to A$ be a continuous surjection such that no closed proper subset of $E$ maps onto $A$. Then $\rho$ is a homeomorphism.

*Proof.* For an open set $W \subseteq E$, let $W^{*} = A \setminus \rho(E \setminus W)$.

Step 1: if $W$ is open and nonempty, then $W^{*}$ is open, nonempty, and contained in $\rho(W)$. The set $E \setminus W$ is closed in a compact space, so it is compact. Its image is compact in the Hausdorff space $A$, so it is closed, and $W^{*}$ is open. The set $E \setminus W$ is a closed proper subset of $E$, so its image is not $A$, and $W^{*} \neq \emptyset$. If $a \in W^{*}$, write $a = \rho(e)$; then $e \notin E \setminus W$, so $e \in W$ and $a \in \rho(W)$.

Step 2: if $W$ is open, then $\rho(W) \subseteq \overline{W^{*}}$. Let $e \in W$ and let $N$ be an open neighbourhood of $\rho(e)$. The set $W' = W \cap \rho^{-1}(N)$ is open and contains $e$. By Step 1, $W'^{*}$ is nonempty and contained in $\rho(W') \subseteq N$. Since $E \setminus W \subseteq E \setminus W'$, the set $W'^{*}$ is contained in $W^{*}$. So $N$ meets $W^{*}$, and $\rho(e) \in \overline{W^{*}}$.

Step 3: $\rho$ is injective. Let $e_1 \neq e_2$ in $E$. Since $E$ is Hausdorff, there are disjoint open sets $W_1 \ni e_1$ and $W_2 \ni e_2$. The sets $W_1^{*}$ and $W_2^{*}$ are disjoint: if $a$ lies in both, then no point of $E \setminus W_1$ and no point of $E \setminus W_2$ maps to $a$, so each point of $\rho^{-1}(a)$ lies in $W_1 \cap W_2 = \emptyset$, which contradicts the surjectivity of $\rho$. The sets $W_1^{*}$ and $W_2^{*}$ are open, so by property 1 of extremally disconnected spaces, their closures are disjoint. By Step 2, $\rho(e_1) \in \overline{W_1^{*}}$ and $\rho(e_2) \in \overline{W_2^{*}}$. So $\rho(e_1) \neq \rho(e_2)$.

Step 4: a continuous bijection from a compact space to a Hausdorff space is a homeomorphism, by the theorem of Chapter 5, Section 1, that such a map is closed. $\square$

**Theorem (Gleason).** Let $A$ be a compact Hausdorff space that is extremally disconnected. Then $A$ is projective: for compact Hausdorff spaces $Y$ and $Z$, a continuous surjection $g : Y \to Z$ and a continuous map $f : A \to Z$, there is a continuous $h : A \to Y$ with $g \circ h = f$.

*Proof.* Let $D = \{(a, y) \in A \times Y : f(a) = g(y)\}$. The map $(a, y) \mapsto (f(a), g(y))$ is continuous, and the diagonal of $Z$ is closed since $Z$ is Hausdorff. So $D$ is closed in the compact Hausdorff space $A \times Y$, and $D$ is compact Hausdorff. Let $\pi : D \to A$ be the first projection. It is continuous. It is surjective: for $a \in A$, choose $y$ with $g(y) = f(a)$, which exists since $g$ is surjective; then $(a, y) \in D$.

The space $A$ is Hausdorff, so it is $T_1$. Lemma 1 gives a closed set $E \subseteq D$ with $\pi(E) = A$ that is minimal for this property. The set $E$ is closed in a compact Hausdorff space, so it is compact Hausdorff. Let $\rho = \pi|_E$. A closed proper subset of $E$ is closed in $D$, so by minimality it does not map onto $A$. Lemma 2 shows that $\rho : E \to A$ is a homeomorphism. Let $h = q \circ \rho^{-1}$, where $q : E \to Y$ is the second projection. Then $h$ is continuous. For $a \in A$, let $\rho^{-1}(a) = (a, y)$. Since $(a, y) \in D$, $g(h(a)) = g(y) = f(a)$. So $g \circ h = f$. $\square$

Each hypothesis has a role. Compactness of $D$ gives the minimal set $E$. The Hausdorff property of $A$ makes the images $\rho(E \setminus W)$ closed. Extremal disconnectedness is used once, in Step 3, to separate the closures of $W_1^{*}$ and $W_2^{*}$.

::: mathlib
`CompactT2.ExtremallyDisconnected.projective` · `Mathlib.Topology.ExtremallyDisconnected`

The classes `ExtremallyDisconnected A`, `CompactSpace A` and `T2Space A` give `CompactT2.Projective A`. Lemma 1 is `exists_compact_surjective_zorn_subset`, and Lemma 2 is the construction `ExtremallyDisconnected.homeoCompactToT2`. The two directions together are `CompactT2.projective_iff_extremallyDisconnected`, which Section 4 describes.

<?decl CompactT2.ExtremallyDisconnected.projective?>
:::

#### The converse

**Proposition.** A projective compact Hausdorff space is extremally disconnected.

*Proof.* Let $X$ be projective and let $U \subseteq X$ be open. In $X \times \{0, 1\}$, let $Z_1 = (X \setminus U) \times \{1\}$ and $Z_0 = \overline{U} \times \{0\}$, and let $P = Z_0 \cup Z_1$. The sets $Z_0$ and $Z_1$ are closed and disjoint, so $P$ is compact Hausdorff. The first projection $p : P \to X$ is a continuous surjection: a point of $U$ comes from $Z_0$ and a point outside $U$ from $Z_1$. Projectivity applied to the identity of $X$ gives a continuous $\varphi : X \to P$ with $p \circ \varphi = \mathrm{id}$. The set $\varphi^{-1}(Z_0)$ is closed and contains $U$, since a point of $U$ is not in $X \setminus U$. So it contains $\overline{U}$. Conversely, $\varphi(x) \in Z_0$ implies $x = p(\varphi(x)) \in \overline{U}$. So $\overline{U} = \varphi^{-1}(Z_0)$, and its complement $\varphi^{-1}(Z_1)$ is closed. So $\overline{U}$ is open. $\square$

::: mathlib
`CompactT2.Projective.extremallyDisconnected` · `Mathlib.Topology.ExtremallyDisconnected`

The proof in Mathlib uses $X \times$ `Bool` in place of $X \times \{0, 1\}$, with the same two closed pieces.

<?decl CompactT2.Projective.extremallyDisconnected?>
:::

### Examples

**Example (Discrete spaces).** Each discrete space is extremally disconnected, since each subset is open. A finite discrete space is compact Hausdorff, so it is projective by the theorem of Gleason. The direct proof is easier: given $f : A \to Z$ and a surjection $g : Y \to Z$, choose for each $a$ a point $h(a)$ with $g(h(a)) = f(a)$; each map on a discrete space is continuous.

**Example (The space $\beta \mathbb{N}$).** Let $\beta \mathbb{N}$ be the Stone-Čech compactification of the discrete space $\mathbb{N}$, from Chapter 5, Section 8. It is extremally disconnected. Let $U \subseteq \beta \mathbb{N}$ be open and let $S = U \cap \mathbb{N}$. Since $\mathbb{N}$ is dense and $U$ is open, $\overline{U} = \overline{S}$. The indicator function $\chi_S : \mathbb{N} \to \{0, 1\}$ is continuous, and $\{0, 1\}$ is compact Hausdorff, so it extends to a continuous $\hat\chi : \beta \mathbb{N} \to \{0, 1\}$. The set $\hat\chi^{-1}(1)$ is clopen, contains $S$, and misses $\mathbb{N} \setminus S$. So it contains $\overline{S}$, and its complement contains $\overline{\mathbb{N} \setminus S}$. Since $\overline{S} \cup \overline{\mathbb{N} \setminus S} = \beta \mathbb{N}$, the two inclusions are equalities. So $\overline{U} = \overline{S} = \hat\chi^{-1}(1)$ is open. By the theorem of Gleason, $\beta \mathbb{N}$ is projective.

**Counterexample (The real line).** In $\mathbb{R}$ the closure of $(0, 1)$ is $[0, 1]$, which is not open. More generally, a connected space with two points is not extremally disconnected unless each nonempty open set is dense, because a clopen set of a connected space is empty or the whole space. The interval $[0, 1]$ is compact Hausdorff and not projective: the surjection from the disjoint union $[0, 1/2] \sqcup [1/2, 1]$ onto $[0, 1]$ admits no continuous section, since the image of the connected space $[0, 1]$ under a section would be connected and would meet both pieces.

**Counterexample (The Cantor set).** The Cantor set $C$ is totally separated, but it is not extremally disconnected. For $n \ge 1$ let $C_n = C \cap [2 \cdot 3^{-n-1}, 3^{-n}]$. Each $C_n$ is clopen in $C$, and the sets $C_n$ accumulate only at $0$. Let $U = \bigcup_{n \text{ odd}} C_n$. Then $U$ is open and $\overline{U} = U \cup \{0\}$. Each neighbourhood of $0$ in $C$ contains $C_n$ for all large $n$, also for even $n$, and $C_n$ misses $\overline{U}$ for even $n$. So $\overline{U}$ is not open. By the converse proposition, $C$ is not projective, although each compact metric space is a continuous image of $C$.

### The library around it

- `ExtremallyDisconnected`: the class of spaces in which the closure of each open set is open.
- `CompactT2.Projective`: the lifting property along continuous surjections of compact Hausdorff spaces.
- `CompactT2.ExtremallyDisconnected.projective`: an extremally disconnected compact Hausdorff space is projective.
- `CompactT2.Projective.extremallyDisconnected`: a projective compact Hausdorff space is extremally disconnected.

The theorem `StoneCech.projective` proves directly that $\beta D$ is projective for a discrete $D$: lift on $D$ by a choice of preimages and extend by the universal property. In the library of categories, the category `Stonean` of extremally disconnected compact Hausdorff spaces is a full subcategory of `CompHaus`, and the theorem of Gleason makes its objects the projective objects.

### Exercises

1. (A) Show that an open subspace of an extremally disconnected space is extremally disconnected.
2. (A) Show that an infinite set with the cofinite topology is extremally disconnected.
3. (B) Let $X$ be extremally disconnected and Hausdorff. Show that a sequence of distinct points $x_1, x_2, \dots$ cannot converge. Hint: find disjoint open sets $U \ni x_{2k}$ and $V \ni x_{2k+1}$ for all $k$, after passing to a subsequence.
4. (B) Show that a retract of a projective compact Hausdorff space is projective.
5. (B) Show that each compact Hausdorff space $X$ is the image of a continuous surjection from $\beta X_{d}$, where $X_d$ is the set $X$ with the discrete topology.
6. (C) Show that a compact Hausdorff space is projective if and only if it is a retract of $\beta D$ for some discrete space $D$.

### Notes and history

The theorem is due to Gleason, and the minimal set $E$ of the proof is the projective cover, also called the Gleason cover, of $A$. Extremally disconnected compact Hausdorff spaces are also called Stonean spaces. By Stone duality they correspond to complete Boolean algebras. In condensed mathematics they are the building blocks: each compact Hausdorff space is a quotient of an extremally disconnected one.

### Reference

<?reference?>
