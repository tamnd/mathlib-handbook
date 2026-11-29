---
title: Closed and closable operators
kind: theory
modules:
  - Mathlib.Topology.Algebra.Module.LinearPMap
explains:
  E3: [LinearPMap.IsClosed, LinearPMap.isClosable_iff_exists_closed_extension]
  E2: [LinearPMap.IsClosable.existsUnique, LinearPMap.HasCore, LinearPMap.closureHasCore]
  E1: auto
lower:
  LinearPMap.IsClosable.existsUnique: "a technical step of the definition LinearPMap.closure: a submodule is the graph of at most one partial map"
  LinearPMap.HasCore: "a definition built on LinearPMap.closure that names the subspaces from which the closure recovers the operator"
  LinearPMap.closureHasCore: "the first example of LinearPMap.HasCore, a direct consequence of LinearPMap.le_closure"
families: []
requires: [V07, V13.C01, V13.C04, V14.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Closed and closable operators

### Overview

Many linear maps of analysis are defined only on a subspace. The derivative $u \mapsto u'$ is defined on the differentiable functions, not on all continuous functions, and it is not continuous for the supremum norm. Such a map is a partial linear map, or an unbounded operator. Continuity is too strong a condition for these maps. The weaker condition that replaces it is that the graph is closed.

This section defines closed and closable partial maps, and proves the main criterion: a partial map is closable if and only if it has a closed extension. It then defines the closure, the smallest closed extension, and the cores of an operator. Section 5 of this chapter lists the library around partial maps. Volume 7, Chapter 1, Section 10 gives the algebra of partial maps and their graphs.

### Definitions

Throughout, $R$ is a commutative ring with a topology, and $E$ and $F$ are $R$-modules with topologies in which the addition and the scalar multiplication are continuous. A partial linear map $f$ from $E$ to $F$ is a linear map from a submodule $D(f) \subseteq E$, its domain, to $F$. Its graph is the submodule

$$\Gamma(f) = \{(x, f(x)) : x \in D(f)\} \subseteq E \times F.$$

For partial maps $f$ and $g$, $f \le g$ means that $g$ extends $f$: $D(f) \subseteq D(g)$ and $g(x) = f(x)$ for $x \in D(f)$. This holds if and only if $\Gamma(f) \subseteq \Gamma(g)$.

**Definition (Closed operator).** A partial linear map $f$ from $E$ to $F$ is closed if its graph $\Gamma(f)$ is a closed subset of $E \times F$.

::: mathlib
`LinearPMap.IsClosed` · `Mathlib.Topology.Algebra.Module.LinearPMap`

A predicate on `f : E →ₗ.[R] F`: the set `f.graph` is closed in `E × F`. The definition needs only the topologies of `E` and `F`, with no hypothesis on the algebra. Most lemmas about it add `ContinuousAdd` and `ContinuousSMul` as instance arguments.

<?decl LinearPMap.IsClosed?>
:::

The definition replaces continuity. In the language of sequences, $f$ is closed if $x_n \in D(f)$, $x_n \to x$ and $f(x_n) \to y$ imply that $x \in D(f)$ and $f(x) = y$. A continuous map asks that $f(x_n)$ converges whenever $x_n$ converges. A closed map asks less: it asks only that the two limits fit together when both exist.

The first properties are these. A continuous linear map $E \to F$, defined on all of $E$, is closed when $F$ is Hausdorff (Example 1 below). If $f$ is closed and injective, then its inverse $f^{-1}$, a partial linear map from $F$ to $E$, is closed, because $\Gamma(f^{-1})$ is the image of $\Gamma(f)$ under the homeomorphism $(x, y) \mapsto (y, x)$. If $f$ is closed, its kernel is closed in $E$: the kernel is the preimage of the closed set $\Gamma(f)$ under the continuous map $x \mapsto (x, 0)$.

**Definition (Closable operator and closure).** A partial linear map $f$ is closable if the closure $\overline{\Gamma(f)}$ of its graph is the graph of a partial linear map. This map is the closure $\overline{f}$ of $f$. If $f$ is not closable, the closure $\overline{f}$ is defined to be $f$.

The closure of the graph is a submodule of $E \times F$, by the proposition on closures of submodules of Section 2. The question is only whether it is a graph, that is, whether each $x$ has at most one partner $y$.

**Definition (Core).** Let $f$ be a partial linear map and $S \subseteq D(f)$ a submodule. Then $S$ is a core of $f$ if the closure of the restriction $f|_S$ is $f$.

A core is a smaller domain from which the closure recovers $f$. Proofs about a closed operator often check a property on a core, such as the polynomials or the smooth functions with compact support, and then pass to the closure.

::: mathlib
`LinearPMap.HasCore` · `Mathlib.Topology.Algebra.Module.LinearPMap`

A structure with two fields for `S : Submodule R E`: `le_domain : S ≤ f.domain` and `closure_eq : (f.domRestrict S).closure = f`. The second field uses `LinearPMap.closure`, which is `f` itself when `f` is not closable. So a map that is not closed has a core only when it is not closable, and then its only core is its domain.

<?decl LinearPMap.HasCore?>
:::

### Theorems and proofs

The proofs use one fact of linear algebra.

**Lemma (Graphs).** A submodule $G \subseteq E \times F$ is the graph of a partial linear map if and only if $(0, y) \in G$ implies $y = 0$. Two partial linear maps with the same graph are equal.

*Proof.* A graph contains $(0, y)$ only for $y = f(0) = 0$. Conversely, suppose the condition holds. If $(x, y)$ and $(x, y')$ are in $G$, then $(0, y - y') \in G$, so $y = y'$. Let $D$ be the first projection of $G$, a submodule of $E$, and let $f(x)$ be the unique $y$ with $(x, y) \in G$. Then $f$ is linear on $D$ because $G$ is a submodule, and $\Gamma(f) = G$. For the last claim, the domain of $f$ is the first projection of $\Gamma(f)$, and $f(x)$ is the unique $y$ with $(x, y) \in \Gamma(f)$. So the graph determines $f$. $\square$

**Proposition.** If $f$ is closable, there is exactly one partial linear map $f'$ with $\Gamma(f') = \overline{\Gamma(f)}$.

*Proof.* Existence is the definition. Uniqueness is the last claim of the lemma on graphs. $\square$

The proposition makes the closure $\overline{f}$ well defined. Mathlib states it as `LinearPMap.IsClosable.existsUnique`.

**Theorem (Closable operators).** A partial linear map $f$ is closable if and only if it has a closed extension, that is, a closed partial linear map $g$ with $f \le g$. In that case $\overline{f}$ is closed, $f \le \overline{f}$, and $\overline{f} \le g$ for each closed extension $g$ of $f$.

::: mathlib
`LinearPMap.isClosable_iff_exists_closed_extension` · `Mathlib.Topology.Algebra.Module.LinearPMap`

The statement `f.IsClosable ↔ ∃ g : E →ₗ.[R] F, g.IsClosed ∧ f ≤ g`, over a commutative ring with `ContinuousAdd` and `ContinuousSMul` on both modules. The forward direction uses `LinearPMap.IsClosable.closure_isClosed` and `LinearPMap.le_closure`, and the converse uses `LinearPMap.IsClosed.isClosable` and `LinearPMap.IsClosable.leIsClosable`.

<?decl LinearPMap.isClosable_iff_exists_closed_extension?>
:::

*Proof.* Suppose first that $f$ is closable. Then $\Gamma(\overline{f}) = \overline{\Gamma(f)}$ is the closure of a set, so it is closed, and $\overline{f}$ is closed. Also $\Gamma(f) \subseteq \overline{\Gamma(f)} = \Gamma(\overline{f})$, so $f \le \overline{f}$. So $\overline{f}$ is a closed extension of $f$.

Conversely, let $g$ be closed with $f \le g$. Then $\Gamma(f) \subseteq \Gamma(g)$, and $\Gamma(g)$ is closed, so $\overline{\Gamma(f)} \subseteq \Gamma(g)$. The set $\overline{\Gamma(f)}$ is a submodule of $E \times F$ (Section 2). Let $(0, y) \in \overline{\Gamma(f)}$. Then $(0, y) \in \Gamma(g)$, so $y = g(0) = 0$. By the lemma on graphs, $\overline{\Gamma(f)}$ is the graph of a partial linear map, and $f$ is closable. The same inclusion $\Gamma(\overline{f}) = \overline{\Gamma(f)} \subseteq \Gamma(g)$ gives $\overline{f} \le g$. $\square$

So the closure is the smallest closed extension. The theorem also shows that a restriction of a closable map is closable: if $h \le f$ and $f \le \overline{f}$, then $\overline{f}$ is a closed extension of $h$.

**Proposition.** Each partial linear map $f$ has its domain $D(f)$ as a core of its closure: the closure of the restriction of $\overline{f}$ to $D(f)$ is $\overline{f}$.

*Proof.* By the theorem, $f \le \overline{f}$ when $f$ is closable, and $\overline{f} = f$ otherwise. In both cases $D(f) \subseteq D(\overline{f})$, and $\overline{f}$ agrees with $f$ on $D(f)$. So the restriction of $\overline{f}$ to $D(f)$ is $f$, and its closure is $\overline{f}$. $\square$

The proposition needs no hypothesis of closability, because of the convention $\overline{f} = f$. Mathlib states it as `LinearPMap.closureHasCore`.

### Examples

**Example (Continuous maps).** Let $f : E \to F$ be a continuous linear map defined on all of $E$, with $F$ Hausdorff. The map $(x, y) \mapsto y - f(x)$ from $E \times F$ to $F$ is continuous, and $\Gamma(f)$ is the preimage of the closed set $\{0\}$. So $f$ is closed. For example, each linear map $\mathbb{R}^n \to \mathbb{R}^m$ is continuous (Section 2) and so closed.

**Example (The derivative).** Let $E = F = C[0,1]$ with the norm $\|u\|_\infty = \sup |u|$. Let $D$ have the domain $C^1[0,1]$ of continuously differentiable functions, with $D(u) = u'$. Let $u_n \to u$ and $u_n' \to v$ uniformly. Then $u_n(x) = u_n(0) + \int_0^x u_n'$, and in the limit $u(x) = u(0) + \int_0^x v$. So $u \in C^1[0,1]$ and $u' = v$, by the fundamental theorem of calculus. So $D$ is closed. It is not continuous: the counterexample on differentiation in Section 2 gives $p_n(x) = x^n/n$ with $p_n \to 0$ and $\|p_n'\|_\infty = 1$.

**Example (A closable map and a core).** Let $P \subseteq C[0,1]$ be the subspace of polynomials, and $D_0 = D|_P$. By the theorem, $D_0$ is closable, with the closed extension $D$, and $\overline{D_0} \le D$. In fact $\overline{D_0} = D$, so $P$ is a core of $D$. Let $u \in C^1[0,1]$. By the theorem of Weierstrass, a standard result of real analysis, there are polynomials $q_n$ with $q_n \to u'$ uniformly. Let $p_n(x) = u(0) + \int_0^x q_n$, a polynomial. Then $|p_n(x) - u(x)| \le \int_0^x |q_n - u'| \le \|q_n - u'\|_\infty$, so $p_n \to u$, and $p_n' = q_n \to u'$. So $(u, u')$ is in the closure of $\Gamma(D_0)$.

**Counterexample (A map that is not closable).** Let $c_{00}$ be the space of real sequences with finitely many nonzero terms, with the norm $\|x\|_\infty = \max |x_n|$. Let $\ell(x) = \sum_n n x_n$, defined on all of $c_{00}$. Let $x_n = e_n / n$. Then $\|x_n\|_\infty = 1/n \to 0$ and $\ell(x_n) = 1$. So $(0, 1) \in \overline{\Gamma(\ell)}$, and by the lemma on graphs $\overline{\Gamma(\ell)}$ is not a graph. So $\ell$ is not closable. By the theorem, $\ell$ has no closed extension, and $\overline{\ell} = \ell$ by the convention.

### The library around it

The module `Mathlib.Topology.Algebra.Module.LinearPMap` follows the book of Weidmann on linear operators in Hilbert spaces. It proves the elementary facts that need no norm.

- `LinearPMap.IsClosable.existsUnique`: for a closable `f`, there is a unique `f'` with `f.graph.topologicalClosure = f'.graph`.
- `LinearPMap.closureHasCore`: the domain `f.domain` is a core of `f.closure`, with no hypothesis on `f`.
- `LinearPMap.IsClosable.graph_closure_eq_closure_graph`: for a closable `f`, the closure of the graph is the graph of `f.closure`.
- `LinearPMap.IsClosable.closure_mono`: if `g` is closable and `f ≤ g`, then `f.closure ≤ g.closure`.
- `LinearPMap.inverse_closed_iff`: for an injective `f`, the inverse is closed if and only if `f` is closed.

The graph of a partial map is `LinearPMap.graph`, and `Submodule.toLinearPMap` turns a submodule of `E × F` back into a partial map. The condition of the lemma on graphs is the hypothesis of `Submodule.toLinearPMap_graph_eq`. The closure of a submodule is `Submodule.topologicalClosure`, from Section 2.

### Exercises

1. (A) Show that a closed injective partial linear map has a closed inverse. Find the lemma of Mathlib.
2. (A) Let $f$ be closed and $c$ a unit of $R$. Show that $cf$ is closed. Give an example where $f$ is closed and $0 \cdot f$ is not closed.
3. (A) Let $F$ be Hausdorff. Show that the zero map with domain a submodule $D \subseteq E$ is closed if and only if $D$ is closed.
4. (B) Show that $f$ is closable if and only if, for each net $x_i \in D(f)$ with $x_i \to 0$ and $f(x_i) \to y$, $y = 0$.
5. (B) Find the closure of the graph of the functional $\ell$ of the counterexample, as a subset of $c_{00} \times \mathbb{R}$.
6. (B) Let $f$ be closed and $S \subseteq D(f)$ a submodule. Show that $S$ is a core of $f$ if and only if $\Gamma(f|_S)$ is dense in $\Gamma(f)$.
7. (B) Show that each partial linear map from $\mathbb{R}^n$ to $\mathbb{R}^m$ is closed.

### Notes and history

Closed and closable operators come from the theory of unbounded operators on Hilbert spaces, which von Neumann developed for quantum mechanics. The derivative and the multiplication by the variable are the main examples. In a Banach space, the closed graph theorem of Banach says that a closed operator defined on the whole space is continuous. Volume 16 proves it and treats unbounded operators on Hilbert spaces. So in a Banach space, a closed operator that is not continuous is always defined on a proper subspace.

### Reference

<?reference?>
