---
title: Topological complements
kind: theory
modules:
  - Mathlib.Topology.Algebra.Module.Complement
  - Mathlib.Topology.Algebra.Module.EmbeddingOfLocal
explains:
  E3: [Submodule.IsTopCompl, Submodule.ClosedComplemented]
  E2: [ContinuousLinearMap.IsIdempotentElem.isTopCompl, Submodule.IsTopCompl.isClosed, Submodule.projectionOntoL, Submodule.quotientEquivOfIsTopCompl, Submodule.ClosedComplemented.complement, ContinuousLinearMap.ofIsTopCompl, ContinuousSMul.topology_eq_of_induced_eq, LinearMap.isInducing_of_restrict_nhds_zero, LinearMap.isEmbedding_of_restrict_nhds_zero]
  E1: auto
lower:
  ContinuousLinearMap.IsIdempotentElem.isTopCompl: "the case of Submodule.IsTopCompl that comes from a continuous idempotent, one half of the link between projections and complements"
  Submodule.IsTopCompl.isClosed: "a first property of Submodule.IsTopCompl: a complement is the kernel of a continuous projection, so it is closed"
  Submodule.projectionOntoL: "the API of Submodule.IsTopCompl: the continuous projection onto p along q, with values in p"
  Submodule.quotientEquivOfIsTopCompl: "the API of Submodule.IsTopCompl: the identification of the quotient by p with the complement q"
  Submodule.ClosedComplemented.complement: "a choice of complement for Submodule.ClosedComplemented, made by the axiom of choice from closedComplemented_iff_exists_isTopCompl"
  ContinuousLinearMap.ofIsTopCompl: "the API of Submodule.IsTopCompl: the map glued from maps on the two complements"
  ContinuousSMul.topology_eq_of_induced_eq: "a lemma on vector space topologies, the main step of LinearMap.isInducing_of_restrict_nhds_zero"
  LinearMap.isInducing_of_restrict_nhds_zero: "a direct consequence of ContinuousSMul.topology_eq_of_induced_eq for the topology induced by a linear map"
  LinearMap.isEmbedding_of_restrict_nhds_zero: "the injective form of LinearMap.isInducing_of_restrict_nhds_zero"
families: []
requires: [V07, V13.C01, V13.C04, V14.C01]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Topological complements

### Overview

In linear algebra each subspace $p$ of a vector space $M$ has a complement: a subspace $q$ with $p \cap q = 0$ and $p + q = M$. Then each $x \in M$ is $x = x_p + x_q$ in one way, and $M$ is the direct sum of $p$ and $q$. In a topological module this is not enough for analysis. The map $p \times q \to M$, $(y, z) \mapsto y + z$, is continuous and bijective, but its inverse $x \mapsto (x_p, x_q)$ can fail to be continuous. A topological complement is a complement for which the inverse is continuous. Then $M$ is the topological direct sum of $p$ and $q$.

This section defines topological complements and complemented submodules. Its main theorem says that the two notions carry the same information: a submodule has a topological complement if and only if there is a continuous linear projection onto it. The supporting results follow from this theorem. A continuous idempotent gives a pair of complements. A complement is closed. The product $p \times q$ and the quotient $M/p$ are copies of $M$ and of $q$. Maps on $p$ and on $q$ glue to a map on $M$.

The last part asks when a continuous linear injection, such as $p \times q \to M$, is an embedding. Over a nontrivially normed field, a linear map that is an embedding near $0$ is an embedding, because one neighbourhood of $0$ fixes the topology of a topological vector space. Section 5 of this chapter lists the rest of the library on complements.

### Definitions

Let $R$ be a ring and let $M$ be a topological module over $R$ whose additive group is commutative. Recall from linear algebra (Volume 7) that two submodules $p$ and $q$ are complements when $p \cap q = 0$ and $p + q = M$. Then each $x \in M$ has one decomposition $x = x_p + x_q$ with $x_p \in p$ and $x_q \in q$. The projection onto $p$ along $q$ is the map $\pi_{p,q} : M \to M$, $x \mapsto x_p$. It is linear and idempotent, its range is $p$, and its kernel is $q$.

**Definition (Topological complements).** Let $p$ and $q$ be submodules of $M$. Then $p$ and $q$ are topological complements if they are complements and the projection $\pi_{p,q}$ onto $p$ along $q$ is continuous.

The condition makes the map $x \mapsto (x_p, x_q)$ continuous, so that $M$ is the topological direct sum of $p$ and $q$. The first properties are these.

1. The submodules $\{0\}$ and $M$ are topological complements, since $\pi_{\{0\},M} = 0$ is continuous.
2. If subtraction on $M$ is continuous, the relation is symmetric: $\pi_{q,p} = \mathrm{id} - \pi_{p,q}$ is continuous when $\pi_{p,q}$ is.
3. If $M$ is a topological additive group, the map $p \times q \to M$, $(y, z) \mapsto y + z$, is a homeomorphism. Its inverse is $x \mapsto (\pi_{p,q}(x), \pi_{q,p}(x))$.

::: mathlib
`Submodule.IsTopCompl` · `Mathlib.Topology.Algebra.Module.Complement`

`Submodule.IsTopCompl p q` is a structure with two fields: `isCompl : IsCompl p q` and the continuity of the linear projection `Submodule.projection p q isCompl`. Mathlib asks for the continuity of the projection, not for a homeomorphism $p \times q \simeq M$, because the projection is a simpler map; `Submodule.IsCompl.isTopCompl_iff` restates the definition. The symmetry is `Submodule.isTopCompl_comm`, which needs `ContinuousSub M`, and the first example is `Submodule.isTopCompl_bot_top`.

<?decl Submodule.IsTopCompl?>
:::

**Definition (Complemented submodule).** A submodule $p$ of $M$ is complemented if there is a continuous linear map $f : M \to p$ with $f(x) = x$ for each $x \in p$.

Such a map is a continuous projection onto $p$. The first properties are these. The submodules $\{0\}$ and $M$ are complemented. A submodule with a topological complement is complemented, and the converse holds by the theorem below. A complemented submodule of a Hausdorff module with continuous subtraction is closed.

::: mathlib
`Submodule.ClosedComplemented` · `Mathlib.Topology.Algebra.Module.Complement`

`Submodule.ClosedComplemented p` is the proposition `∃ f : M →L[R] p, ∀ x : p, f x = x`. The definition does not ask for $p$ to be closed, in spite of the name; `Submodule.ClosedComplemented.isClosed` gives the closedness under `[ContinuousSub M] [T1Space M]`. The cases `Submodule.closedComplemented_bot` and `Submodule.closedComplemented_top` are lemmas.

<?decl Submodule.ClosedComplemented?>
:::

The library gives names to the objects that a pair of topological complements produces. Let $p$ and $q$ be topological complements.

**Definition (Continuous projection onto a complement).** The continuous projection onto $p$ along $q$ with values in $p$ is the map $M \to p$, $x \mapsto x_p$. It is continuous because its composite with the inclusion $p \to M$ is $\pi_{p,q}$, and $p$ has the subspace topology. The form with values in $M$ is $\pi_{p,q}$ itself.

**Definition (Chosen complement).** Let $p$ be complemented. A chosen complement of $p$ is a topological complement of $p$ picked by the axiom of choice. It exists by the theorem below. It names a complement in a proof that needs only some complement.

**Definition (Glued map).** Let $\varphi : p \to F$ and $\psi : q \to F$ be continuous linear maps to a topological module $F$ with continuous addition. The glued map is the map $M \to F$, $x \mapsto \varphi(x_p) + \psi(x_q)$.

**Definition (Quotient equivalence).** The quotient equivalence of $p$ and $q$ is the map $M/p \to q$, $[x] \mapsto x_q$. The proposition below shows that it is a continuous linear isomorphism with a continuous inverse.

### Theorems and proofs

**Theorem (Complemented submodules and complements).** Let $p$ be a submodule of $M$.

1. Let $f : M \to p$ be a continuous linear map with $f(x) = x$ for each $x \in p$. Then $p$ and $\ker f$ are topological complements.
2. Let $q$ be a topological complement of $p$. Then the projection $M \to p$ along $q$ is a continuous linear map that fixes each point of $p$.

So $p$ is complemented if and only if $p$ has a topological complement.

*Proof.* For part 1, let $q = \ker f$, and let $\iota : p \to M$ be the inclusion. Let $x \in M$. Then $x = \iota f(x) + (x - \iota f(x))$. The first term is in $p$. For the second term, $f(x - \iota f(x)) = f(x) - f(\iota f(x)) = f(x) - f(x) = 0$, because $f$ fixes the point $f(x)$ of $p$. So the second term is in $q$, and $p + q = M$. Let $x \in p \cap q$. Then $x = f(x)$ because $x \in p$, and $f(x) = 0$ because $x \in q$, so $x = 0$. Thus $p$ and $q$ are complements. The decomposition of $x$ shows that $\pi_{p,q}(x) = \iota f(x)$. So $\pi_{p,q} = \iota \circ f$ is a composite of continuous maps, and it is continuous.

For part 2, let $g : M \to p$ be the projection along $q$. It is linear. Its composite with $\iota$ is $\pi_{p,q}$, which is continuous. A map into a subspace is continuous if and only if its composite with the inclusion is continuous (Volume 13, Chapter 1). So $g$ is continuous. For $x \in p$, the decomposition is $x = x + 0$, so $g(x) = x$.

The last sentence follows: part 1 gives a topological complement from a projection, and part 2 gives a projection from a topological complement. $\square$

In Mathlib, part 1 is `ContinuousLinearMap.isTopCompl_of_proj`, part 2 is `Submodule.IsTopCompl.closedComplemented`, and the equivalence is `Submodule.closedComplemented_iff_exists_isTopCompl`. The maps of part 2 are `Submodule.projectionOntoL` and, with values in $M$, `Submodule.projectionL`.

**Proposition (Idempotents give complements).** Let $f : M \to M$ be a continuous linear map with $f \circ f = f$. Then the range and the kernel of $f$ are topological complements, and $f$ is the projection onto the range along the kernel.

*Proof.* Let $x \in M$. Then $x = f(x) + (x - f(x))$, and $f(x - f(x)) = f(x) - f(f(x)) = 0$, so the second term is in $\ker f$. If $x = f(y)$ is also in $\ker f$, then $x = f(y) = f(f(y)) = f(x) = 0$. So the range and the kernel are complements. The decomposition shows that the projection onto the range along the kernel is $x \mapsto f(x)$, that is, $f$ itself, which is continuous. $\square$

**Proposition (Complements are closed).** Let $p$ and $q$ be topological complements in $M$, and assume that subtraction on $M$ is continuous and that the points of $q$ are closed. Then $p$ is closed in $M$.

*Proof.* By the symmetry of the relation, the projection $g : M \to q$ onto $q$ along $p$ is continuous, by part 2 of the theorem. Its kernel is $p$. So $p = g^{-1}(\{0\})$ is the preimage of a closed point under a continuous map, and $p$ is closed. $\square$

**Proposition (The product and the quotient).** Let $M$ be a topological additive group, and let $p$ and $q$ be topological complements. Then the map $p \times q \to M$, $(y, z) \mapsto y + z$, is a homeomorphism. The map $q \to M/p$, $z \mapsto [z]$, is a homeomorphism, and its inverse is the quotient equivalence $M/p \to q$.

*Proof.* The first map is continuous because addition is continuous, and its inverse $x \mapsto (x_p, x_q)$ is continuous by part 2 of the theorem, used for $p$ and for $q$. The second map is the composite of the inclusion $q \to M$ and the quotient map, so it is continuous. It is bijective because $q$ meets each coset $x + p$ in the one point $x_q$. The projection $M \to q$ along $p$ is continuous and constant on each coset of $p$, so it induces a continuous map $M/p \to q$ by the universal property of the quotient topology (Chapter 1, Section 3). This map sends $[x]$ to $x_q$, and it is the inverse of $z \mapsto [z]$. $\square$

**Proposition (Gluing maps).** Let $M$ be a topological additive group, let $p$ and $q$ be topological complements, and let $F$ be a topological module with continuous addition. Let $\varphi : p \to F$ and $\psi : q \to F$ be continuous linear maps. Then the glued map $\chi(x) = \varphi(x_p) + \psi(x_q)$ is the one continuous linear map $M \to F$ that is equal to $\varphi$ on $p$ and to $\psi$ on $q$.

*Proof.* The map $\chi$ is the sum of $\varphi \circ g_p$ and $\psi \circ g_q$, where $g_p$ and $g_q$ are the continuous projections onto $p$ and onto $q$. So it is linear and continuous. For $x \in p$, $x_p = x$ and $x_q = 0$, so $\chi(x) = \varphi(x)$; the same argument works on $q$. A linear map on $M = p + q$ is fixed by its values on $p$ and on $q$, so $\chi$ is unique. $\square$

#### Topologies fixed near zero

Let $\mathbb{K}$ be a nontrivially normed field: a field with an absolute value and a scalar $c$ with $0 < |c| < 1$. A vector space topology on a vector space $E$ over $\mathbb{K}$ is a topology for which addition and scalar multiplication are continuous.

**Proposition (One neighbourhood of zero fixes the topology).** Let $t_1$ and $t_2$ be two vector space topologies on $E$. Let $V$ be a neighbourhood of $0$ for $t_1$, and assume that $t_1$ and $t_2$ induce the same topology on $V$. Then $t_1 = t_2$.

*Proof idea.* A group topology is fixed by its neighbourhoods of $0$, and the hypothesis shows that the neighbourhoods of $0$ agree if $V$ is a neighbourhood of $0$ for $t_2$. To prove this, fix $c$ with $0 < |c| < 1$. The set $cV$ is a $t_1$-neighbourhood of $0$, so there is a balanced $t_2$-neighbourhood $W$ of $0$ with $W \cap V \subseteq cV$. Let $w \in W$. Since $c^n w \to 0$, $c^n w \in V$ for some $n$. If $c^{k+1} w \in V$, then $c^{k+1} w \in W \cap V \subseteq cV$ because $W$ is balanced, so $c^k w \in V$; downward induction gives $w \in V$, so $W \subseteq V$. This is Bourbaki, Théories spectrales, Chapter III, Section 5, Lemma 1, where the proof uses connectedness over $\mathbb{R}$ and $\mathbb{C}$. $\square$

**Proposition (Linear maps that are embeddings near zero).** Let $E$ and $F$ be topological vector spaces over nontrivially normed fields, let $f : E \to F$ be a linear map (over an isometric ring map of the fields), and let $V$ be a neighbourhood of $0$ in $E$. If the restriction of $f$ to $V$ is inducing, then $f$ is inducing. If the restriction of $f$ to $V$ is an embedding, then $f$ is an embedding.

*Proof.* The topology induced by $f$ on $E$ is a vector space topology, because $f$ is linear. Since the restriction of $f$ to $V$ is inducing, this topology and the topology of $E$ induce the same topology on $V$. By the previous proposition the two topologies are equal, so $f$ is inducing. For the second claim, let $f(x) = 0$. The neighbourhood $V$ absorbs $x$, so $cx \in V$ for some scalar $c \ne 0$. Then $f(cx) = 0 = f(0)$ with $cx$ and $0$ in $V$, and $f$ is injective on $V$, so $cx = 0$ and $x = 0$. $\square$

### Examples

**Example (Two lines in the plane).** In $\mathbb{R}^2$ let $p = \mathbb{R}(1, 0)$ and $q = \mathbb{R}(1, 1)$. Each vector decomposes as $(x, y) = (x - y)(1, 0) + y(1, 1)$. So $\pi_{p,q}(x, y) = (x - y, 0)$. This map is given by a matrix, so it is continuous, and $p$ and $q$ are topological complements. In $\mathbb{R}^n$ each linear map is continuous (Section 3 of this chapter), so each submodule is complemented.

**Example (Even and odd functions).** Let $M$ be the space of continuous functions $[-1, 1] \to \mathbb{R}$ with the supremum norm. Let $p$ be the even functions and $q$ the odd functions. Each $f$ decomposes as
$$f(t) = \frac{f(t) + f(-t)}{2} + \frac{f(t) - f(-t)}{2},$$
with an even first term and an odd second term, and $p \cap q = 0$. The projection onto $p$ satisfies $\sup |\pi_{p,q} f| \le \sup |f|$, so it is continuous. Thus $p$ and $q$ are topological complements, and each of them is closed.

**Counterexample (An algebraic complement that is not topological).** Let $E$ be an infinite dimensional normed space over $\mathbb{R}$. A Hamel basis gives a linear functional $\ell : E \to \mathbb{R}$ that is not continuous. Choose $v$ with $\ell(v) = 1$, and let $p = \ker \ell$ and $q = \mathbb{R} v$. Each $x$ decomposes as $x = (x - \ell(x) v) + \ell(x) v$, so $p$ and $q$ are complements. The projection onto $q$ is $x \mapsto \ell(x) v$, which is not continuous. So $p$ and $q$ are not topological complements. This agrees with the proposition on closedness. A linear functional with a closed kernel is continuous, so $p$ is not closed; by Section 5 of this chapter, $p$ is even dense.

**Counterexample (Groups in place of vector spaces).** The proposition on local embeddings fails for topological groups. The quotient map $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ is a homeomorphism on the neighbourhood $(-1/2, 1/2)$ of $0$, but it is not injective. Injectivity is not enough either. Let $\alpha$ be irrational, and let $f : \mathbb{R} \to (\mathbb{R}/\mathbb{Z})^2$, $f(x) = ([x], [\alpha x])$. Then $f$ is an injective homomorphism, and it is an embedding on $(-1/2, 1/2)$, because the first coordinate already is. But for each $N$ there is an integer $n \ne 0$ with $\alpha n$ at distance less than $1/N$ from an integer, so the points $f(n) = (0, [\alpha n])$ come arbitrarily near $f(0)$ while $|n| \ge 1$. So $f$ is not an embedding. The proof for vector spaces uses scalars $c$ with $0 < |c| < 1$, which a group does not have.

### The library around it

The supporting names of the section:

- `ContinuousLinearMap.IsIdempotentElem.isTopCompl`: for a continuous linear $f : M \to M$ with `IsIdempotentElem f`, the range and the kernel of $f$ are topological complements.
- `Submodule.IsTopCompl.isClosed`: if $p$ and $q$ are topological complements, $q$ is a $T_1$ space and subtraction on $M$ is continuous, then $p$ is closed.
- `Submodule.projectionOntoL`: for `h : IsTopCompl p q`, the continuous linear projection `M →L[R] p` onto $p$ along $q$.
- `Submodule.quotientEquivOfIsTopCompl`: for `h : IsTopCompl p q` in a topological additive group, the continuous linear equivalence `(M ⧸ p) ≃L[R] q`.
- `Submodule.ClosedComplemented.complement`: for `h : ClosedComplemented p`, a topological complement of $p$ chosen by the axiom of choice.
- `ContinuousLinearMap.ofIsTopCompl`: for `h : IsTopCompl p q` and continuous linear maps on $p$ and on $q$, the glued continuous linear map on $M$.
- `ContinuousSMul.topology_eq_of_induced_eq`: two vector space topologies over a nontrivially normed field that induce the same topology on a neighbourhood of $0$ for the first one are equal.
- `LinearMap.isInducing_of_restrict_nhds_zero`: a linear map whose restriction to a neighbourhood of $0$ is inducing is inducing.
- `LinearMap.isEmbedding_of_restrict_nhds_zero`: a linear map whose restriction to a neighbourhood of $0$ is an embedding is an embedding.

The lemmas around them state the properties of the proofs above. The glued map is the sum of the two composites by `ContinuousLinearMap.ofIsTopCompl_eq_add`, and `ContinuousLinearMap.ofIsTopCompl_apply_left` and `ContinuousLinearMap.ofIsTopCompl_apply_right` give its values. The chosen complement has the property `Submodule.ClosedComplemented.isTopCompl_complement`. The lemma `ContinuousLinearMap.isIdempotentElem_iff_eq_projectionL_range_ker` gives the full link between idempotents and projections. The neighbourhood form of the topology lemma is `ContinuousSMul.topology_eq_of_nhds_inf_principal_eq`. Section 5 of this chapter describes the other forms of the definition and the finite dimensional cases.

### Exercises

1. (A) Show that $\{0\}$ and $M$ are topological complements in each topological module $M$, and that $\{0\}$ and $M$ are complemented.
2. (A) Let $p$ and $q$ be topological complements in a topological additive group $M$. Show that $\pi_{p,q} \circ \pi_{p,q} = \pi_{p,q}$ and $\pi_{p,q} + \pi_{q,p} = \mathrm{id}$.
3. (B) Let $f : M \to N$ and $g : N \to M$ be continuous linear maps with $g \circ f = \mathrm{id}$. Show that the range of $f$ and the kernel of $g$ are topological complements in $N$. *Hint:* apply the proposition on idempotents to $f \circ g$.
4. (B) Let $q$ and $q'$ be two topological complements of $p$ in a topological additive group $M$. Show that $q$ and $q'$ are isomorphic as topological modules.
5. (B) Show that a complemented submodule of a Hausdorff topological module with continuous subtraction is closed.
6. (B) In the example of even and odd functions, show that the projection onto the odd functions also has $\sup |\pi_{q,p} f| \le \sup |f|$, and find a function $f \ne 0$ with equality.
7. (A) Let $\alpha$ be irrational. Show that $x \mapsto ([x], [\alpha x])$ from $\mathbb{R}$ to $(\mathbb{R}/\mathbb{Z})^2$ is injective.
8. (C) Let $E$ be a topological vector space over $\mathbb{R}$ and let $f : E \to F$ be a linear map whose restriction to a neighbourhood $V$ of $0$ is injective. Show that $f$ is injective, and explain which property of $V$ the proof uses.

### Notes and history

Complemented subspaces are a main subject of the theory of Banach spaces. By the closed graph theorem, a closed subspace of a Banach space is complemented if and only if it has a closed algebraic complement. Not every closed subspace is complemented. The lemma of Phillips states that the space of sequences that tend to $0$ is not complemented in the space of bounded sequences. By a theorem of Lindenstrauss and Tzafriri, a Banach space in which each closed subspace is complemented is isomorphic to a Hilbert space.

The proposition on local embeddings is a lemma of Bourbaki's "Théories spectrales", stated there over $\mathbb{R}$ and $\mathbb{C}$. Its proof uses that balanced sets are connected. The proof above uses a scalar $c$ with $0 < |c| < 1$ in place of connectedness, so it works over each nontrivially normed field.

### Reference

<?reference?>
