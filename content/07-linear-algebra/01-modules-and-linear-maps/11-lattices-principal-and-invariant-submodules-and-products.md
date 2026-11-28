---
title: The lattice of submodules, principal and invariant submodules, and products
kind: theory
modules:
  - Mathlib.Algebra.Module.Submodule.Lattice
  - Mathlib.LinearAlgebra.Span.Defs
  - Mathlib.Algebra.Module.Submodule.Invariant
  - Mathlib.Algebra.Module.Submodule.Basic
  - Mathlib.Algebra.Module.Prod
explains:
  E3: [Submodule.completeLattice, Submodule.IsPrincipal, Module.End.invtSubmodule, Subspace, Prod.instModule]
  E2: []
  E1: auto
families: []
requires: [V05, V04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The lattice of submodules, principal and invariant submodules, and products

### Overview

Section 1 of this chapter defines submodules and spans. This section studies the set of all submodules of a module as one object. The submodules of $M$, ordered by inclusion, form a complete lattice: each family has a greatest lower bound, the intersection, and a least upper bound, the span of the union. The section then looks at three special kinds of submodules and modules. A principal submodule is the span of one vector. An invariant submodule of an endomorphism $f$ is a submodule that $f$ sends into itself. A subspace is a submodule of a vector space, and Mathlib gives it its own name. The last part builds the product $M \times N$ of two modules, the simplest way to make a new module from two old ones.

These notions come back in the whole volume. The lattice of submodules is the setting of the complements of Chapter 2 and of the dimension formulas. Invariant subspaces are the start of the theory of eigenvectors in Chapter 5. Principal submodules are the key to the structure theorem of Chapter 7, which starts from the fact that each submodule of $\mathbb{Z}$ is principal.

### Definitions

**Definition (The lattice of submodules).** Let $M$ be a module over a semiring $R$. The set of the submodules of $M$, ordered by inclusion, has these operations. The bottom is $\bot = \{0\}$ and the top is $\top = M$. The infimum of a set $S$ of submodules is the intersection $\bigcap_{P \in S} P$. The supremum of $S$ is the span of the union, $\operatorname{span}_R \bigcup_{P \in S} P$. For two submodules, $P \sqcap Q = P \cap Q$ and $P \sqcup Q = P + Q = \{p + q : p \in P, q \in Q\}$.

The motivation is to compute with submodules as with sets, but inside the world of submodules. The union of two submodules is in general not a submodule, so the supremum must be the smallest submodule that contains them, and this is the span of the union. The first properties are the laws of a lattice: $P \sqcap Q \le P$, $P \le P \sqcup Q$, and $P \le Q$ if and only if $P \sqcap Q = P$, if and only if $P \sqcup Q = Q$. The next part proves that the operations give a complete lattice.

::: mathlib
`Submodule.completeLattice` · `Mathlib.Algebra.Module.Submodule.Lattice`

The instance `CompleteLattice (Submodule R M)`. With it, `⊥`, `⊤`, `p ⊓ q`, `p ⊔ q`, `sInf S` and `sSup S` are available for submodules, with all the general lemmas on complete lattices of Volume 4. The membership lemmas are `Submodule.mem_inf`, `Submodule.mem_sInf` and, in `Mathlib.LinearAlgebra.Span.Defs`, `Submodule.mem_sup`.

<?decl Submodule.completeLattice?>
:::

**Definition (Principal submodule).** A submodule $P$ of $M$ is principal if $P = R x = \{r x : r \in R\}$ for some $x \in M$. Such an $x$ is a generator of $P$. A ring $R$ is a principal ideal ring if each submodule of the $R$-module $R$, that is, each left ideal, is principal.

The motivation is that a principal submodule is the simplest submodule after $\bot$: one vector describes it. The first properties are these. The span $R x$ is principal for each $x$, with generator $x$. The zero submodule is principal with generator $0$, and $R$ is principal as a submodule of itself, with generator $1$. A generator is not unique: in $\mathbb{Z}$, both $2$ and $-2$ generate $2\mathbb{Z}$. If $P = R x$ and $f : M \to N$ is linear, then $f(P) = R f(x)$ is principal.

::: mathlib
`Submodule.IsPrincipal` · `Mathlib.LinearAlgebra.Span.Defs`

The class `S.IsPrincipal` for a submodule `S`. Its only field `Submodule.IsPrincipal.principal` says `∃ a, S = R ∙ a`, where `R ∙ a` is the notation for `span R {a}`. The function `Submodule.IsPrincipal.generator` chooses a generator, and `Submodule.IsPrincipal.span_singleton_generator` says that it spans `S`. The class `IsPrincipalIdealRing` asks that each ideal be principal.

<?decl Submodule.IsPrincipal?>
:::

**Definition (Invariant submodule).** Let $f : M \to M$ be an endomorphism. A submodule $P$ of $M$ is invariant under $f$ if $f(P) \subseteq P$, that is, if $x \in P$ implies $f(x) \in P$. The set of the invariant submodules of $f$ is $\operatorname{Inv}(f)$.

The motivation is to split the study of $f$ into smaller pieces. If $P$ is invariant, then $f$ restricts to an endomorphism of $P$, and $f$ also induces an endomorphism of the quotient $M / P$ of Section 3. The first properties: $\{0\}$ and $M$ are invariant, and $P$ is invariant if and only if $P \le f^{-1}(P)$. A line $R x$ is invariant if and only if $f(x) = c x$ for some $c \in R$, so invariant lines and eigenvectors are the same notion.

::: mathlib
`Module.End.invtSubmodule` · `Mathlib.Algebra.Module.Submodule.Invariant`

The invariant submodules of `f : Module.End R M`, as a `Sublattice (Submodule R M)`. The carrier is `{p | p ≤ p.comap f}`. The lemma `Module.End.mem_invtSubmodule` unfolds the membership, and `Module.End.mem_invtSubmodule_iff_forall_mem_of_mem` gives the form with elements. The lemmas `Module.End.invtSubmodule.top_mem` and `Module.End.invtSubmodule.bot_mem` give `⊤` and `⊥`.

<?decl Module.End.invtSubmodule?>
:::

**Definition (Subspace).** Let $K$ be a division ring and $V$ a vector space over $K$. A subspace of $V$ is a submodule of $V$.

The motivation is only the name. Over a field the word subspace is the usual one, and many theorems on submodules hold only over a field, for example the existence of a complement in Chapter 2. The first properties are those of submodules: a subspace contains $0$, it is closed under addition and under multiplication by scalars, and the subspaces form the complete lattice of this section. Over a division ring, each nonzero vector $v$ spans a line $K v$, and $K v = K w$ for $w \neq 0$ if and only if $w = c v$ with $c \neq 0$.

::: mathlib
`Subspace` · `Mathlib.Algebra.Module.Submodule.Basic`

The abbreviation `Subspace R M := Submodule R M`, with `[DivisionRing R]`. Since it is an `abbrev`, each lemma on `Submodule` applies to a `Subspace`. Mathlib uses the name mostly in duality, for example in `Subspace.dual_finrank_eq`, where the hypothesis of a division ring is needed.

<?decl Subspace?>
:::

**Definition (Product of two modules).** Let $M$ and $N$ be modules over $R$. The product module is the set $M \times N$ with
$$(x, y) + (x', y') = (x + x', y + y'), \qquad r \cdot (x, y) = (r x, r y).$$

The motivation is to put two modules side by side, as $\mathbb{R}^2 = \mathbb{R} \times \mathbb{R}$. The first properties: the zero is $(0, 0)$, the projections $\pi_1(x, y) = x$ and $\pi_2(x, y) = y$ and the inclusions $\iota_1(x) = (x, 0)$ and $\iota_2(y) = (0, y)$ are linear, and $(x, y) = \iota_1(x) + \iota_2(y)$. Section 8 of this chapter studies the products of families of modules.

::: mathlib
`Prod.instModule` · `Mathlib.Algebra.Module.Prod`

The instance `Module R (M × N)`. The action is componentwise, and `Prod.smul_mk` says `c • (a, b) = (c • a, c • b)`. The projections and inclusions are `LinearMap.fst`, `LinearMap.snd`, `LinearMap.inl` and `LinearMap.inr` in `Mathlib.LinearAlgebra.Prod`.

<?decl Prod.instModule?>
:::

### Theorems and proofs

**Theorem (Submodules form a complete lattice).** Let $M$ be an $R$-module. For each set $S$ of submodules, the intersection $\bigcap_{P \in S} P$ is a submodule, and it is the greatest lower bound of $S$. The span of $\bigcup_{P \in S} P$ is the least upper bound of $S$. For two submodules, the least upper bound is $P + Q$.

*Proof.* Let $I = \bigcap_{P \in S} P$, with $I = M$ for $S$ empty. Each $P$ contains $0$, so $0 \in I$. If $x, y \in I$ and $r \in R$, then $x + y$ and $r x$ lie in each $P \in S$, so they lie in $I$. So $I$ is a submodule. It lies in each $P \in S$, so it is a lower bound. If $L$ is a submodule with $L \le P$ for each $P \in S$, then $L \subseteq I$. So $I$ is the greatest lower bound.

Let $U = \operatorname{span}_R \bigcup_{P \in S} P$. Each $P \in S$ lies in the union, so $P \le U$, and $U$ is an upper bound. If $L$ is a submodule with $P \le L$ for each $P \in S$, then $L$ contains the union, so $L$ contains its span by the definition of the span as the smallest submodule that contains a set (Section 1). So $U$ is the least upper bound.

For two submodules $P$ and $Q$, the set $P + Q$ contains $0 = 0 + 0$. It is closed under addition, since $(p + q) + (p' + q') = (p + p') + (q + q')$, and under scalars, since $r(p + q) = r p + r q$. It contains $P$ (take $q = 0$) and $Q$. Each submodule that contains $P$ and $Q$ contains all sums $p + q$. So $P + Q$ is the least upper bound. $\square$

**Theorem (Directed unions).** Let $(P_i)_{i \in I}$ be a nonempty family of submodules that is directed: for each $i, j$ there is $k$ with $P_i \le P_k$ and $P_j \le P_k$. Then the supremum of the family is the union $\bigcup_i P_i$.

*Proof.* It is enough to prove that $U = \bigcup_i P_i$ is a submodule, since a submodule that contains each $P_i$ and lies in each upper bound is the supremum. The family is nonempty, so $0 \in P_i \subseteq U$ for some $i$. Let $x \in P_i$ and $y \in P_j$. Choose $k$ with $P_i, P_j \le P_k$. Then $x + y \in P_k \subseteq U$. For $r \in R$, $r x \in P_i \subseteq U$. So $U$ is a submodule. $\square$

::: mathlib
`Submodule.mem_iSup_of_directed` · `Mathlib.LinearAlgebra.Span.Defs`

The statement `x ∈ iSup S ↔ ∃ i, x ∈ S i` for a directed nonempty family. It is the main tool to show that a property of finitely many vectors passes to an increasing union of submodules.

<?decl Submodule.mem_iSup_of_directed?>
:::

**Theorem (The integers form a principal ideal ring).** Each submodule of the $\mathbb{Z}$-module $\mathbb{Z}$ is $n\mathbb{Z}$ for exactly one integer $n \ge 0$. In particular each submodule of $\mathbb{Z}$ is principal.

*Proof.* Let $P$ be a submodule. If $P = \{0\}$, then $P = 0 \mathbb{Z}$. Otherwise $P$ has a nonzero element $a$, and then $-a \in P$, so $P$ has a positive element. Let $n$ be the least positive element of $P$. Then $n\mathbb{Z} \subseteq P$, since $P$ is closed under multiplication by integers. Let $a \in P$. Division with remainder gives $a = q n + r$ with $q \in \mathbb{Z}$ and $0 \le r < n$. Then $r = a - q n \in P$. Since $n$ is the least positive element of $P$, $r = 0$, and $a = q n \in n\mathbb{Z}$. So $P = n\mathbb{Z}$. For uniqueness, the least positive element of $n\mathbb{Z}$ is $n$ for $n > 0$, and $0 \mathbb{Z} = \{0\}$ has no positive element. So $n$ is fixed by $P$. $\square$

The proof uses only division with remainder, which is well known and outside the subject of this volume. The same proof shows that each ideal of $K[x]$ is principal, with the division of polynomials and the degree in place of the absolute value.

**Theorem (Invariant submodules form a sublattice).** Let $f$ be an endomorphism of $M$. Then $\{0\}$ and $M$ are invariant. If $P$ and $Q$ are invariant, then $P \cap Q$ and $P + Q$ are invariant. The kernel $\ker f$, the image $f(M)$ and, for a commutative ring $R$ and $c \in R$, the submodule $\ker(f - c)$ are invariant.

*Proof.* $f(0) = 0$ and $f(M) \subseteq M$. Let $P$ and $Q$ be invariant. If $x \in P \cap Q$, then $f(x) \in P$ and $f(x) \in Q$, so $f(x) \in P \cap Q$. If $x = p + q$ with $p \in P$ and $q \in Q$, then $f(x) = f(p) + f(q) \in P + Q$. For the kernel: if $f(x) = 0$, then $f(f(x)) = f(0) = 0$, so $f(x) \in \ker f$. For the image: $f(f(y))$ is in the image of $f$. Let $R$ be commutative and $f(x) = c x$. Then $f(f(x)) = f(c x) = c f(x)$, so $f(x) \in \ker(f - c)$. $\square$

**Theorem (Universal property of the product).** Let $M$, $N$ and $P$ be $R$-modules. For linear maps $g : P \to M$ and $h : P \to N$, the map $(g, h) : P \to M \times N$, $z \mapsto (g(z), h(z))$, is the only linear map with $\pi_1 \circ (g, h) = g$ and $\pi_2 \circ (g, h) = h$. So $\operatorname{Hom}(P, M \times N) \cong \operatorname{Hom}(P, M) \times \operatorname{Hom}(P, N)$.

*Proof.* First, $M \times N$ is a module. Each axiom of a module is an equation, and both sides of it in $M \times N$ are computed in each coordinate. The equation holds in $M$ and in $N$, so it holds in $M \times N$. For example, $r((x, y) + (x', y')) = (r(x + x'), r(y + y')) = (r x + r x', r y + r y') = r(x, y) + r(x', y')$.

The map $(g, h)$ is linear: $(g, h)(z + z') = (g(z) + g(z'), h(z) + h(z')) = (g, h)(z) + (g, h)(z')$, and the scalar law is the same. It satisfies the two equations by the definition of $\pi_1$ and $\pi_2$. If $k : P \to M \times N$ is linear with $\pi_1 \circ k = g$ and $\pi_2 \circ k = h$, then the coordinates of $k(z)$ are $g(z)$ and $h(z)$, so $k = (g, h)$. $\square$

::: mathlib
`LinearMap.prod` · `Mathlib.LinearAlgebra.Prod`

The map `f.prod g : M →ₗ[R] M₂ × M₃` for `f : M →ₗ[R] M₂` and `g : M →ₗ[R] M₃`. The equivalence with pairs of maps is `LinearMap.prodEquiv`, and the product `p.prod q` of two submodules is `Submodule.prod`.

<?decl LinearMap.prod?>
:::

### Examples

**Example (The lattice of the subspaces of $\mathbb{R}^2$).** The subspaces of $\mathbb{R}^2$ are $\{0\}$, the lines $\mathbb{R} v$ for $v \neq 0$, and $\mathbb{R}^2$. For two different lines $L_1$ and $L_2$, $L_1 \sqcap L_2 = \{0\}$ and $L_1 \sqcup L_2 = \mathbb{R}^2$, since $L_1 + L_2$ contains two independent vectors. The union $L_1 \cup L_2$ is not a subspace: $(1, 0) + (0, 1) = (1, 1)$ is not on either axis.

**Example (The lattice is not distributive).** Let $L_1 = \mathbb{R}(1, 0)$, $L_2 = \mathbb{R}(0, 1)$ and $L_3 = \mathbb{R}(1, 1)$ in $\mathbb{R}^2$. Then $L_1 \sqcap (L_2 \sqcup L_3) = L_1 \sqcap \mathbb{R}^2 = L_1$. But $(L_1 \sqcap L_2) \sqcup (L_1 \sqcap L_3) = \{0\} \sqcup \{0\} = \{0\}$. So the distributive law of sets fails for subspaces. The lattice of submodules is modular: if $P \le L$, then $P \sqcup (Q \sqcap L) = (P \sqcup Q) \sqcap L$, as Exercise 5 asks.

**Example (A span in $\mathbb{Z}$).** The submodule $\mathbb{Z} 4 + \mathbb{Z} 6$ of $\mathbb{Z}$ is principal by the theorem. Its least positive element is $2 = 6 - 4$, so it is $2\mathbb{Z}$. In general $\mathbb{Z} a + \mathbb{Z} b = \gcd(a, b) \mathbb{Z}$. In Mathlib, `Submodule.IsPrincipal.generator` applied to this submodule gives a generator, which is $2$ or $-2$.

**Counterexample (A submodule that is not principal).** The $\mathbb{Z}$-module $\mathbb{Z}^2$ is not principal as a submodule of itself. Suppose $\mathbb{Z}^2 = \mathbb{Z}(a, b)$. Then $(1, 0) = r(a, b)$ and $(0, 1) = s(a, b)$. From $r b = 0$ and $r a = 1$, $b = 0$. Then $s b = 0 \neq 1$, a contradiction. Also, in the ring $\mathbb{Z}[x]$ the ideal $\{p : p(0) \text{ even}\}$, spanned by $2$ and $x$, is not principal.

**Example (Invariant subspaces of a rotation).** Let $f : \mathbb{R}^2 \to \mathbb{R}^2$ be the rotation by a right angle, $f(x, y) = (-y, x)$. A line $\mathbb{R} v$ is invariant if and only if $f(v) = c v$. For $v = (x, y) \neq 0$ this gives $-y = c x$ and $x = c y$, so $x = -c^2 x$ and $y = -c^2 y$, and $c^2 = -1$, which has no real solution. So $\operatorname{Inv}(f) = \{\{0\}, \mathbb{R}^2\}$. Over $\mathbb{C}$, the same map has the invariant lines $\mathbb{C}(1, -i)$ and $\mathbb{C}(1, i)$.

**Example (Invariant subspaces of a diagonal map).** Let $g(x, y) = (x, 2 y)$ on $\mathbb{R}^2$. The axes are invariant, since $g(x, 0) = (x, 0)$ and $g(0, y) = (0, 2y)$. A line $\mathbb{R}(x, y)$ with $x \neq 0$ and $y \neq 0$ is not invariant: $(x, 2y) = c(x, y)$ gives $c = 1$ and $c = 2$. So $\operatorname{Inv}(g)$ has the four elements $\{0\}$, the two axes and $\mathbb{R}^2$. The identity map, by contrast, has every subspace as an invariant subspace.

**Example (A diagonal in a product).** In $\mathbb{R} \times \mathbb{R}$, the diagonal $D = \{(x, x)\}$ is a submodule. It is not of the form $P \times Q$ for submodules $P, Q$ of $\mathbb{R}$. If $D = P \times Q$, then $(1, 1) \in D$ gives $1 \in P$ and $1 \in Q$, so $(1, 0) \in P \times Q = D$, which is false. So not each submodule of a product is a product of submodules.

### The library around it

The lattice structure is in `Mathlib.Algebra.Module.Submodule.Lattice`, and the supremum, written with spans, is in `Mathlib.LinearAlgebra.Span.Defs`. The instance `Submodule.completeLattice` is built from the infimum: Mathlib defines `sInf` as the intersection and gets `sSup` and `⊔` from the general construction of a complete lattice from its infimum. The useful forms with elements are `Submodule.mem_sup` and `Submodule.span_union`, which says `span R (s ∪ t) = span R s ⊔ span R t`. Section 1 of this chapter gives the lemmas on spans.

Principal submodules are in `Mathlib.LinearAlgebra.Span.Defs`, and the theory of principal ideal rings and domains is in `Mathlib.RingTheory.PrincipalIdealDomain`, in the ring theory volumes. Invariant submodules have a large file `Mathlib.Algebra.Module.Submodule.Invariant`, with the lemmas `Module.End.invtSubmodule.inf_mem` and `Module.End.invtSubmodule.sup_mem` of the theorem above. The restriction of an endomorphism to an invariant submodule is `LinearMap.restrict` in Section 5 of this chapter. Products of two modules connect to the products of families of Section 8, and `Submodule.sup_eq_range` writes `p ⊔ q` as the range of the map $(x, y) \mapsto x + y$ from $p \times q$.

### Exercises

1. (A) In $\mathbb{R}^3$, compute $P \sqcap Q$ and $P \sqcup Q$ for $P = \{z = 0\}$ and $Q = \{x = y\}$.
2. (A) Show that $\mathbb{Z} 12 + \mathbb{Z} 18 = 6 \mathbb{Z}$ and $\mathbb{Z} 12 \cap \mathbb{Z} 18 = 36 \mathbb{Z}$.
3. (A) Find all invariant subspaces of $f(x, y) = (x + y, y)$ on $\mathbb{R}^2$. Hint: an invariant line is spanned by an eigenvector.
4. (B) Show that the union of two submodules $P$ and $Q$ is a submodule if and only if $P \le Q$ or $Q \le P$.
5. (B) Prove the modular law: if $P \le L$, then $P + (Q \cap L) = (P + Q) \cap L$.
6. (B) Let $f$ and $g$ be commuting endomorphisms of $M$. Show that $\ker g$ and the image of $g$ are invariant under $f$.
7. (B) Show that a submodule of $M \times N$ that contains $M \times \{0\}$ is of the form $M \times Q$ for a submodule $Q$ of $N$.
8. (C) Let $K$ be a field. Prove that each ideal of $K[x]$ is principal, generated by the monic polynomial of least degree in it when it is nonzero.

### Notes and history

The lattice of submodules is a standard example of a modular lattice that is not distributive, and the study of such lattices grew from the ideals of rings and the subgroups of groups. Principal ideals take their name from the principal ideal domains of number theory, where the failure of the unique factorization is measured by the ideals that are not principal. Invariant subspaces are the language of the decomposition of an operator into simpler pieces, and the open problem of the existence of invariant subspaces for bounded operators on a Hilbert space shows that the question is deep in infinite dimension.

In Mathlib, `Subspace` is an abbreviation and not a new structure, so the library has only one theory of submodules. The invariant submodules are a `Sublattice` and not only a set, so the lattice operations of the theorem above are available at once.

### Reference

<?reference?>
