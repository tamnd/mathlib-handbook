---
title: Supporting results on root forms, bases and G2
kind: theory
modules:
  - Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
  - Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
  - Mathlib.LinearAlgebra.RootSystem.BaseExists
  - Mathlib.LinearAlgebra.RootSystem.CartanMatrix
  - Mathlib.LinearAlgebra.RootSystem.Finite.G2
explains:
  E3: []
  E2: [RootPairing.rootForm_self_smul_coroot, RootPairing.exists_ge_zero_eq_rootForm, RootPairing.rootForm_restrict_nondegenerate_of_isAnisotropic, RootPairing.rootForm_restrict_nondegenerate_of_ordered, RootPairing.Base.mk', RootPairing.Base.cartanMatrix_nondegenerate, RootPairing.Base.induction_on_cartanMatrix, RootPairing.EmbeddedG2.shortRoot, RootPairing.EmbeddedG2.longRoot, RootPairing.EmbeddedG2.shortAddLong, RootPairing.EmbeddedG2.twoShortAddLong, RootPairing.EmbeddedG2.threeShortAddLong, RootPairing.EmbeddedG2.threeShortAddTwoLong]
  E1: auto
lower:
  RootPairing.rootForm_self_smul_coroot: "a technical identity between RootPairing.RootForm and RootPairing.Polarization, used in the proof of RootPairing.four_smul_rootForm_sq_eq_coxeterWeight_smul"
  RootPairing.exists_ge_zero_eq_rootForm: "the form of RootPairing.rootForm_self_sum_of_squares with values in an ordered subring S; it gives the positivity of RootPairing.posRootForm"
  RootPairing.rootForm_restrict_nondegenerate_of_isAnisotropic: "the form of RootPairing.rootForm_nondegenerate on the root span when the roots need not span; derived from RootPairing.isCompl_rootSpan_ker_rootForm"
  RootPairing.rootForm_restrict_nondegenerate_of_ordered: "the variant of RootPairing.rootForm_restrict_nondegenerate_of_isAnisotropic over an ordered ring in place of a field"
  RootPairing.Base.mk': "an alternate constructor of RootPairing.Base that asks only for the root axioms; it is the last step of the proof of RootPairing.nonempty_base"
  RootPairing.Base.cartanMatrix_nondegenerate: "the special case S equal to Z of RootPairing.Base.cartanMatrixIn_nondegenerate; it gives the nondegeneracy needed by the Geck construction"
  RootPairing.Base.induction_on_cartanMatrix: "a technical step of the proofs of RootPairing.Base.cartanMatrix_isIndecomposable and of RootPairing.GeckConstruction.instIsIrreducible"
  RootPairing.EmbeddedG2.shortRoot: "API of the class RootPairing.EmbeddedG2: the abbreviation for the root of the distinguished short index"
  RootPairing.EmbeddedG2.longRoot: "API of the class RootPairing.EmbeddedG2: the abbreviation for the root of the distinguished long index"
  RootPairing.EmbeddedG2.shortAddLong: "API of the class RootPairing.EmbeddedG2: the index of the root given by RootPairing.EmbeddedG2.shortAddLongRoot_eq"
  RootPairing.EmbeddedG2.twoShortAddLong: "API of the class RootPairing.EmbeddedG2: the index of the root given by RootPairing.EmbeddedG2.twoShortAddLongRoot_eq"
  RootPairing.EmbeddedG2.threeShortAddLong: "API of the class RootPairing.EmbeddedG2: the index of the root given by RootPairing.EmbeddedG2.threeShortAddLongRoot_eq"
  RootPairing.EmbeddedG2.threeShortAddTwoLong: "API of the class RootPairing.EmbeddedG2: the index of the root given by RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq"
families: []
requires: [V07.C02, V08.C05, V08.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Supporting results on root forms, bases and G2

### Overview

Section 2 proved the main facts on finite root systems: the root form $B$ is invariant and positive, a base exists, and the Cartan matrix is of finite type. Section 3 used the Cartan matrix to build a Lie algebra. This section collects the supporting results that these proofs use.

The results come in three groups. The first group is about the root form. The identity $B(\alpha_i, \alpha_i)\,\alpha_i^\vee = 2\Pi(\alpha_i)$ relates the root form to the polarization $\Pi$, and it is the source of most computations with root lengths. Over an ordered ring $B(x, x) \geq 0$, and the restriction of $B$ to the span of the roots is nondegenerate also when the roots do not span $M$. The second group is about bases. A base is determined by its root axioms alone, the Cartan matrix is invertible, and in an irreducible system the Cartan matrix is connected, which gives an induction principle on the simple roots. The third group names the six positive roots of $G_2$, which Section 3 needs for the special case of the Geck construction.

### Definitions

Let $P$ be a finite root pairing over $R$ on $(M, N, \iota)$, with root form $B(x, y) = \sum_k \langle x, \alpha_k^\vee \rangle \langle y, \alpha_k^\vee \rangle$ and polarization $\Pi(x) = \sum_k \langle x, \alpha_k^\vee \rangle\,\alpha_k^\vee$ as in Section 2. The *root span* $L \subseteq M$ is the submodule spanned by the roots.

**Definition (Embedded $G_2$).** An *embedded $G_2$* in a crystallographic reduced pairing is a choice of two indices, a *long* index $l$ and a *short* index $s$, with $p_{ls} = \langle \alpha_l, \alpha_s^\vee \rangle = -3$. Write $\alpha = \alpha_s$ for the *short root* and $\beta = \alpha_l$ for the *long root*. Over a domain of characteristic $0$ with $\iota$ finite, $p_{sl} = -1$.

**Definition (The positive roots of $G_2$).** For an embedded $G_2$, four more indices are defined by reflections of $s$ and $l$:

1. $\sigma_l(s)$, the index of $\alpha + \beta$,
2. $\sigma_s(\sigma_l(s))$, the index of $2\alpha + \beta$,
3. $\sigma_s(l)$, the index of $3\alpha + \beta$,
4. $\sigma_l(\sigma_s(l))$, the index of $3\alpha + 2\beta$.

With $\alpha$ and $\beta$ these give the six positive roots of $G_2$ for the base $\{\alpha, \beta\}$. The definition by reflections makes each index a root index by construction, and the formulas for the roots are lemmas.

### Theorems and proofs

**Lemma.** For every $i$, $B(\alpha_i, \alpha_i)\,\alpha_i^\vee = 2\Pi(\alpha_i)$.

*Proof.* The form $B$ is invariant (Section 2) and $s_i^\vee$ is the transpose of $s_i$. So for all $y$, $\langle y, \Pi(s_i x) \rangle = B(s_i x, y) = B(x, s_i y) = \langle y, s_i^\vee \Pi(x) \rangle$, and $\Pi(s_i x) = s_i^\vee \Pi(x)$. Apply this to $x = \alpha_i$. The left side is $-\Pi(\alpha_i)$, and the right side is $\Pi(\alpha_i) - \langle \alpha_i, \Pi(\alpha_i) \rangle\,\alpha_i^\vee = \Pi(\alpha_i) - B(\alpha_i, \alpha_i)\,\alpha_i^\vee$. $\square$

**Lemma.** Let $S \to R$ be an injective map from an ordered ring $S$, and let $P$ be valued in $S$. Then for every $x$ in the $S$-span of the roots, $B(x, x)$ is the image of an element $t \geq 0$ of $S$.

*Proof.* Write $x = \sum_j c_j \alpha_j$ with $c_j \in S$. Then $\langle x, \alpha_k^\vee \rangle = \sum_j c_j p_{jk}$ is the image of $t_k = \sum_j c_j p^S_{jk} \in S$. So $B(x, x)$ is the image of $t = \sum_k t_k^2$, and $t \geq 0$ because squares are nonnegative in an ordered ring. $\square$

**Proposition.** Let $R$ be a field and suppose that $B(\alpha_i, \alpha_i) \neq 0$ and that the coroot form satisfies the same condition for every coroot. Then $M = L \oplus \ker B$, and the restriction of $B$ to $L$ is nondegenerate.

*Proof.* By the first lemma, $\Pi(\alpha_i)$ is a nonzero multiple of $\alpha_i^\vee$, so $\Pi$ maps $L$ onto the coroot span $L^\vee$. The same argument for the dual pairing gives $\dim L = \dim L^\vee$, so $\Pi$ is injective on $L$. Since $\ker \Pi = \ker B$, this gives $L \cap \ker B = 0$. The annihilator of $L^\vee$ lies in $\ker B$ and has dimension $\dim M - \dim L$, so $M = L \oplus \ker B$. If $x \in L$ is orthogonal to $L$, it is orthogonal to $L + \ker B = M$, so $x \in L \cap \ker B = 0$. $\square$

**Corollary.** Let $R$ be an ordered ring. Then the restriction of $B$ to $L$ is nondegenerate.

*Proof idea.* Over an ordered ring $B(\alpha_i, \alpha_i) \geq \langle \alpha_i, \alpha_i^\vee \rangle^2 = 4$, so the hypothesis on the roots holds, and the same argument works for the coroots. Mathlib then uses $B(x, x) \geq 0$: for a positive semidefinite symmetric form, $B(x, x) = 0$ implies $x \in \ker B$. So an $x \in L$ orthogonal to $L$ lies in $L \cap \ker B$, which is $0$ by the dimension argument of the proposition. $\square$

**Proposition.** Let $R$ be a field of characteristic $0$ and $P$ a finite, reduced, crystallographic root system. Let $\Delta \subseteq \iota$ be a set such that the roots $\alpha_i$, $i \in \Delta$, are linearly independent and every root lies in $\mathbb{N}\Delta$ or in $-\mathbb{N}\Delta$. Then $\Delta$ is a base.

*Proof idea.* The two conditions on the coroots must be proved. The coroots $\alpha_i^\vee$, $i \in \Delta$, are independent because the roots are, by the bijection between the root span and the coroot span given by $\Pi$. For the closure condition, Mathlib takes a linear form $f$ with $f(\alpha_i) = 1$ for $i \in \Delta$, so that $\Delta$ is the set of indecomposable roots with $f > 0$. The form $g = f \circ \Pi^{-1}$ on $N$ satisfies $g(\alpha_i^\vee) = 2f(\alpha_i) / B(\alpha_i, \alpha_i)$, with the sign of $f(\alpha_i)$. So the indecomposable coroots with $g > 0$ are the coroots of $\Delta$, and they span all coroots in the required way. On paper, this is the fact that the coroots of a base form a base of the dual root system (Bourbaki, *Lie groups and Lie algebras*, Chapter VI, Section 1, no. 5, Remark 5). $\square$

**Proposition.** Let $P$ be a finite crystallographic root system over a domain of characteristic $0$, and $\Delta$ a base with Cartan matrix $A$. Then $\det A \neq 0$.

*Proof.* Let $d_i = B(\alpha_i, \alpha_i)$ for $i \in \Delta$, and let $G$ be the Gram matrix $G_{ij} = B(\alpha_i, \alpha_j)$. Section 2 gives $2B(\alpha_i, \alpha_j) = p_{ij}\,B(\alpha_j, \alpha_j)$, so $A\,\operatorname{diag}(d) = 2G$. The simple roots form a basis of $M$ and $B$ is nondegenerate (Section 2), so $\det G \neq 0$. Each $d_i$ is nonzero. So $\det A$ times the product of the $d_i$ is $2^{|\Delta|} \det G \neq 0$. $\square$

**Proposition (Induction on the Cartan matrix).** Let $P$ be a finite, reduced, irreducible, crystallographic root pairing over a domain of characteristic $0$, and $\Delta$ a base. Let $p$ be a property of the elements of $\Delta$. Suppose that $p(i)$ holds for one $i \in \Delta$, and that $p(k)$ and $A_{jk} \neq 0$ imply $p(j)$. Then $p(j)$ holds for all $j \in \Delta$.

*Proof.* Let $q$ be the span of the simple roots $\alpha_k$ with $p(k)$; it is nonzero. If $p(k)$ fails, then $A_{km} = 0$ for every $m$ with $p(m)$, so $\langle \alpha_m, \alpha_k^\vee \rangle = A_{mk} = 0$ by Section 2, and $s_k$ is the identity on $q$. If $p(k)$ holds, $s_k(\alpha_m) = \alpha_m - A_{mk}\alpha_k \in q$. So $q$ is stable under every simple reflection, and so under every $s_i$, because the simple reflections generate the Weyl group. Irreducibility gives $q = M$, and the independence of the simple roots gives $p(j)$ for every $j$. $\square$

**Proposition.** For an embedded $G_2$ over a domain of characteristic $0$ with $\iota$ finite, the four indices of the definition have the roots $\alpha + \beta$, $2\alpha + \beta$, $3\alpha + \beta$ and $3\alpha + 2\beta$.

*Proof.* Use $s_j(x) = x - \langle x, \alpha_j^\vee \rangle \alpha_j$ with $\langle \alpha, \beta^\vee \rangle = -1$ and $\langle \beta, \alpha^\vee \rangle = -3$. Then $s_\beta(\alpha) = \alpha + \beta$ and $s_\alpha(\beta) = 3\alpha + \beta$. Next, $\langle \alpha + \beta, \alpha^\vee \rangle = 2 - 3 = -1$ gives $s_\alpha(\alpha + \beta) = 2\alpha + \beta$. Last, $\langle 3\alpha + \beta, \beta^\vee \rangle = -3 + 2 = -1$ gives $s_\beta(3\alpha + \beta) = 3\alpha + 2\beta$. $\square$

### Examples

**Example (The root form of $B_2$).** In $B_2$, the short roots $\pm\varepsilon_i$ have coroots $\pm 2\varepsilon_i$ and the long roots $\pm\varepsilon_1 \pm \varepsilon_2$ are their own coroots, with $N$ identified with $\mathbb{Q}^2$ by the dot product. The short coroots give $2(4x_1^2 + 4x_2^2)$ in $B(x, x)$, and the long coroots give $2((x_1 + x_2)^2 + (x_1 - x_2)^2) = 4(x_1^2 + x_2^2)$. So $B(x, y) = 12\,x \cdot y$ and $\Pi(x) = 12x$. Check the first lemma. For $\alpha = \varepsilon_2$, $B(\alpha, \alpha)\,\alpha^\vee = 12 \cdot 2\varepsilon_2 = 24\varepsilon_2 = 2\Pi(\alpha)$. For $\alpha = \varepsilon_1 - \varepsilon_2$, $B(\alpha, \alpha)\,\alpha^\vee = 24\alpha = 2\Pi(\alpha)$.

**Example (Determinants of Cartan matrices).** For the Cartan matrices of Section 2, $\det A$ is $4 - 1 = 3$ for $A_2$, $4 - 2 = 2$ for $B_2$ and $4 - 3 = 1$ for $G_2$. All are nonzero, as the proposition predicts. For $B_2$ with $d = (24, 12)$, $A\,\operatorname{diag}(d) = \begin{pmatrix} 48 & -24 \\ -24 & 24 \end{pmatrix}$, which is $2G$ with $G_{12} = B(\varepsilon_1 - \varepsilon_2, \varepsilon_2) = -12$.

**Counterexample (Induction needs irreducibility).** In $A_1 \times A_1$ with base $\{\varepsilon_1, \varepsilon_2\}$, the Cartan matrix is $\operatorname{diag}(2, 2)$. The property $p(j)$: "$j$ is the first simple root" holds at the first root, and the step condition holds because $A_{21} = 0$. But $p$ fails at the second root. The system is not irreducible, so the proposition does not apply.

**Counterexample (Roots that do not span).** Take $M = \mathbb{Q}^2$, roots $\pm\varepsilon_1$ and coroots $\pm 2\varepsilon_1^*$. Then $B(x, y) = 2 \cdot (2x_1)(2y_1) = 8x_1 y_1$. The form is degenerate on $M$, with kernel $\mathbb{Q}\varepsilon_2$, but its restriction to $L = \mathbb{Q}\varepsilon_1$ is nondegenerate. Here $M = L \oplus \ker B$, as the proposition says.

**Example (The roots of $G_2$ in coordinates).** Take the coordinates of Section 1, with $\alpha = \varepsilon_1 - \varepsilon_2$ and $\beta = -2\varepsilon_1 + \varepsilon_2 + \varepsilon_3$. Then $\alpha + \beta = -\varepsilon_1 + \varepsilon_3$, $2\alpha + \beta = -\varepsilon_2 + \varepsilon_3$, $3\alpha + \beta = \varepsilon_1 - 2\varepsilon_2 + \varepsilon_3$ and $3\alpha + 2\beta = -\varepsilon_1 - \varepsilon_2 + 2\varepsilon_3$. The first two are short, of square length $2$, and the last two are long, of square length $6$.

### The library around it

::: mathlib
`RootPairing.Base.induction_on_cartanMatrix` · `Mathlib.LinearAlgebra.RootSystem.CartanMatrix`

The proposition, with `[P.IsCrystallographic] [CharZero R] [IsDomain R] [Finite ι] [P.IsReduced] [P.IsIrreducible]` and a predicate `p` on `b.support`. The step hypothesis is `∀ i j, p i → b.cartanMatrix j i ≠ 0 → p j`. The proof uses `Base.forall_mem_support_invtSubmodule_iff` to pass from the simple reflections to all reflections. `Base.cartanMatrix_isIndecomposable` is the matrix form of the result.

<?decl RootPairing.Base.induction_on_cartanMatrix?>
:::

- `RootPairing.rootForm_self_smul_coroot`: `P.RootForm (P.root i) (P.root i) • P.coroot i = 2 • P.Polarization (P.root i)`. The dual form is `corootForm_self_smul_root`.
- `RootPairing.exists_ge_zero_eq_rootForm`: for `x` in `span S (range P.root)`, there is `s` in `S` with $s \geq 0$ and `algebraMap S R s = P.RootForm x x`. It needs `[FaithfulSMul S R]` and an ordered `S`.
- `RootPairing.rootForm_restrict_nondegenerate_of_isAnisotropic`: over a field with `[P.IsAnisotropic]`, the restriction of `P.RootForm` to `P.rootSpan R` is nondegenerate. The decomposition is `isCompl_rootSpan_ker_rootForm`, and `instIsAnisotropicOfIsCrystallographic` covers crystallographic pairings in characteristic $0$.
- `RootPairing.rootForm_restrict_nondegenerate_of_ordered`: the same conclusion over a linearly ordered strict ordered ring. It uses `zero_le_rootForm` and `disjoint_rootSpan_ker_rootForm`.
- `RootPairing.Base.mk'`: `Base.mk' P s hli hsp` is a base with support `s`, for `hli : LinearIndepOn R P.root s` and `hsp` the closure condition for the roots. The coroot conditions come from `linearIndepOn_coroot_iff` and `coroot_mem_or_neg_mem_closure_of_root`.
- `RootPairing.Base.cartanMatrix_nondegenerate`: `b.cartanMatrix.Nondegenerate` for a finite crystallographic root system over a domain of characteristic $0$. It follows from `Base.cartanMatrixIn_nondegenerate`, and `Base.cartanMatrix_mul_diagonal_eq` is the identity $A\,\operatorname{diag}(d) = 2G$.
- `RootPairing.EmbeddedG2.shortRoot`: the root `P.root (short P)`, written $\alpha$.
- `RootPairing.EmbeddedG2.longRoot`: the root `P.root (long P)`, written $\beta$.
- `RootPairing.EmbeddedG2.shortAddLong`: the index `P.reflectionPerm (long P) (short P)`. Its root is `shortAddLongRoot`, and `shortAddLongRoot_eq` gives $\alpha + \beta$.
- `RootPairing.EmbeddedG2.twoShortAddLong`: the index `P.reflectionPerm (short P) (P.reflectionPerm (long P) (short P))`, with root `twoShortAddLongRoot` equal to $2\alpha + \beta$ by `twoShortAddLongRoot_eq`.
- `RootPairing.EmbeddedG2.threeShortAddLong`: the index `P.reflectionPerm (short P) (long P)`, with root `threeShortAddLongRoot` equal to $3\alpha + \beta$ by `threeShortAddLongRoot_eq`.
- `RootPairing.EmbeddedG2.threeShortAddTwoLong`: the index `P.reflectionPerm (long P) (P.reflectionPerm (short P) (long P))`, with root `threeShortAddTwoLongRoot` equal to $3\alpha + 2\beta$ by `threeShortAddTwoLongRoot_eq`. The list `allRoots` has the twelve roots, and `allRoots_nodup` says they are distinct.

Common errors of a learner: The first error is to apply `rootForm_nondegenerate` when the roots do not span; it needs `[P.IsRootSystem]`, and the restricted forms of this section are the right tool. The second error is to expect `shortAddLong` to be a vector; it is an index in `ι`, and the vector is `shortAddLongRoot`. The third error is to forget that `induction_on_cartanMatrix` is about the elements of `b.support`, not about all of `ι`.

### Exercises

1. (A) Show that the root form of $A_2$ is $B(x, y) = 6\,x \cdot y$. Hint: for $x$ with $x_1 + x_2 + x_3 = 0$, $\sum_{i \neq j} (x_i - x_j)^2 = 6\,x \cdot x$.
2. (B) Show that the root form of $G_2$ is $B(x, y) = 8\,x \cdot y$, and check the first lemma for a short and a long root. Hint: a long coroot is $\alpha / 3$, and $x \cdot (3\varepsilon_i - (1, 1, 1)) = 3x_i$.
3. (A) In $A_2$, show that $\Delta = \{\varepsilon_1 - \varepsilon_3, \varepsilon_3 - \varepsilon_2\}$ satisfies the hypotheses of the proposition on bases, and check the coroot conditions directly. Hint: the third positive root is $\varepsilon_1 - \varepsilon_2$, and $\alpha^\vee = \alpha$ in $A_2$.
4. (B) Use the induction on the Cartan matrix to show that the Dynkin diagram of an irreducible system is connected. Hint: let $p(j)$ say that $j$ is in the connected component of a fixed $i$.
5. (B) Let $P$ be a finite root pairing over an ordered ring. Show that $B(\alpha_i, \alpha_i) \geq 4$, and deduce that the hypothesis on the roots in the proposition on $L \oplus \ker B$ holds. Hint: keep only the term $k = i$ of the sum.
6. (B) In an embedded $G_2$, show that $\langle 2\alpha + \beta, \beta^\vee \rangle = 0$, so $s_\beta$ fixes $2\alpha + \beta$. Hint: $2(-1) + 2 = 0$.
7. (C) Give a finite root pairing over $\mathbb{Q}$ whose root form is degenerate on $M$ and whose Cartan matrix for a base of the root span is that of $A_2$. Hint: take the six roots $\varepsilon_i - \varepsilon_j$ in all of $\mathbb{Q}^3$, with the dot product as the pairing and $\alpha^\vee = \alpha$; the kernel of $B$ is $\mathbb{Q}(1, 1, 1)$.

### Notes and history

The canonical form $B$ and the identity $B(\alpha, \alpha)\,\alpha^\vee = 2\Pi(\alpha)$ appear in Bourbaki, *Lie groups and Lie algebras*, Chapter VI, Section 1, and in SGA 3, Exposé XXI, Section 1. The decomposition $M = L \oplus \ker B$ is the reason that Mathlib can treat root pairings whose roots do not span. The induction principle on the Cartan matrix expresses the connectedness of the Dynkin diagram of an irreducible system. In the file `G2`, the indices of the positive roots are defined by reflections so that they are root indices by construction; a planned base `EmbeddedG2.toBase` is still a TODO there.

### Reference

<?reference?>
