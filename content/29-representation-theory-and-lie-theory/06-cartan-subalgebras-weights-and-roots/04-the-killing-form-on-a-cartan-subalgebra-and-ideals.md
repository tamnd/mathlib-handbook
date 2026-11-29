---
title: The Killing form on a Cartan subalgebra and the ideals of a Killing algebra
kind: theory
modules:
  - Mathlib.Algebra.Lie.Weights.Killing
  - Mathlib.Algebra.Lie.Weights.IsSimple
explains:
  E3: []
  E2: [LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra, LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra, LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra, LieAlgebra.IsKilling.isCompl_ker_weight_span_coroot, LieAlgebra.IsKilling.lieIdeal_eq_inf_cartan_sup_biSup_rootSpace, LieIdeal.rootSpan, LieIdeal.toInvtRootSubmodule, LieAlgebra.IsKilling.invtSubmoduleToLieIdeal, LieAlgebra.IsKilling.lieIdealOrderIso]
  E1: auto
lower:
  LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra: "a short consequence of the Fitting decomposition LieModule.isCompl_genWeightSpace_zero_posFittingComp and the invariance of the Killing form"
  LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra: "a consequence of LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra through LieModule.isLieAbelian_of_ker_traceForm_eq_bot"
  LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra: "the Jordan Chevalley decomposition with the inner derivations of LieDerivation.IsKilling.exists_eq_ad, in a proof of a few steps"
  LieAlgebra.IsKilling.isCompl_ker_weight_span_coroot: "linear algebra on H from the value of a root on its coroot, LieAlgebra.IsKilling.root_apply_coroot"
  LieAlgebra.IsKilling.lieIdeal_eq_inf_cartan_sup_biSup_rootSpace: "the weight space decomposition of an ideal as an H-module, with LieAlgebra.IsKilling.finrank_rootSpace_eq_one"
  LieIdeal.rootSpan: "the span of LieIdeal.rootSet, a definition used in the order isomorphism LieAlgebra.IsKilling.lieIdealOrderIso"
  LieIdeal.toInvtRootSubmodule: "LieIdeal.rootSpan bundled with its invariance LieIdeal.rootSpan_mem_invtRootSubmodule"
  LieAlgebra.IsKilling.invtSubmoduleToLieIdeal: "the inverse map of LieAlgebra.IsKilling.lieIdealOrderIso, the ideal of Step 2 of LieAlgebra.IsKilling.isSimple_iff_isIrreducible"
  LieAlgebra.IsKilling.lieIdealOrderIso: "the proof of LieAlgebra.IsKilling.isSimple_iff_isIrreducible written as an order isomorphism, with the inverse given by LieAlgebra.IsKilling.invtSubmoduleToLieIdeal"
families: []
requires: [V07.C05, V07.C06, V08.C05, V29.C04, V29.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Killing form on a Cartan subalgebra and the ideals of a Killing algebra

### Overview

Section 2 used three facts about a Cartan subalgebra $H$ of a Killing algebra $L$: the Killing form $\kappa$ is nondegenerate on $H$, $H$ is abelian, and each $\operatorname{ad} h$ with $h \in H$ is semisimple. This section proves them. The first fact follows from the Fitting decomposition $L = H \oplus L^{+}$ of Section 3 and the invariance of $\kappa$. The second follows from the first by a trace argument on a nilpotent Lie algebra. The third follows from the Jordan-Chevalley decomposition and the theorem of Chapter 5 that every derivation of a Killing algebra is inner.

The second half of the section is about ideals. An ideal $I$ of $L$ is stable under $H$, so it is the sum of $I \cap H$ and the root spaces that it contains. The roots of these root spaces span a subspace of $H^*$ that is invariant under all reflections. This gives an order isomorphism between the ideals of $L$ and the invariant subspaces of $H^*$. It is the full form of the theorem of Section 2 that $L$ is simple if and only if its root system is irreducible.

Throughout, $K$ is a field, $L$ is a finite dimensional Lie algebra over $K$ with nondegenerate Killing form, and $H$ is a Cartan subalgebra. From the third fact on, $K$ is also perfect and $H$ splits, and in the second half $K$ has characteristic $0$, as in Section 2. The first two facts hold over more general rings, and the library states them so.

### Definitions

**Definition (Root span of an ideal).** For an ideal $I$ of $L$, let $\Phi_I$ be its root set: the nonzero roots $\alpha$ with $L_\alpha \subseteq I$. The *root span* of $I$ is the subspace of $H^*$ spanned by $\Phi_I$.

**Definition (Invariant subspace).** A subspace $V$ of $H^*$ is *invariant* if $s_\alpha(V) \subseteq V$ for every nonzero root $\alpha$, where $s_\alpha(\beta) = \beta - \beta(h_\alpha)\alpha$ is the reflection of Section 2. The invariant subspaces form a lattice, ordered by inclusion.

**Definition (Ideal of an invariant subspace).** For an invariant subspace $V$ of $H^*$, let $I(V)$ be the sum of the subspaces $L_\alpha + L_{-\alpha} + K h_\alpha$ over the nonzero roots $\alpha \in V$. Each summand is the $\mathfrak{sl}_2$ subalgebra of the root $\alpha$.

### Theorems and proofs

**Proposition (Nondegeneracy on a Cartan subalgebra).** Let $L$ be a Lie algebra over a commutative ring $R$, Noetherian and Artinian as an $R$-module, with nondegenerate Killing form, and let $H$ be a Cartan subalgebra. Then the restriction of $\kappa$ to $H$ is nondegenerate.

*Proof.* By the Fitting decomposition of Section 3 for the $H$-module $L$, $L = L_0 \oplus L^{+}$, and $L_0 = H$ by Section 1. Let $x \in H$ and $y \in L^{+}$. Then $y$ lies in every term $C^k L$ of the lower central series of the $H$-module $L$, so it is a sum of brackets $[h_1, [h_2, \ldots, [h_k, z]]]$ with $h_i \in H$. Invariance gives $\kappa(x, [h_1, w]) = \kappa([x, h_1], w)$, so $\kappa(x, y)$ is a sum of terms $\pm \kappa([[x, h_1], \ldots, h_k], z)$, and these vanish when $k$ exceeds the nilpotency class of $H$. So an $x \in H$ orthogonal to $H$ is orthogonal to $H \oplus L^{+} = L$, and $x = 0$. $\square$

::: mathlib
`LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra` · `Mathlib.Algebra.Lie.Weights.Killing`

`ker_restrict_eq_bot_of_isCartanSubalgebra R L H` states `LinearMap.ker ((killingForm R L).restrict H) = ⊥`, under `[IsKilling R L]`, `[IsNoetherian R L]` and `[IsArtinian R L]`. The orthogonality of $H$ and $L^{+}$ is `killingForm_eq_zero_of_mem_zeroRoot_mem_posFitting`, and `LieAlgebra.IsKilling.traceForm_cartan_nondegenerate` is the same fact for the trace form of the $H$-module $L$.

<?decl LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra?>
:::

**Proposition (A Cartan subalgebra is abelian).** Under the hypotheses of the last proposition, with $R$ a principal ideal domain, $H$ is abelian.

*Proof.* Let $z \in [H, H]$ be central in $H$, and $x \in H$. After an extension of scalars to an algebraically closed field, $L$ is the sum of the generalized eigenspaces of $\operatorname{ad} x$, and each is an $H$-submodule because $H$ is nilpotent. On each one, $\operatorname{ad} z$ has trace $0$ because $z$ is a sum of brackets, and $\operatorname{ad} x = \mu + N$ with $N$ nilpotent and commuting with $\operatorname{ad} z$, so the trace of $\operatorname{ad} x \operatorname{ad} z$ is $\mu \cdot 0 + 0 = 0$. So $\kappa(x, z) = 0$ for all $x \in H$, and $z = 0$ by the last proposition. Thus $[H, H]$ meets the center of $H$ only in $0$, and since a nonzero ideal of a nilpotent Lie algebra meets its center, $[H, H] = 0$. $\square$

::: mathlib
`LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra` · `Mathlib.Algebra.Lie.Weights.Killing`

This instance gives `IsLieAbelian H` for a Cartan subalgebra of a Killing algebra, over a principal ideal domain with `[IsArtinian R L]`. It applies `LieModule.isLieAbelian_of_ker_traceForm_eq_bot`, and the trace argument of the proof is `LieModule.lowerCentralSeries_one_inf_center_le_ker_traceForm`.

<?decl LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra?>
:::

**Proposition (Elements of a Cartan subalgebra are semisimple).** Let $K$ be perfect and let $H$ split. Then $\operatorname{ad} x$ is semisimple for each $x \in H$.

*Proof.* By the Jordan-Chevalley decomposition of Volume 7, Chapter 5, $\operatorname{ad} x = S + N$ with $S$ semisimple, $N$ nilpotent, and $S$ a polynomial in $\operatorname{ad} x$. On a root space $L_\alpha$, $\operatorname{ad} x - \alpha(x)$ is nilpotent, so $S$ acts on $L_\alpha$ as the scalar $\alpha(x)$. Since $[L_\alpha, L_\beta] \subseteq L_{\alpha + \beta}$, $S$ is a derivation of $L$, so $S = \operatorname{ad} y$ for some $y \in L$ by Chapter 5. Then $[y, H] = S(L_0) = 0$, so $y$ normalizes $H$, and $y \in H$. Now $x - y \in H$ and $\operatorname{ad}(x - y) = N$ is nilpotent and commutes with $\operatorname{ad} h$ for $h \in H$, since $H$ is abelian, so $\kappa(x - y, H) = 0$ and $x = y$, which makes $\operatorname{ad} x = S$ semisimple. $\square$

::: mathlib
`LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra` · `Mathlib.Algebra.Lie.Weights.Killing`

For `hx : x ∈ H`, `isSemisimple_ad_of_mem_isCartanSubalgebra hx` states `(ad K L x).IsSemisimple`, under `[PerfectField K]` and `[IsTriangularizable K H L]`. The decomposition is `Module.End.exists_isNilpotent_isSemisimple`, and the inner derivation is `LieDerivation.IsKilling.exists_eq_ad`.

<?decl LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra?>
:::

So each $h \in H$ acts on $L_\alpha$ by the scalar $\alpha(h)$, and not only with the generalized eigenvalue $\alpha(h)$. From here on, $K$ has characteristic $0$.

**Proposition (A root and its coroot split $H$).** For each root $\alpha$, $H = \ker \alpha \oplus K h_\alpha$.

*Proof.* If $\alpha = 0$, then $\ker \alpha = H$ and $h_\alpha = 0$. If $\alpha \neq 0$, then $\alpha(h_\alpha) = 2 \neq 0$ by Section 2, so $h_\alpha \notin \ker \alpha$, and $\ker \alpha$ has codimension $1$ in $H$. A hyperplane and a line outside it are complements. $\square$

::: mathlib
`LieAlgebra.IsKilling.isCompl_ker_weight_span_coroot` · `Mathlib.Algebra.Lie.Weights.Killing`

For a weight `α : Weight K H L`, `isCompl_ker_weight_span_coroot α` states `IsCompl α.ker (K ∙ coroot α)`. The case $\alpha = 0$ uses `LieAlgebra.IsKilling.coroot_eq_zero_iff`, and the other case uses `LieAlgebra.IsKilling.root_apply_coroot`.

<?decl LieAlgebra.IsKilling.isCompl_ker_weight_span_coroot?>
:::

**Proposition (Decomposition of an ideal).** Each ideal $I$ of $L$ is the sum $I = (I \cap H) \oplus \bigoplus_{\alpha \in \Phi_I} L_\alpha$.

*Proof.* The ideal $I$ is an $H$-submodule of $L$, and $L$ is the sum of its root spaces, so $I$ is the sum of the spaces $I \cap L_\alpha$: the projection of $L$ onto $L_\alpha$ is a polynomial in the commuting maps $\operatorname{ad} h$, and it maps $I$ into $I$. For $\alpha = 0$ this space is $I \cap H$. For $\alpha \neq 0$, $L_\alpha$ is a line by Section 2, so $I \cap L_\alpha$ is $0$ or $L_\alpha$, and it is $L_\alpha$ exactly when $\alpha \in \Phi_I$. $\square$

::: mathlib
`LieAlgebra.IsKilling.lieIdeal_eq_inf_cartan_sup_biSup_rootSpace` · `Mathlib.Algebra.Lie.Weights.Killing`

For `I : LieIdeal K L`, the lemma states that `I.restr H` equals `(I.restr H ⊓ H.toLieSubmodule) ⊔ ⨆ (α : H.root) (_ : rootSpace H α.val ≤ I.restr H), rootSpace H α.val`. Here `I.restr H` is `I` as an `H`-submodule of `L`, and the supremum is over the root set `LieIdeal.rootSet` of Section 2.

<?decl LieAlgebra.IsKilling.lieIdeal_eq_inf_cartan_sup_biSup_rootSpace?>
:::

**Lemma (Roots inside and outside an ideal).** Let $I$ be an ideal, $\alpha \in \Phi_I$ and $\beta$ a nonzero root. Then $L_{-\alpha} \subseteq I$ and $h_\alpha \in I$. If $\beta \notin \Phi_I$, then $\beta(h_\alpha) = \alpha(h_\beta) = 0$.

*Proof.* Section 2 gives $[L_\alpha, L_{-\alpha}] = K h_\alpha$, so $h_\alpha \in I$, and then $L_{-\alpha} = [h_\alpha, L_{-\alpha}] \subseteq I$. If $\beta(h_\alpha) \neq 0$, then $L_\beta = [h_\alpha, L_\beta] \subseteq I$, so $\beta \in \Phi_I$. The numbers $\beta(h_\alpha)$ and $\alpha(h_\beta)$ are nonzero multiples of $\kappa(t_\alpha, t_\beta)$, so they vanish together. $\square$

**Proposition (The root span is invariant).** For each ideal $I$, the root span of $I$ is an invariant subspace of $H^*$, and a nonzero root in the root span of $I$ lies in $\Phi_I$.

*Proof.* Let $\alpha \in \Phi_I$ and $\beta$ a nonzero root. If $\beta \in \Phi_I$, then $s_\beta(\alpha) = \alpha - \alpha(h_\beta)\beta$ is in the root span. If not, $\alpha(h_\beta) = 0$ by the lemma, and $s_\beta(\alpha) = \alpha$. By linearity, $s_\beta$ maps the root span into itself. Now let $\beta \notin \Phi_I$ be a nonzero root in the root span. By the lemma, $\kappa(t_\alpha, t_\beta) = 0$ for all $\alpha \in \Phi_I$, so $\kappa(t_\beta, t_\beta) = \beta(t_\beta) = 0$, against the theorem on $\mathfrak{sl}_2$ triples for roots in Section 2. $\square$

::: mathlib
`LieIdeal.rootSpan` · `Mathlib.Algebra.Lie.Weights.IsSimple`

`I.rootSpan : Submodule K (Dual K H)` is the span of the images of `I.rootSet` in the dual. `LieIdeal.rootSpan_mem_invtRootSubmodule` is the invariance, `LieIdeal.mem_rootSet_of_mem_rootSpan` the second claim, and `LieIdeal.toInvtRootSubmodule I` bundles `I.rootSpan` as an element of `(rootSystem H).invtRootSubmodule`.

<?decl LieIdeal.rootSpan?>
:::

**Proposition (The ideal of an invariant subspace).** For each invariant subspace $V$ of $H^*$, $I(V)$ is an ideal of $L$, and $\Phi_{I(V)}$ is the set of nonzero roots in $V$.

*Proof.* Let $\alpha \in V$ and $\beta$ be nonzero roots. Section 1 gives $[H, L_{\pm\alpha}] \subseteq L_{\pm\alpha}$, $[H, h_\alpha] = 0$ since $H$ is abelian, and $[L_\beta, h_\alpha] \subseteq L_\beta$. If $\beta \in V$, then $[L_\beta, L_{\pm\alpha}]$ lies in $L_{\beta \pm \alpha}$, which is in $I(V)$ when $\beta \pm \alpha \neq 0$ since $\beta \pm \alpha \in V$, and in $K h_\alpha$ when $\beta \pm \alpha = 0$. If $\beta \notin V$, Step 1 of the theorem on simple algebras in Section 2 gives $[L_\beta, L_{\pm\alpha}] = 0$ and $\beta(h_\alpha) = 0$. Finally $I(V)$ lies in $H \oplus \bigoplus_{\alpha \in V} L_\alpha$, so its root spaces are those of the roots in $V$. $\square$

::: mathlib
`LieAlgebra.IsKilling.invtSubmoduleToLieIdeal` · `Mathlib.Algebra.Lie.Weights.IsSimple`

For `q : Submodule K (Dual K H)` with `hq : ∀ i, q ∈ End.invtSubmodule ((rootSystem H).reflection i)`, `invtSubmoduleToLieIdeal q hq` is the ideal $I(q)$. It is the supremum of `LieAlgebra.IsKilling.sl2SubmoduleOfRoot` over the nonzero weights in `q`.

<?decl LieAlgebra.IsKilling.invtSubmoduleToLieIdeal?>
:::

**Theorem (Ideals and invariant subspaces).** The maps $I \mapsto \operatorname{span} \Phi_I$ and $V \mapsto I(V)$ are inverse order isomorphisms between the lattice of ideals of $L$ and the lattice of invariant subspaces of $H^*$.

*Proof.* Both maps preserve inclusion. Step 1: for $v \in V$ and a nonzero root $\beta \notin V$, $v - s_\beta(v) = v(h_\beta)\beta$ lies in $V$, so $v(h_\beta) = 0$. Transport $\kappa$ to $H^*$ by $\alpha \mapsto t_\alpha$; it is nondegenerate there by the first proposition. Then $V$ is orthogonal to the span $B$ of the roots outside $V$, the span $A \subseteq V$ of the roots in $V$ satisfies $A + B = H^*$, and so $V = A$; with the last proposition, $\operatorname{span} \Phi_{I(V)} = V$. Step 2: $I(\operatorname{span} \Phi_I) \subseteq I$ by the lemma and the last two propositions, and for the other inclusion, the decomposition of $I$ leaves $I \cap H$. An $h \in I \cap H$ satisfies $\beta(h) = 0$ for $\beta \notin \Phi_I$, since $[h, L_\beta] \subseteq I \cap L_\beta = 0$, so the argument of Step 1, with the lemma in place of the invariance, puts $h$ in the span of the $h_\alpha$ with $\alpha \in \Phi_I$. $\square$

::: mathlib
`LieAlgebra.IsKilling.lieIdealOrderIso` · `Mathlib.Algebra.Lie.Weights.IsSimple`

`lieIdealOrderIso H : LieIdeal K L ≃o (rootSystem H).invtRootSubmodule` has `LieIdeal.toInvtRootSubmodule` as its forward map and `LieAlgebra.IsKilling.invtSubmoduleToLieIdeal` as its inverse. The two halves of the proof are `LieAlgebra.IsKilling.lieIdealOrderIso_left_inv` and `LieAlgebra.IsKilling.lieIdealOrderIso_right_inv`, and the step on $I \cap H$ is `LieIdeal.restr_inf_cartan_eq_biSup_corootSubmodule`.

<?decl LieAlgebra.IsKilling.lieIdealOrderIso?>
:::

**Corollary (Simple algebras).** Let $L \neq 0$. Then $L$ is simple if and only if $0$ and $H^*$ are the only invariant subspaces, that is, if and only if the root system is irreducible.

*Proof.* The ideal $0$ has the root span $0$, and the ideal $L$ has the root span $H^*$ because the roots span $H^*$. An order isomorphism is a bijection, so $L$ has exactly two ideals if and only if $H^*$ has exactly two invariant subspaces. $\square$

### Examples

**Example (sl2).** Let $L = \mathfrak{sl}_2$ with $H = K h$. Then $\operatorname{ad} h$ has the eigenvalues $2, 0, -2$ on $e, h, f$, so $\kappa(h, h) = 8 \neq 0$ and $\kappa$ is nondegenerate on $H$. The map $\operatorname{ad} h$ is diagonal, so it is semisimple, as the third proposition says. The roots are $\pm\alpha$ with $\alpha(h) = 2$, $h_\alpha = h$, and $\ker \alpha = 0$, so $H = \ker \alpha \oplus K h_\alpha$ holds trivially. Since $\dim H^* = 1$, the invariant subspaces are $0$ and $H^*$, and they match the ideals $0$ and $L$.

**Example (A product of two copies of sl2).** Let $L = \mathfrak{sl}_2 \times \mathfrak{sl}_2$ with $H = K h_1 \oplus K h_2$. The roots are $\pm\alpha$ and $\pm\beta$ with $\alpha(h_1) = 2$, $\alpha(h_2) = 0$, $\beta(h_1) = 0$ and $\beta(h_2) = 2$. The invariant subspaces of $H^*$ are $0$, $K\alpha$, $K\beta$ and $H^*$. The line $K(\alpha + \beta)$ is not invariant, since $s_\alpha(\alpha + \beta) = \beta - \alpha$. The four ideals are $0$, $\mathfrak{sl}_2 \times 0$, $0 \times \mathfrak{sl}_2$ and $L$. For $I = \mathfrak{sl}_2 \times 0$, $\Phi_I = \{\pm\alpha\}$ and $I \cap H = K h_1$, as the decomposition of an ideal says.

**Example (The Killing form of gl2 on its diagonal).** Let $L = \mathfrak{gl}_2$ and let $H$ be the diagonal matrices, a Cartan subalgebra. For $D = \operatorname{diag}(a, b)$, $\operatorname{ad} D$ has the eigenvalues $0, 0, a - b, b - a$. So $\kappa(D, D') = 2(a - b)(c - d)$ for $D' = \operatorname{diag}(c, d)$, and the identity matrix is in the kernel of $\kappa$ on $H$. The first proposition does not apply, because the Killing form of $\mathfrak{gl}_2$ is degenerate.

**Counterexample (The Heisenberg algebra).** Let $L$ have the basis $x, y, z$ with $[x, y] = z$ and $z$ central. Then $L$ is nilpotent, so $H = L$ is a Cartan subalgebra, and it is not abelian. Each $\operatorname{ad} u$ is nilpotent, and each product $\operatorname{ad} u \operatorname{ad} v$ maps $L$ into $K z$ and $z$ to $0$, so $\kappa = 0$. Without a nondegenerate Killing form, a Cartan subalgebra need not be abelian, and $\operatorname{ad} x$ with $x \in H$ need not be semisimple.

### The library around it

The first three propositions are in `Mathlib.Algebra.Lie.Weights.Killing`, before the root theory of Section 2, because Section 2 needs them. The first two are stated over a ring: `LieAlgebra.IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra` needs `[IsNoetherian R L]` and `[IsArtinian R L]`, and `LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra` needs a principal ideal domain. The identification of $H$ with $H^*$ is `LieAlgebra.IsKilling.cartanEquivDual`, which uses the nondegeneracy on $H$.

The lattice of invariant subspaces is `RootPairing.invtRootSubmodule` of Chapter 7, the subspaces of the weight space of a root pairing that every reflection maps into themselves. `RootPairing.isIrreducible_iff_invtRootSubmodule` is the form of irreducibility that the corollary uses. In `Mathlib.Algebra.Lie.Weights.IsSimple`, `LieIdeal.restr_eq_iSup_sl2SubmoduleOfRoot` writes an ideal as the sum of the $\mathfrak{sl}_2$ subalgebras of its roots and its part in $H$, and `LieAlgebra.IsKilling.isSimple_iff_isIrreducible` of Section 2 is the corollary.

Common errors of a learner: The first error is to use `LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra` without `[PerfectField K]` and `[IsTriangularizable K H L]`; over a field that is not perfect, the Jordan-Chevalley decomposition can fail. The second error is to expect `LieIdeal.rootSpan` to contain the zero root; the root set has only roots in `H.root`, the nonzero ones. The third error is to think that `LieAlgebra.IsKilling.lieIdealOrderIso` maps an ideal to a subspace of `H`; its values are subspaces of `Dual K H`.

### Exercises

1. (A) Compute the Killing form of $\mathfrak{gl}_2$ on its diagonal subalgebra, and find its kernel.
2. (A) For $L = \mathfrak{sl}_2 \times \mathfrak{sl}_2$, list the invariant subspaces of $H^*$, and show that no line other than $K\alpha$ and $K\beta$ is invariant.
3. (B) For the Heisenberg algebra, show that $\kappa = 0$, and find an $x \in L$ such that $\operatorname{ad} x$ is not semisimple.
4. (B) For $L = \mathfrak{sl}_3$, show that $0$ and $H^*$ are the only invariant subspaces of $H^*$. Deduce that $\mathfrak{sl}_3$ is simple.
5. (B) Let $I$ be an ideal of a Killing algebra and $I^{\perp}$ its orthogonal for $\kappa$. Show that $\Phi_{I^{\perp}}$ is the set of nonzero roots that are not in $\Phi_I$.
6. (B) Show that $\kappa$ is nondegenerate on $H$ directly for $L = \mathfrak{sl}_3$ and $H$ the diagonal matrices of trace $0$, with the formula $\kappa(D, D') = \sum_{i \neq j} (t_i - t_j)(t'_i - t'_j)$.
7. (C) Let $L$ be a Killing algebra and $x \in L$ with $\operatorname{ad} x$ nilpotent and $x$ in a Cartan subalgebra $H$. Show that $x = 0$.

### Notes and history

The facts in the first half are the standard steps from a nondegenerate Killing form to the root space decomposition by semisimple elements, as in the treatments of Humphreys and of Bourbaki. The proof through the Fitting decomposition works over rings, and the proof of semisimplicity through inner derivations avoids the theory of abstract Jordan decompositions. The correspondence between ideals and invariant subspaces refines the decomposition of a semisimple Lie algebra into simple ideals, and the decomposition of a root system into irreducible components.

The Mathlib file `Weights.Killing` (under `Mathlib.Algebra.Lie`) is by Oliver Nash, and `Weights.IsSimple` is by Janos Wolosz, read from their headers.

### Reference

<?reference?>
