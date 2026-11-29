---
title: The Fitting decomposition and products of root spaces
kind: theory
modules:
  - Mathlib.Algebra.Lie.Weights.Basic
  - Mathlib.Algebra.Lie.Weights.Cartan
explains:
  E3: [LieModule.isCompl_genWeightSpace_zero_posFittingComp]
  E2: [LieModule.posFittingCompOf, LieModule.posFittingComp, LieModule.iInf_lowerCentralSeries_eq_posFittingComp, LieModule.iSup_ucs_eq_genWeightSpace_zero, LieAlgebra.rootSpaceWeightSpaceProduct, LieAlgebra.rootSpaceProduct]
  E1: auto
lower:
  LieModule.posFittingCompOf: "the positive Fitting component of one element, the second summand of LieModule.isCompl_genWeightSpaceOf_zero_posFittingCompOf and a step to LieModule.posFittingComp"
  LieModule.posFittingComp: "the second summand of the Fitting decomposition LieModule.isCompl_genWeightSpace_zero_posFittingComp, the sum of the LieModule.posFittingCompOf"
  LieModule.iInf_lowerCentralSeries_eq_posFittingComp: "a step of the proof of LieModule.isCompl_genWeightSpace_zero_posFittingComp: it makes the positive component additive on sums"
  LieModule.iSup_ucs_eq_genWeightSpace_zero: "the dual of LieModule.iInf_lowerCentralSeries_eq_posFittingComp for the upper central series, by Engel's theorem LieModule.isNilpotent_iff_forall'"
  LieAlgebra.rootSpaceWeightSpaceProduct: "the bracket of the theorem LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace, packaged as a map of H-modules on a tensor product"
  LieAlgebra.rootSpaceProduct: "the case M = L of LieAlgebra.rootSpaceWeightSpaceProduct by LieAlgebra.rootSpaceProduct_def, used to define LieAlgebra.zeroRootSubalgebra"
families: []
requires: [V07.C03, V07.C05, V29.C04, V29.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Fitting decomposition and products of root spaces

### Overview

Section 1 splits a module $M$ over a nilpotent Lie algebra $L$ into generalized weight spaces $M_\chi$, under the hypothesis that the action is triangularizable. Without that hypothesis, one part of the splitting survives: the zero weight space $M_0$ has a canonical complement $M^{+}$, the positive Fitting component. The Fitting decomposition $M = M_0 \oplus M^{+}$ holds over any commutative ring, as soon as $M$ is Noetherian and Artinian, for example for a finite dimensional module over a field. For one endomorphism $\varphi$ it is the classical Fitting lemma: $M$ is the direct sum of the vectors killed by a power of $\varphi$ and of the vectors in the image of every power of $\varphi$.

The two summands have descriptions by the central series of Chapter 5. The zero weight space $M_0$ is the union of the upper central series, and the positive component $M^{+}$ is the intersection of the lower central series. So $M_0$ is the largest Lie submodule on which $L$ acts nilpotently, and $M^{+}$ is the smallest Lie submodule with a nilpotent quotient. For a Cartan subalgebra $H$ acting on $L$, the decomposition reads $L = H \oplus L^{+}$, and Section 4 uses it to show that the Killing form is nondegenerate on $H$.

The last part of the section packages the theorem of Section 1 that the bracket adds roots. For a nilpotent subalgebra $H$ of $L$ and an $L$-module $M$, the bracket is a morphism of $H$-modules $L_{\chi_1} \otimes M_{\chi_2} \to M_{\chi_1 + \chi_2}$. The case $M = L$ and $\chi_1 = \chi_2 = 0$ shows that $L_0$ is a subalgebra.

In the whole section $R$ is a commutative ring, $L$ is a Lie algebra over $R$, $M$ is a Lie module over $L$, and $\rho(x)$ is the action of $x$ on $M$. From the Definitions to the end of the Fitting decomposition, $L$ is nilpotent.

### Definitions

**Definition (Positive Fitting component).** For $x \in L$, the positive Fitting component of $x$ is
$$M^{+}(x) = \bigcap_{k \geq 0} \rho(x)^k (M),$$
the set of the vectors that lie in the image of every power of $\rho(x)$. The positive Fitting component of $M$ is the sum $M^{+} = \sum_{x \in L} M^{+}(x)$.

Recall from Section 1 that $M_0(x)$ is the set of the vectors killed by a power of $\rho(x)$, and that $M_0 = \bigcap_x M_0(x)$ is the generalized weight space of the weight $0$. Recall from Chapter 5 the lower central series $C^0 M = M$, $C^{k+1} M = [L, C^k M]$, and from Section 1 the upper central series $Z_0 = 0$, with $Z_{k+1}$ the normalizer of $Z_k$.

**Definition (Product of a root space and a weight space).** Let $H$ be a nilpotent subalgebra of $L$, let $M$ be an $L$-module, seen as an $H$-module, and let $\chi_1, \chi_2, \chi_3 : H \to R$ with $\chi_1 + \chi_2 = \chi_3$. The product is the map
$$L_{\chi_1} \otimes M_{\chi_2} \to M_{\chi_3}, \qquad x \otimes m \mapsto [x, m].$$
For $M = L$ it is the product of root spaces $L_{\chi_1} \otimes L_{\chi_2} \to L_{\chi_3}$.

### Theorems and proofs

The first lemma is the Fitting lemma for one endomorphism. It is a result of module theory, and the proof is short.

**Lemma (Fitting lemma).** Let $\varphi$ be an endomorphism of an $R$-module $M$ that is Noetherian and Artinian. Let $K = \bigcup_k \ker \varphi^k$ and $I = \bigcap_k \varphi^k(M)$. Then $M = K \oplus I$.

*Proof.* The kernels $\ker \varphi^k$ increase, so they are constant from some $k_1$ on, because $M$ is Noetherian. The images $\varphi^k(M)$ decrease, so they are constant from some $k_2$ on, because $M$ is Artinian. Let $n = \max(k_1, k_2)$. Then $K = \ker \varphi^n$ and $I = \varphi^n(M) = \varphi^{2n}(M)$. Let $m \in K \cap I$, so $m = \varphi^n(u)$ and $\varphi^n(m) = 0$. Then $\varphi^{2n}(u) = 0$, so $u \in \ker \varphi^{2n} = \ker \varphi^n$ and $m = 0$. For $m \in M$, $\varphi^n(m) \in \varphi^{2n}(M)$, so $\varphi^n(m) = \varphi^{2n}(u)$ for some $u$. Then $m - \varphi^n(u) \in K$ and $\varphi^n(u) \in I$. $\square$

**Lemma (The positive component is a Lie submodule).** Let $L$ be nilpotent. For each $x \in L$, $M^{+}(x)$ is a Lie submodule of $M$, and so is $M^{+}$.

*Proof.* Let $D = \operatorname{ad} x$. Since $L$ is nilpotent, $D^N = 0$ for some $N$, by the proposition on nilpotent algebras of Chapter 5. The relation $\rho(y) \rho(x) = \rho(x) \rho(y) - \rho(D y)$ gives, by induction on $n$,
$$\rho(y)\, \rho(x)^n = \sum_{i=0}^{n} (-1)^i \binom{n}{i} \rho(x)^{n-i} \rho(D^i y).$$
Let $m \in M^{+}(x)$ and $k \geq 0$, and write $m = \rho(x)^{N + k}(u)$. In the formula with $n = N + k$, the terms with $i \geq N$ vanish, and for $i < N$ the term lies in $\rho(x)^{k}(M)$, since $n - i > k$. So $[y, m] \in \rho(x)^k(M)$ for each $k$. A sum of Lie submodules is a Lie submodule. $\square$

**Lemma (Inside the lower central series).** For each $x \in L$ and each $k$, $M^{+}(x) \subseteq C^k M$. So $M^{+} \subseteq \bigcap_k C^k M$, and $M^{+} = 0$ if $M$ is a nilpotent module.

*Proof.* By induction on $k$, $\rho(x)^k(M) \subseteq C^k M$: the case $k = 0$ is clear, and $\rho(x)^{k+1}(m) = [x, \rho(x)^k(m)] \in [L, C^k M] = C^{k+1} M$. An element of $M^{+}(x)$ lies in $\rho(x)^k(M)$. If $C^k M = 0$ for some $k$, then $M^{+} = 0$. $\square$

Two proofs below use Engel's theorem for modules: a Noetherian $L$-module on which each $x \in L$ acts by a nilpotent endomorphism is a nilpotent module. Chapter 5, Section 1 proves the linear form over a field $K$. For a finite dimensional $M$, the linear form, applied to the image of $L$ in $\mathfrak{gl}(M)$, gives $v \neq 0$ with $[L, v] = 0$, and induction on the dimension gives $C^k(M / K v) = 0$, so $C^k M \subseteq K v$ and $C^{k+1} M = 0$. The library proves the form for Noetherian modules over any commutative ring, as `LieModule.isNilpotent_iff_forall'`.

**Proposition (The positive component and the lower central series).** Let $L$ be nilpotent and $M$ Noetherian and Artinian. Then $\bigcap_k C^k M = M^{+}$.

*Proof.* The lemma gives $M^{+} \subseteq \bigcap_k C^k M$. For the other inclusion, let $F = M^{+}$ and $\pi \colon M \to M / F$. Fix $x \in L$. Since $M$ is Artinian, $\rho(x)^k(M) = \bigcap_j \rho(x)^j(M) = M^{+}(x) \subseteq F$ for some $k$. So $\rho(x)^k$ acts as $0$ on $M / F$. The module $M / F$ is Noetherian, and each $x$ acts on it by a nilpotent endomorphism, so $M / F$ is nilpotent by Engel's theorem for modules: $C^l(M / F) = 0$ for some $l$. Since $\pi$ is a surjective morphism, $\pi(C^l M) = C^l(M / F) = 0$, so $\bigcap_k C^k M \subseteq C^l M \subseteq F$. $\square$

**Proposition (The zero weight space and the upper central series).** Let $L$ be nilpotent and $M$ Noetherian. Then $\bigcup_k Z_k = M_0$.

*Proof.* First, $M_0$ is its own normalizer. Let $m$ satisfy $[x, m] \in M_0$ for all $x$. For each $x$, $\rho(x)^k(\rho(x) m) = 0$ for some $k$, so $m \in M_0(x)$, and $m \in M_0$. Next, $Z_k \subseteq M_0$ by induction: $Z_0 = 0$, and if $Z_k \subseteq M_0$ then $Z_{k+1}$, the normalizer of $Z_k$, lies in the normalizer of $M_0$, which is $M_0$. Conversely, each $x$ acts on the Noetherian module $M_0$ by a nilpotent endomorphism, because the kernels of the powers of $\rho(x)$ on $M_0$ become constant. So $M_0$ is nilpotent by Engel's theorem, with $C^k M_0 = 0$. Downward induction gives $C^{k - j} M_0 \subseteq Z_j$ for $j \leq k$: if $C^{i+1} M_0 \subseteq Z_j$, then $[L, C^i M_0] \subseteq Z_j$ and $C^i M_0 \subseteq Z_{j+1}$. For $j = k$, $M_0 \subseteq Z_k$. $\square$

**Lemma (Behaviour under sums and morphisms).** Let $L$ be nilpotent.

1. A morphism of Lie modules $f \colon N \to M$ maps $N^{+}$ into $M^{+}$.
2. For a Lie submodule $N$ of $M$, the zero weight space of $N$ is $M_0 \cap N$.
3. Let $M$ be Noetherian and Artinian, and let $N_1, N_2$ be Lie submodules with $N_1 + N_2 = M$. Then $M^{+} = N_1^{+} + N_2^{+}$.

*Proof.* For 1, if $n = \rho(x)^k(u_k)$ for each $k$, then $f(n) = \rho(x)^k(f(u_k))$ for each $k$, so $f(N^{+}(x)) \subseteq M^{+}(x)$, and sums go to sums. Part 2 holds because $\rho(x)$ on $N$ is the restriction of $\rho(x)$ on $M$. For 3, $[L, A + B] = [L, A] + [L, B]$ gives $C^k M = C^k N_1 + C^k N_2$ for all $k$. The submodules $N_1$ and $N_2$ are Noetherian and Artinian, so the three lower central series are constant from some $l$ on. By the proposition on the lower central series, $M^{+} = C^l M = C^l N_1 + C^l N_2 = N_1^{+} + N_2^{+}$. $\square$

**Theorem (Fitting decomposition).** Let $L$ be a nilpotent Lie algebra over $R$ and $M$ a Lie module over $L$ that is Noetherian and Artinian as an $R$-module. Then
$$M = M_0 \oplus M^{+},$$
a direct sum of Lie submodules. Here $M_0 = \bigcup_k Z_k$ and $M^{+} = \bigcap_k C^k M$.

::: mathlib
`LieModule.isCompl_genWeightSpace_zero_posFittingComp` · `Mathlib.Algebra.Lie.Weights.Basic`

The statement is `IsCompl (genWeightSpace M 0) (posFittingComp R L M)`, a complement in the lattice of Lie submodules, under `[LieRing.IsNilpotent L]`, `[IsNoetherian R M]` and `[IsArtinian R M]`. The proof is an induction on Lie submodules by `LieSubmodule.wellFoundedLT_of_isArtinian`, with the case of one element `LieModule.isCompl_genWeightSpaceOf_zero_posFittingCompOf`.

<?decl LieModule.isCompl_genWeightSpace_zero_posFittingComp?>
:::

The idea of the proof is this. If some $x$ does not act nilpotently, the Fitting lemma for $\rho(x)$ splits off the summand $M^{+}(x) \neq 0$, and the rest $M_0(x)$ is a smaller module, so induction applies to it. If every $x$ acts nilpotently, then $M$ is a nilpotent module, $M_0 = M$ and $M^{+} = 0$.

*Proof.* The two descriptions of $M_0$ and $M^{+}$ are the two propositions above. The Lie submodules of $M$ satisfy the descending chain condition, because $M$ is Artinian. So it is enough to prove the claim for $M$ under the hypothesis that it holds for every Lie submodule $N \neq M$, seen as a Lie module, which is again Noetherian and Artinian.

Case 1: $M_0(x) = M$ for every $x \in L$. Then $M_0 = M$. For each $x$ the kernels of the powers of $\rho(x)$ are constant from some $k$ on, since $M$ is Noetherian, and their union is $M$, so $\rho(x)^k = 0$. By Engel's theorem for modules, $M$ is nilpotent, and the lemma on the lower central series gives $M^{+} = 0$. So $M = M_0 \oplus 0$.

Case 2: there is $x$ with $N = M_0(x) \neq M$. Let $P = M^{+}(x)$. By the Lemma on weight spaces of Section 1 and the lemma above, $N$ and $P$ are Lie submodules, and the Fitting lemma for $\rho(x)$ gives $M = N \oplus P$. By the hypothesis of induction, $N = N_0 \oplus N^{+}$.

Step 1: $N_0 = M_0$. By part 2 of the lemma on sums, $N_0 = M_0 \cap N$, and $M_0 \subseteq M_0(x) = N$.

Step 2: $M^{+} = N^{+} + P$. The inclusion of $N$ in $M$ maps $N^{+}$ into $M^{+}$ by part 1 of the lemma, and $P = M^{+}(x) \subseteq M^{+}$. Conversely, part 3 of the lemma with $N_1 = N$ and $N_2 = P$ gives $M^{+} = N^{+} + P^{+} \subseteq N^{+} + P$.

Step 3: the sum is direct. First, $M = N + P = M_0 + N^{+} + P = M_0 + M^{+}$. Next, let $m \in M_0 \cap M^{+}$ and write $m = a + b$ with $a \in N^{+}$ and $b \in P$. Since $m$ and $a$ lie in $N$, $b = m - a \in N \cap P = 0$. So $m = a \in N_0 \cap N^{+} = 0$. Hence $M = M_0 \oplus M^{+}$. $\square$

**Proposition (The bracket as a product of weight spaces).** Let $H$ be a nilpotent subalgebra of $L$, $M$ an $L$-module and $\chi_1 + \chi_2 = \chi_3$. The product $x \otimes m \mapsto [x, m]$ is a well defined morphism of $H$-modules $L_{\chi_1} \otimes M_{\chi_2} \to M_{\chi_3}$, where $H$ acts on the tensor product by $[h, x \otimes m] = [h, x] \otimes m + x \otimes [h, m]$. In particular $L_0$ is a subalgebra of $L$.

*Proof.* By the theorem of Section 1 that the bracket adds roots, $[x, m] \in M_{\chi_1 + \chi_2} = M_{\chi_3}$. The bracket is bilinear, so it factors through the tensor product. For $h \in H$, the Leibniz rule gives $[h, [x, m]] = [[h, x], m] + [x, [h, m]]$, which is the action of $h$ on $x \otimes m$, followed by the product. For the last claim take $M = L$ and $\chi_1 = \chi_2 = \chi_3 = 0$: then $[x, y] \in L_0$ for $x, y \in L_0$. $\square$

### Examples

**Example (One endomorphism).** Let $K$ be a field of characteristic not $2$, $L = K x$ the abelian Lie algebra of dimension $1$, and $M = K^3$ with
$$\rho(x) = A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 2 \end{pmatrix}.$$
Then $A e_1 = 0$, $A e_2 = e_1$ and $A e_3 = 2 e_3$. So $\ker A^2 = K e_1 + K e_2 = M_0$. The images are $A(M) = K e_1 + K e_3$ and $A^2(M) = K e_3 = A^k(M)$ for $k \geq 2$, so $M^{+} = K e_3$. The decomposition is $K^3 = (K e_1 + K e_2) \oplus K e_3$. The lower central series is $C^1 M = A(M)$ and $C^k M = K e_3$ for $k \geq 2$, and the upper central series is $Z_1 = K e_1$ and $Z_k = K e_1 + K e_2$ for $k \geq 2$, as the two propositions state.

**Example (A Cartan subalgebra acting on L).** Let $K$ have characteristic not $2$, $L = \mathfrak{sl}_2(K)$ with the basis $e, h, f$, and $H = K h$. Then $\operatorname{ad} h$ has the matrix $\operatorname{diag}(2, 0, -2)$ in this basis. So $L_0 = K h = H$, and the images of the powers of $\operatorname{ad} h$ are all $K e + K f$. The Fitting decomposition of the $H$-module $L$ is $L = H \oplus (K e + K f)$, the sum of $H$ and the nonzero root spaces. The product of root spaces $L_\alpha \otimes L_{-\alpha} \to L_0$ sends $e \otimes f$ to $[e, f] = h$.

**Example (The algebra with $[x, y] = y$).** Let $L$ have the basis $x, y$ with $[x, y] = y$, and $H = K x$. On $L$, $\operatorname{ad} x$ has the matrix $\operatorname{diag}(0, 1)$. So $L_0 = K x = H$ and $L^{+} = K y$. As an $H$-module, $C^1 L = [H, L] = K y$ and $C^k L = K y$ for all $k \geq 1$, and the root space $L_\alpha$ with $\alpha(x) = 1$ is $K y$.

**Counterexample (The Artinian hypothesis is needed).** Let $R = \mathbb{Z}$, $L = \mathbb{Z} x$ abelian and $M = \mathbb{Z}$ with $\rho(x)$ the multiplication by $2$. The module $M$ is Noetherian but not Artinian. No power of $2$ kills a nonzero integer, so $M_0 = 0$, and $\bigcap_k 2^k \mathbb{Z} = 0$, so $M^{+} = 0$. Then $M_0 \oplus M^{+} = 0 \neq M$.

### The library around it

::: mathlib
`LieModule.posFittingComp` · `Mathlib.Algebra.Lie.Weights.Basic`

`LieModule.posFittingCompOf R M x` is the Lie submodule with underlying submodule `⨅ k, LinearMap.range (toEnd R L M x ^ k)`, and `LieModule.mem_posFittingCompOf` unfolds it. `LieModule.posFittingComp R L M` is `⨆ x, posFittingCompOf R M x`. The lemma on the lower central series is `LieModule.posFittingCompOf_le_lowerCentralSeries`, with `LieModule.posFittingComp_le_iInf_lowerCentralSeries` and `LieModule.posFittingComp_eq_bot_of_isNilpotent`.

<?decl LieModule.posFittingComp?>
:::

The two descriptions of the summands are `LieModule.iInf_lowerCentralSeries_eq_posFittingComp`, under `[IsNoetherian R M]` and `[IsArtinian R M]`, and `LieModule.iSup_ucs_eq_genWeightSpace_zero`, under `[IsNoetherian R M]` only. Its easy half `LieModule.iSup_ucs_le_genWeightSpace_zero` needs no hypothesis, and it uses `LieModule.genWeightSpace_zero_normalizer_eq_self` and `LieSubmodule.ucs_le_of_normalizer_eq_self`. The other half uses `LieSubmodule.isNilpotent_iff_exists_self_le_ucs`. The lemma on sums and morphisms is `LieModule.map_posFittingComp_le`, `LieModule.map_genWeightSpace_eq_of_injective` and `LieModule.posFittingComp_map_incl_sup_of_codisjoint`. The Fitting lemma for one endomorphism is `LinearMap.isCompl_iSup_ker_pow_iInf_range_pow` in `Mathlib.RingTheory.Artinian.Module`.

::: mathlib
`LieAlgebra.rootSpaceWeightSpaceProduct` · `Mathlib.Algebra.Lie.Weights.Cartan`

`rootSpaceWeightSpaceProduct R L H M χ₁ χ₂ χ₃ hχ` is a morphism of Lie modules over `H` from `rootSpace H χ₁ ⊗[R] genWeightSpace M χ₂` to `genWeightSpace M χ₃`, for `hχ : χ₁ + χ₂ = χ₃`, and `LieAlgebra.coe_rootSpaceWeightSpaceProduct_tmul` states that it sends `x ⊗ₜ m` to `⁅x, m⁆`. `LieAlgebra.rootSpaceProduct` is the case `M = L`, by `LieAlgebra.rootSpaceProduct_def`, with `LieAlgebra.rootSpaceProduct_tmul`.

<?decl LieAlgebra.rootSpaceWeightSpaceProduct?>
:::

The subalgebra `LieAlgebra.zeroRootSubalgebra R L H` is built from `rootSpaceProduct R L H 0 0 0`, as in the last claim of the proposition. In Section 4, `killingForm_eq_zero_of_mem_zeroRoot_mem_posFitting` applies the Fitting decomposition of the `H`-module `L`.

Common errors of a learner: The first error is to expect `LieModule.posFittingComp` to be a complement without hypotheses; the definition needs only `[LieRing.IsNilpotent L]`, but the Fitting decomposition needs `M` Noetherian and Artinian, and the counterexample shows why. The second error is to confuse `posFittingCompOf R M x`, for one element, with `posFittingComp R L M`, the sum over all elements; the arguments are also different. The third error is to look for the Fitting decomposition as a direct sum; Mathlib states it as `IsCompl` in the lattice of Lie submodules.

### Exercises

1. (A) Let $L = K x$ act on $M = K^2$ by a nilpotent matrix $A \neq 0$. Find $M_0$, $M^{+}$, the lower central series and the upper central series.
2. (A) Let $L = K x$ act on $M = K^n$ by an invertible matrix. Show that $M_0 = 0$ and $M^{+} = M$.
3. (B) Let $L$ be nilpotent and $M$ finite dimensional over a field. Show that $M^{+} = 0$ if and only if $M$ is a nilpotent module, and that $M_0 = 0$ if and only if $[L, M] = M$.
4. (B) Let $L$ be nilpotent and $M$ Noetherian and Artinian. Show that the decomposition $M = M_0 \oplus M^{+}$ is unique in this sense: if $M = A \oplus B$ with Lie submodules $A, B$, $A$ nilpotent and $C^1 B = B$, then $A = M_0$ and $B = M^{+}$.
5. (B) For the example of one endomorphism, change the entry $2$ to $0$. Compute the new $M_0$ and $M^{+}$, and check the theorem.
6. (B) Let $H$ be a nilpotent subalgebra of $L$. Show that $[L_\alpha, L_\beta] \subseteq L_{\alpha + \beta}$ gives $[L_0, L_\alpha] \subseteq L_\alpha$, so each root space is an $L_0$-module.
7. (C) Let $R = \mathbb{Z}$, $L = \mathbb{Z} x$ and $M = \mathbb{Z} / 12 \mathbb{Z}$ with $\rho(x)$ the multiplication by $2$. Find $M_0$ and $M^{+}$, and check the Fitting decomposition.

### Notes and history

The decomposition of a module of finite length under one endomorphism into a nilpotent part and an invertible part carries the name of Hans Fitting, and it is the step in the proof of the theorem of Krull, Remak and Schmidt. The form for a nilpotent Lie algebra acting on a module is in the treatment of Cartan subalgebras by Bourbaki, which the Mathlib file cites. It replaces the full weight space decomposition when the action is not triangularizable, for example over a field that is not algebraically closed.

The Mathlib files `Weights.Basic` and `Weights.Cartan` (under `Mathlib.Algebra.Lie`) are by Oliver Nash, read from their headers.

### Reference

<?reference?>
