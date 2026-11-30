---
title: Adic topologies and filtrations
kind: theory
modules:
  - Mathlib.RingTheory.Filtration
  - Mathlib.RingTheory.ReesAlgebra
  - Mathlib.RingTheory.IdealFilter.Basic
  - Mathlib.RingTheory.IdealFilter.Topology
explains:
  E3: [Ideal.Filtration, Ideal.Filtration.Stable, Ideal.exists_pow_inf_eq_pow_smul, Ideal.iInf_pow_smul_eq_bot_of_le_jacobson, Ideal.mem_iInf_smul_pow_eq_bot_iff, reesAlgebra]
  E2: [Ideal.stableFiltration, Ideal.Filtration.N, Ideal.Filtration.Stable.exists_pow_smul_eq, Ideal.Filtration.Stable.of_le, Ideal.Filtration.submodule, Ideal.Filtration.submodule_fg_iff_stable, Ideal.Filtration.Stable.inter_right, Ideal.iInf_pow_eq_bot_of_isLocalRing, Ideal.iInf_pow_eq_bot_of_isDomain, Ideal.Filtration.Stable.bounded_difference, adjoin_monomial_eq_reesAlgebra, reesAlgebra.fg, IdealFilter.IsTorsionElem, IdealFilter.gabrielComposition, IdealFilter.isGabriel_iff, IdealFilter.IsTorsion]
  E1: auto
lower:
  adjoin_monomial_eq_reesAlgebra: "the API of the definition reesAlgebra: it gives generators of degree one, the step to reesAlgebra.fg"
  reesAlgebra.fg: "a finiteness property of reesAlgebra, the step to the Noetherian Rees algebra in the proof of Ideal.exists_pow_inf_eq_pow_smul"
  IdealFilter.IsTorsionElem: "a supporting notion of the theory of ideal filters, used only to define IdealFilter.gabrielComposition"
  IdealFilter.gabrielComposition: "a construction on ideal filters that the handbook uses only to state IdealFilter.isGabriel_iff"
  IdealFilter.isGabriel_iff: "an equivalent form of the definition IdealFilter.IsGabriel, outside the adic theory of this chapter"
  Ideal.Filtration.submodule: "a tool of the proof of Ideal.exists_pow_inf_eq_pow_smul"
  Ideal.Filtration.submodule_fg_iff_stable: "a lemma of the proof of Ideal.exists_pow_inf_eq_pow_smul"
  Ideal.Filtration.Stable.of_le: "a step of the proof of Ideal.exists_pow_inf_eq_pow_smul"
  Ideal.iInf_pow_eq_bot_of_isDomain: "a special case of Ideal.iInf_pow_smul_eq_bot_of_le_jacobson"
  Ideal.iInf_pow_eq_bot_of_isLocalRing: "a special case of Ideal.iInf_pow_smul_eq_bot_of_le_jacobson"
  IdealFilter.IsTorsion: "a supporting notion, defined from IdealFilter.IsTorsionElem"
families: []
requires: [V07, V10.C02]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Adic topologies and filtrations

### Overview

An ideal $I$ of a ring $R$ defines a topology on every $R$-module $M$: the submodules $I^nM$ are a base of neighbourhoods of $0$. Two elements are close when their difference lies in a high power $I^nM$. For $R = \mathbb{Z}$ and $I = (p)$ this is the $p$-adic topology; for $R = k[X]$ and $I = (X)$ two polynomials are close when they agree to high order at $0$.

Two theorems make the $I$-adic topology work well for Noetherian rings and finite modules. The Artin-Rees lemma says that the topology of a submodule $N \subseteq M$ induced from $M$ is the $I$-adic topology of $N$. The Krull intersection theorem says that $\bigcap_n I^nM = 0$ when $I$ is in the Jacobson radical, so the topology is Hausdorff. Both are statements about filtrations, and Mathlib proves them through the notion of a stable filtration.

### Definitions

**Definition (Filtration).** Let $I$ be an ideal of $R$ and $M$ an $R$-module. An $I$-filtration of $M$ is a decreasing sequence of submodules $M = F_0 \supseteq F_1 \supseteq F_2 \supseteq \cdots$ with $IF_n \subseteq F_{n+1}$ for all $n$. The $I$-adic filtration is $F_n = I^nM$.

**Definition (Stable filtration).** An $I$-filtration $(F_n)$ is stable if $IF_n = F_{n+1}$ for all large $n$. Equivalently, there is $n_0$ with $F_{n_0 + k} = I^kF_{n_0}$ for all $k \ge 0$.

The $I$-adic filtration is stable with $n_0 = 0$. If $(F_n)$ is stable, with $F_{n_0 + k} = I^kF_{n_0}$, then $I^{n}M \subseteq F_n$ (by induction from $IF_n \subseteq F_{n+1}$) and $F_{n_0 + k} \subseteq I^kM$. So a stable filtration and the $I$-adic filtration differ by a bounded shift, and they define the same topology.

::: mathlib
`Ideal.Filtration` · `Mathlib.RingTheory.Filtration`

`I.Filtration M` is a structure with a field `N : ℕ → Submodule R M` and the conditions `N (i + 1) ≤ N i` and `I • N i ≤ N (i + 1)`. It does not require `N 0 = ⊤`. The `I`-adic filtration of a submodule `N` is `I.stableFiltration N`, with `N i = I ^ i • N`. Filtrations form a complete lattice.

<?decl Ideal.Filtration?>
:::

::: mathlib
`Ideal.Filtration.Stable` · `Mathlib.RingTheory.Filtration`

`F.Stable` says `∃ n₀, ∀ n ≥ n₀, I • F.N n = F.N (n + 1)`. The form with a shift is `Ideal.Filtration.Stable.exists_pow_smul_eq : ∃ n₀, ∀ k, F.N (n₀ + k) = I ^ k • F.N n₀`, and `Ideal.Filtration.Stable.bounded_difference` compares two stable filtrations.

<?decl Ideal.Filtration.Stable?>
:::

**Definition ($I$-adic topology).** The $I$-adic topology on $M$ is the topology in which a set $U$ is open if for every $x \in U$ there is $n$ with $x + I^nM \subseteq U$. It makes $M$ a topological group, and $R$ a topological ring when $M = R$.

::: mathlib
`Ideal.adicTopology` · `Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology`

The topology on `R` defined by an ideal, as a ring filter basis, in Volume 14; `Ideal.adicModuleTopology` is the version for modules, and `IsAdic` says that a given topology is the adic one. This section works with the submodules `I ^ n • ⊤` directly, as the algebraic files of Mathlib do.

<?decl Ideal.adicTopology?>
:::

**Definition (Rees algebra).** Let $I$ be an ideal of $R$ and $t$ a variable. The Rees algebra of $I$ is the subring
$$R[It] = \bigoplus_{n \ge 0} I^n t^n = \Big\{ \sum_n r_n t^n \in R[t] : r_n \in I^n \text{ for all } n \Big\}$$
of the polynomial ring $R[t]$. It is a graded $R$-algebra, with $I^n t^n$ in degree $n$. It is closed under multiplication because $I^aI^b \subseteq I^{a+b}$, and it contains $R = I^0$ in degree $0$.

The Rees algebra turns the infinitely many powers $I^n$ into one ring. A question about all the $I^n$ at once becomes a question about one module over $R[It]$, where the Noetherian property applies. This is how the Artin-Rees lemma below is proved. The first properties are these. A monomial $rt^n$ lies in $R[It]$ if and only if $r \in I^n$. The algebra $R[It]$ is generated over $R$ by its part $It$ of degree $1$. So it is a finitely generated $R$-algebra when $I$ is a finitely generated ideal, and it is Noetherian when $R$ is Noetherian. The quotient $R[It]/IR[It]$ is the associated graded ring $\bigoplus_n I^n/I^{n+1}$.

::: mathlib
`reesAlgebra` · `Mathlib.RingTheory.ReesAlgebra`

`reesAlgebra I : Subalgebra R R[X]` is the subalgebra of the polynomials whose `i`-th coefficient lies in `I ^ i`, by `mem_reesAlgebra_iff`. The variable is `X` in place of $t$. The test for monomials is `reesAlgebra.monomial_mem`. Mathlib does not use this algebra for the Artin-Rees lemma: there the Rees module is `Ideal.Filtration.submodule`, a submodule of `PolynomialModule R M`.

<?decl reesAlgebra?>
:::

**Definition (Torsion for an ideal filter).** Let $F$ be a filter of ideals of $R$: a nonempty set of ideals that is closed under finite intersections and under passage to larger ideals. An element $m$ of an $R$-module $M$ is $F$-torsion if some ideal $L \in F$ kills it, $Lm = 0$. The module $M$ is $F$-torsion if all its elements are. Then its submodules and quotients are $F$-torsion, since an ideal that kills $m$ kills its image. For the filter of the ideals that contain a power of $I$, the $F$-torsion elements are the elements killed by a power of $I$. The notion serves to compare two filters.

**Definition (Gabriel composition).** Let $F$ and $G$ be filters of ideals of $R$. The Gabriel composition $F \bullet G$ is the set of ideals $L$ for which some $K \in G$ has $K/L$ $F$-torsion in the following sense: for every $k \in K$, the colon ideal $(L : k) = \{x : xk \in L\}$ contains an ideal of $F$. It is again a filter of ideals, and it contains $G$, with $K = L$.

::: mathlib
`IdealFilter.gabrielComposition` · `Mathlib.RingTheory.IdealFilter.Basic`

An `IdealFilter A` is an order filter in the lattice of ideals of a ring `A`, not necessarily commutative, and the file works with left ideals. `IdealFilter.IsTorsionElem F m` says `∃ L ∈ F, ∀ a ∈ L, a • m = 0`. `IdealFilter.gabrielComposition F G` has the scoped notation `F • G`, and its condition on $K/L$ is `IdealFilter.IsTorsionQuot`, stated with `Submodule.colon` so that no quotient module appears.

<?decl IdealFilter.gabrielComposition?>
:::

### Theorems and proofs

The proofs use the Rees algebra. For an ideal $I$, let $R^\ast = \bigoplus_{n \ge 0} I^n t^n \subseteq R[t]$.

**Definition (Rees module).** For an $I$-filtration $(F_n)$ of $M$, the Rees module is $M^\ast = \bigoplus_n F_n t^n$, a module over $R^\ast$ because $I^aF_b \subseteq F_{a+b}$.

**Lemma (Stability and finite generation).** Let $R$ be Noetherian and $M$ finite. An $I$-filtration $(F_n)$ by submodules of $M$ is stable if and only if $M^\ast$ is a finitely generated $R^\ast$-module.

*Proof.* Let $M^\ast_{\le n}$ be the $R^\ast$-submodule generated by $F_0, F_1 t, \dots, F_n t^n$. Its component of degree $n + k$ is $I^kF_n$ for $k \ge 0$, so
$$M^\ast_{\le n} = F_0 \oplus F_1 t \oplus \cdots \oplus F_n t^n \oplus IF_n t^{n+1} \oplus I^2F_n t^{n+2} \oplus \cdots.$$
The filtration is stable at $n$ exactly when $M^\ast_{\le n} = M^\ast$. If $M^\ast$ is finitely generated, the generators lie in some $M^\ast_{\le n}$, so $M^\ast = M^\ast_{\le n}$. Conversely, if $M^\ast = M^\ast_{\le n}$, then $M^\ast$ is generated by generators of the finite modules $F_0, \dots, F_n$. $\square$

**Theorem (Artin-Rees lemma).** Let $R$ be Noetherian, $I$ an ideal, $M$ a finite $R$-module and $N \subseteq M$ a submodule. There is $k$ with
$$I^nM \cap N = I^{n-k}(I^kM \cap N) \quad \text{for all } n \ge k.$$

*Proof.* If $I = (a_1, \dots, a_r)$, then $R^\ast = R[a_1t, \dots, a_rt]$ is a quotient of a polynomial ring over $R$, so it is Noetherian by the Hilbert basis theorem (Volume 9). The filtration $I^nM$ is stable, so $\bigoplus I^nM t^n$ is a finite $R^\ast$-module by the lemma, hence a Noetherian module. The filtration $F_n = I^nM \cap N$ of $N$ is an $I$-filtration, and $\bigoplus F_n t^n$ is an $R^\ast$-submodule of $\bigoplus I^nM t^n$, so it is finitely generated. By the lemma $(F_n)$ is stable: there is $k$ with $F_{k + j} = I^jF_k$ for all $j$. $\square$

**Corollary (Smaller filtrations).** Let $R$ be Noetherian and $M$ finite. An $I$-filtration of $M$ below a stable one is stable.

*Proof.* Its Rees module is a submodule of a finite module over the Noetherian ring $R^\ast$, as in the proof above, so it is finite. The lemma gives stability. $\square$

::: mathlib
`Ideal.exists_pow_inf_eq_pow_smul` · `Mathlib.RingTheory.Filtration`

For `[IsNoetherianRing R] [Module.Finite R M]` and `N : Submodule R M`: `∃ k, ∀ n ≥ k, I ^ n • ⊤ ⊓ N = I ^ (n - k) • (I ^ k • ⊤ ⊓ N)`. The proof follows the text. Its steps are in the library part below, and `Ideal.Filtration.Stable.inter_right` is the intersection with `N`.

<?decl Ideal.exists_pow_inf_eq_pow_smul?>
:::

**Theorem (Krull intersection theorem).** Let $R$ be Noetherian, $I$ an ideal and $M$ a finite $R$-module, and let $N = \bigcap_n I^nM$. Then $IN = N$, and an element $x \in M$ lies in $N$ if and only if $(1 - a)x = 0$ for some $a \in I$. If $I$ is contained in the Jacobson radical of $R$, then $N = 0$.

*Proof.* By Artin-Rees, there is $k$ with $I^{k+1}M \cap N = I(I^kM \cap N)$. Since $N \subseteq I^nM$ for all $n$, both intersections are $N$, so $N = IN$. The module $N$ is finite because $R$ is Noetherian. By Nakayama's lemma in the form of Chapter 2, Section 2, there is $a \in I$ with $(1 - a)N = 0$. This gives one direction of the criterion. Conversely, if $(1 - a)x = 0$ with $a \in I$, then $x = ax = a^2x = \cdots = a^nx \in I^nM$ for every $n$. If $I$ is in the Jacobson radical, $1 - a$ is a unit, so $(1 - a)N = 0$ gives $N = 0$. $\square$

::: mathlib
`Ideal.iInf_pow_smul_eq_bot_of_le_jacobson` · `Mathlib.RingTheory.Filtration`

For `[IsNoetherianRing R] [Module.Finite R M]` and `I ≤ Ring.jacobson R`: `⨅ i, I ^ i • ⊤ = ⊥` in `Submodule R M`.

<?decl Ideal.iInf_pow_smul_eq_bot_of_le_jacobson?>
:::

::: mathlib
`Ideal.mem_iInf_smul_pow_eq_bot_iff` · `Mathlib.RingTheory.Filtration`

The criterion of the theorem: `x ∈ ⨅ i, I ^ i • ⊤ ↔ ∃ r : I, (r : R) • x = x`. The statement uses $rx = x$ in place of $(1 - a)x = 0$.

<?decl Ideal.mem_iInf_smul_pow_eq_bot_iff?>
:::

**Corollary (Domains and local rings).** Let $R$ be a Noetherian domain or a Noetherian local ring, and $I \ne R$ an ideal. Then $\bigcap_n I^n = 0$.

*Proof.* If $x \in \bigcap I^n$, then $(1 - a)x = 0$ for some $a \in I$. Since $I \ne R$, $a \ne 1$, so $1 - a \ne 0$, and $x = 0$ because $R$ is a domain. If $R$ is local, $I$ lies in the maximal ideal, the Jacobson radical, and the theorem applies. $\square$

**Proposition (Generators of the Rees algebra).** The Rees algebra $R[It]$ is generated as an $R$-algebra by the elements $at$ with $a \in I$. If $I = (a_1, \dots, a_r)$, then $R[It] = R[a_1t, \dots, a_rt]$, a finitely generated $R$-algebra.

*Proof.* An element of $I^n$ is a sum of products $b_1 \cdots b_n$ with $b_i \in I$. So $I^nt^n$ consists of sums of products $(b_1t) \cdots (b_nt)$, and the elements $bt$ with $b \in I$ generate. If $I = (a_1, \dots, a_r)$, then $bt = \sum c_i (a_it)$ with $c_i \in R$, so the $a_it$ already generate. $\square$

With the Hilbert basis theorem, the proposition gives the Noetherian Rees algebra that the proof of the Artin-Rees lemma uses.

**Proposition (Gabriel filters).** A filter $F$ of ideals is a Gabriel filter if it is uniform, that is $(L : a) \in F$ for all $L \in F$ and $a \in R$, and it satisfies the condition: if $J \in F$ and $(L : x) \in F$ for every $x \in J$, then $L \in F$. A filter is a Gabriel filter if and only if it is uniform and $F \bullet F = F$.

*Proof.* The inclusion $F \subseteq F \bullet F$ always holds, by the remark after the definition. Let $F$ be a Gabriel filter and $L \in F \bullet F$, with $K \in F$ and $K/L$ $F$-torsion. For $k \in K$, $(L : k)$ contains an ideal of $F$, so $(L : k) \in F$. The condition with $J = K$ gives $L \in F$. Conversely, let $F$ be uniform with $F \bullet F = F$, and let $J \in F$ with $(L : x) \in F$ for all $x \in J$. Then $J/L$ is $F$-torsion, so $L \in F \bullet F = F$. $\square$

The uniform filters give the linear topologies, as in the library part below. The extra condition of a Gabriel filter does not change the topology.

### Examples

**Example ($p$-adic topology).** On $\mathbb{Z}$ with $I = (p)$, $\bigcap p^n\mathbb{Z} = 0$, and the topology is Hausdorff. A sequence $x_n$ converges to $0$ if and only if the power of $p$ that divides $x_n$ tends to infinity. The completion is the ring $\mathbb{Z}_p$ of $p$-adic integers (Section 2).

**Example (The criterion is needed).** Let $R = \mathbb{Z}$, $I = (2)$ and $M = \mathbb{Z}/3$. Then $IM = M$, since $2$ is invertible modulo $3$, so $\bigcap I^nM = M \ne 0$. The criterion holds with $a = -2$: $(1 - a)x = 3x = 0$. Here $I$ is not in the Jacobson radical of $\mathbb{Z}$, which is $0$.

**Example (Failure without Noetherian hypothesis).** Let $R$ be the ring of germs at $0$ of smooth real functions, a local ring with maximal ideal $\mathfrak m$ of germs that vanish at $0$. The germ of $f(x) = e^{-1/x^2}$ (extended by $f(0) = 0$) has all derivatives $0$ at $0$, and lies in $\bigcap_n \mathfrak m^n$, by Taylor's theorem with remainder. So $\bigcap \mathfrak m^n \ne 0$, and $R$ is not Noetherian.

**Example (Rees algebra of a principal ideal).** Let $R$ be a domain and $I = (a)$ with $a \ne 0$. Then $I^n = (a^n)$, so $R[It] = R[at]$, the subring of $R[t]$ generated by $u = at$. The map $R[Y] \to R[at]$, $Y \mapsto at$, is an isomorphism: a polynomial $\sum c_nY^n$ goes to $\sum c_na^nt^n$, which is $0$ only if all $c_na^n = 0$, so all $c_n = 0$. For $R = \mathbb{Z}$ and $a = p$, the Rees algebra is $\mathbb{Z}[pt] \cong \mathbb{Z}[Y]$, and its quotient by $(p)$ is $\mathbb{F}_p[Y]$, the associated graded ring $\bigoplus p^n\mathbb{Z}/p^{n+1}\mathbb{Z}$.

**Example (Rees algebra of the maximal ideal of the plane).** Let $R = k[x, y]$ and $I = (x, y)$. By the proposition, $R[It] = k[x, y, u, v]$ with $u = xt$ and $v = yt$. These generators satisfy $xv - yu = xyt - yxt = 0$. One can show that $R[It] \cong k[x, y, U, V]/(xV - yU)$. The equation $xV = yU$ is the equation of the blowup of the plane at the origin, and this is the geometric meaning of the Rees algebra.

**Example (Artin-Rees for a principal submodule).** Let $R = k[X, Y]$, $I = (X)$, $M = R$ and $N = (Y)$. Then $I^nM \cap N = (X^n) \cap (Y) = (X^nY) = I^nN$, so $k = 0$ works. For $N = (X^2)$, $I^n \cap N = (X^{\max(n, 2)})$, which is $I^{n-2}(I^2 \cap N)$ for $n \ge 2$, so $k = 2$ works and $k = 0$ does not.

### The library around it

The file `Mathlib/RingTheory/Filtration.lean` has the filtrations, stability, the Rees module, the Artin-Rees lemma and the Krull intersection theorem. The topology defined by an ideal, with `IsAdic`, is in Volume 14, and the completion with respect to it is in Section 2. The graded rings and Hilbert functions that measure a filtration are in Chapter 7.

The file `Mathlib/RingTheory/ReesAlgebra.lean` goes past the definition of `reesAlgebra`. Its quotient by $I$ is the associated graded ring $\bigoplus_n I^n/I^{n+1}$, as `mem_map_algebraMap_reesAlgebra_iff` shows, and `isNoetherianRing_reesAlgebra_quotient` says that this ring is Noetherian when $I$ is finitely generated and $R/I$ is Noetherian. The stable filtrations above are the filtrations whose Rees module is finitely generated over this algebra.

The modules `Mathlib.RingTheory.IdealFilter.Basic` and `Mathlib.RingTheory.IdealFilter.Topology` generalize the powers of one ideal to a filter of ideals. The classes are `IdealFilter.IsUniform` and `IdealFilter.IsGabriel`. For a uniform filter, `IdealFilter.ringFilterBasis` is a basis of neighborhoods of $0$, and the type synonym `WithIdealFilter F` carries the ring topology in which the ideals of $F$ are the open neighborhoods of $0$, `WithIdealFilter.mem_nhds_zero_iff`. The topology is linear, by the instance `WithIdealFilter.instIsLinearTopology`. The $I$-adic topology is the case of the filter of the ideals that contain a power of $I$.

The declarations of this section about the Rees algebra and ideal filters:

- `Ideal.Filtration.submodule`: the Rees module, the `f` in `PolynomialModule R M` with `f.coeff i ∈ F.N i`.
- `Ideal.Filtration.submodule_fg_iff_stable`: if each `F.N i` is finitely generated, `F.submodule.FG ↔ F.Stable`.
- `Ideal.Filtration.Stable.of_le`: over a Noetherian ring, `F'.Stable` when `F.Stable` and `F' ≤ F`.
- `Ideal.iInf_pow_eq_bot_of_isDomain`: `⨅ i, I ^ i = ⊥` for `I ≠ ⊤` in a Noetherian domain.
- `Ideal.iInf_pow_eq_bot_of_isLocalRing`: `⨅ i, I ^ i = ⊥` for `I ≠ ⊤` in a Noetherian local ring.

- `adjoin_monomial_eq_reesAlgebra`: the subalgebra generated by the image of `I` under `Polynomial.monomial 1` is `reesAlgebra I`.
- `reesAlgebra.fg`: if `I.FG`, then `(reesAlgebra I).FG`, so the Rees algebra of a finitely generated ideal is of finite type.
- `IdealFilter.IsTorsionElem`: `F.IsTorsionElem m` says that some ideal of `F` kills `m`.
- `IdealFilter.gabrielComposition`: the Gabriel composition `F • G` of two ideal filters.
- `IdealFilter.IsTorsion`: `F.IsTorsion M` says that every element of `M` is `F`-torsion.
- `IdealFilter.isGabriel_iff`: `F.IsGabriel ↔ F.IsUniform ∧ F • F = F`, where the condition on $J$ is the field `IdealFilter.IsGabriel.gabriel_closed`.

Common errors of a learner:

- In `I.Filtration M` the field `N 0` need not be `⊤`; the `I`-adic filtration of `M` is `I.stableFiltration ⊤`.
- The Krull intersection theorem in the form `⨅ i, I ^ i = ⊥` needs a hypothesis such as $I$ in the Jacobson radical, a local ring or a domain; for $\mathbb{Z} \times \mathbb{Z}$ and $I = \mathbb{Z} \times 0$, the powers are all $I$.
- The statement `I ^ n • ⊤ ⊓ N` is the intersection of submodules, read as `(I ^ n • ⊤) ⊓ N`.

### Exercises

1. (A) Show that a stable $I$-filtration and the $I$-adic filtration define the same topology on $M$.
2. (A) Show that $\bigcap_n I^n = I$ for $R = \mathbb{Z} \times \mathbb{Z}$ and $I = \mathbb{Z} \times 0$, and find $a \in I$ that satisfies the criterion for $x = (1, 0)$.
3. (A) Find the least $k$ in the Artin-Rees lemma for $R = k[X]$, $I = (X)$, $M = R$ and $N = (X^3)$.
4. (B) Use the Artin-Rees lemma to show: if $0 \to N \to M \to P \to 0$ is an exact sequence of finite modules over a Noetherian ring, then the $I$-adic topology of $M$ induces the $I$-adic topology on $N$.
5. (B) Let $R$ be a Noetherian local ring with maximal ideal $\mathfrak m$, and $x \in R$ a nonzero element. Show that $x \notin \mathfrak m^n$ for some $n$.
6. (B) Show that the Rees algebra $\bigoplus I^n t^n$ is Noetherian when $R$ is Noetherian.
7. (A) Let $I \subseteq J$ be ideals of $R$. Show that $R[It] \subseteq R[Jt]$, and that a polynomial $f = \sum r_nt^n$ lies in $R[It]$ if and only if each monomial $r_nt^n$ does.
8. (C) Let $M$ be a finite module over a Noetherian ring $R$ and $I$ an ideal. Show that $M$ is Hausdorff in the $I$-adic topology if and only if no element of $1 + I$ is a zero divisor on $M$.

### Notes and history

The intersection theorem is due to Krull. The Artin-Rees lemma is named after Emil Artin and David Rees, who found it independently in the 1950s.

### Reference

<?reference?>
