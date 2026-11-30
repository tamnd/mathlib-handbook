---
title: "The rank over a domain: torsion, localization and towers"
kind: theory
modules:
  - Mathlib.LinearAlgebra.Dimension.DivisionRing
  - Mathlib.LinearAlgebra.Dimension.Localization
  - Mathlib.LinearAlgebra.Dimension.Torsion.Basic
  - Mathlib.LinearAlgebra.Dimension.Domain
explains:
  E2: [rank_quotient_add_rank_le, rank_quotient_add_rank_of_divisionRing, DivisionRing.hasRankNullity, Submodule.rank_span_le_rank, IsLocalizedModule.lift_rank_eq, rank_quotient_add_rank_of_isDomain, linearIndependent_unique_iff, rank_quotient_eq_of_le_torsion, finrank_quotient_eq_of_le_torsion, finrank_quotient_torsion_eq, Module.rank_mul_rank_of_isFractionRing_isLocalization, Module.rank_mul_rank_of_field_isLocalization, Algebra.IsAlgebraic.rank_mul_rank, Module.IsTorsionFree.erank_mul_erank, Module.IsTorsionFree.finrank_mul_finrank]
  E1: auto
lower:
  rank_quotient_add_rank_le: "the inequality half of rank-nullity, true over each nontrivial ring; the equality needs the class HasRankNullity"
  rank_quotient_add_rank_of_divisionRing: "rank-nullity for quotients over a division ring, the field case of LinearMap.rank_range_add_rank_ker"
  DivisionRing.hasRankNullity: "the instance that packages rank_quotient_add_rank_of_divisionRing and the existence of bases for the class HasRankNullity"
  Submodule.rank_span_le_rank: "a comparison of ranks over a ring and over a larger division ring, from the fact that independence over the larger ring implies independence over the smaller one"
  IsLocalizedModule.lift_rank_eq: "the technical step that reduces the rank over a domain to a dimension over its field of fractions, used in the proof of rank_quotient_add_rank_of_isDomain"
  rank_quotient_add_rank_of_isDomain: "rank-nullity over a commutative domain, the field case rank_quotient_add_rank_of_divisionRing moved through IsLocalizedModule.lift_rank_eq"
  linearIndependent_unique_iff: "the case of one vector of linear independence: it is independent if and only if it is not zero, for a torsion free module over a domain"
  rank_quotient_eq_of_le_torsion: "a direct consequence of the definition of the rank as a supremum of independent sets, since torsion elements are in no independent set"
  finrank_quotient_eq_of_le_torsion: "the natural number form of rank_quotient_eq_of_le_torsion"
  finrank_quotient_torsion_eq: "the special case of finrank_quotient_eq_of_le_torsion for an abelian group and its torsion subgroup"
  Module.rank_mul_rank_of_isFractionRing_isLocalization: "the most general of the tower laws over domains of this file; it reduces to the tower law rank_mul_rank for vector spaces by localization"
  Module.rank_mul_rank_of_field_isLocalization: "a variant of Module.rank_mul_rank_of_isFractionRing_isLocalization with a hypothesis that is easier to check"
  Algebra.IsAlgebraic.rank_mul_rank: "the special case of Module.rank_mul_rank_of_field_isLocalization for an algebraic extension of domains"
  Module.IsTorsionFree.erank_mul_erank: "a variant of the tower law over domains for torsion free modules, with the ranks cut to values in the extended natural numbers"
  Module.IsTorsionFree.finrank_mul_finrank: "the natural number form of Module.IsTorsionFree.erank_mul_erank"
families: []
requires: [V07.C01, V06]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The rank over a domain: torsion, localization and towers

### Overview

Over a field, the dimension of a space satisfies two main laws. Rank-nullity adds the dimensions of a subspace and of the quotient. The tower law multiplies the dimensions in a tower of fields. Section 5 defines `Module.rank R M` for each ring: it is the supremum of the cardinals of the linearly independent subsets of $M$. This section asks which laws survive over a ring that is not a field.

Over each nontrivial ring, one half of rank-nullity survives: $\operatorname{rank}(M / N) + \operatorname{rank} N \le \operatorname{rank} M$. Over a commutative domain $R$, the equality holds for all modules, free or not. The reason is localization. Let $K$ be the field of fractions of $R$. A family of $M$ is independent over $R$ if and only if its image in the localized module $K \otimes_R M$ is independent over $K$, after the denominators are cleared. So the rank of $M$ over $R$ is the dimension of a vector space over $K$, and the laws of vector spaces move back to $R$.

The torsion elements, which $K \otimes_R M$ forgets, do not count for the rank. So the quotient by the torsion submodule has the same rank. The tower law also moves through localization, under a hypothesis that makes the localized ring a field.

### Definitions

Let $R$ be a commutative ring. An element $r$ is a nonzerodivisor if $r s = 0$ implies $s = 0$. An element $x$ of an $R$-module $M$ is torsion if $r x = 0$ for some nonzerodivisor $r$. The torsion elements form the submodule `Submodule.torsion R M`. The module $M$ is torsion free (`Module.IsTorsionFree R M`) if no nonzero element is torsion. For an abelian group, a module over $\mathbb{Z}$, the torsion elements are the elements of finite order (`AddCommGroup.torsion`).

**Definition (Localization of a module).** Let $p$ be a multiplicative subset of $R$. A linear map $f : M \to N$ is a localization of $M$ at $p$ if the elements of $p$ act bijectively on $N$, each element of $N$ is $f(m) / s$ with $m \in M$ and $s \in p$, and $f(m) = 0$ if and only if $s m = 0$ for some $s \in p$.

For $p$ the set $R^0$ of the nonzerodivisors of a domain $R$, the localization of $R$ is the field of fractions $K$, and the localization of $M$ is $K \otimes_R M$. Mathlib states this with the classes `IsLocalization` and `IsLocalizedModule`.

**Definition (The class of rank-nullity).** A ring $R$ has rank-nullity, `HasRankNullity R`, if for each $R$-module $M$ some independent set has the cardinal $\operatorname{rank} M$, and $\operatorname{rank}(M / N) + \operatorname{rank} N = \operatorname{rank} M$ for each submodule $N$. Section 3 of this chapter introduced the class.

### Theorems and proofs

**Proposition (Half of rank-nullity).** Let $R$ be a nontrivial ring and $N$ a submodule of $M$. Then $\operatorname{rank}(M / N) + \operatorname{rank} N \le \operatorname{rank} M$.

*Proof.* Let $(x_i)$ be an independent family in $M / N$ with lifts $\tilde{x}_i \in M$, and let $(y_j)$ be an independent family in $N$. Let $\sum_i a_i \tilde{x}_i + \sum_j b_j y_j = 0$. The image in $M / N$ gives $\sum_i a_i x_i = 0$, so all $a_i = 0$. Then $\sum_j b_j y_j = 0$, so all $b_j = 0$. So the joined family is independent in $M$, and its cardinal is the sum of the two cardinals. Take the supremum over the two families. $\square$

::: mathlib
`rank_quotient_add_rank_le` · `Mathlib.LinearAlgebra.Dimension.Constructions`

`Module.rank R (M ⧸ M') + Module.rank R M' ≤ Module.rank R M` for `[Nontrivial R]`. The inequality is strict for some modules over rings with zero divisors.

<?decl rank_quotient_add_rank_le?>
:::

**Proposition (Rank-nullity over a division ring).** Let $K$ be a division ring and $U$ a subspace of $V$. Then $\operatorname{rank}(V / U) + \operatorname{rank} U = \operatorname{rank} V$. So each division ring has the class of rank-nullity.

*Proof.* Take a basis $(u_j)$ of $U$ and extend it to a basis of $V$ with new vectors $(v_i)$ (Section 2). The images of the $v_i$ in $V / U$ form a basis: they span, since the $u_j$ go to $0$, and a relation $\sum_i a_i \bar{v}_i = 0$ puts $\sum_i a_i v_i$ in $U$, which forces all $a_i = 0$. For the class, a basis of $V$ is an independent set of the cardinal $\operatorname{rank} V$. $\square$

::: mathlib
`rank_quotient_add_rank_of_divisionRing` · `Mathlib.LinearAlgebra.Dimension.DivisionRing`

`Module.rank K (V ⧸ p) + Module.rank K p = Module.rank K V` for a `DivisionRing K`. The instance `DivisionRing.hasRankNullity` gives the class `HasRankNullity K` from it.

<?decl rank_quotient_add_rank_of_divisionRing?>
:::

**Proposition (Span over a larger division ring).** Let $R \subseteq K$, where $K$ is a division ring and $R$ a nontrivial commutative ring that acts faithfully on $K$. Let $V$ be a $K$-vector space and $M$ an $R$-submodule of $V$. Then $\operatorname{rank}_K \operatorname{span}_K M \le \operatorname{rank}_R M$.

*Proof.* The set $M$ spans $\operatorname{span}_K M$ over $K$, so it contains a $K$-basis $B$ of this space. A relation over $R$ among the vectors of $B$ is also a relation over $K$, since $R \to K$ is injective. So $B$ is independent over $R$, and $|B| \le \operatorname{rank}_R M$. $\square$

::: mathlib
`Submodule.rank_span_le_rank` · `Mathlib.LinearAlgebra.Dimension.DivisionRing`

`Module.rank K (span K M) ≤ Module.rank R M` for `M : Submodule R V`, with `[FaithfulSMul R K]` and the scalar towers. The step of independence is `LinearIndependent.restrict_scalars`.

<?decl Submodule.rank_span_le_rank?>
:::

**Lemma (Localization keeps the rank).** Let $p \subseteq R$ be a multiplicative set of nonzerodivisors, and let $f : M \to N$ be a localization at $p$. Then $\operatorname{rank}_R N = \operatorname{rank}_R M$.

*Proof.* Let $(m_i)$ be independent in $M$, and let $\sum_i c_i f(m_i) = 0$. Then $f(\sum_i c_i m_i) = 0$, so $s \sum_i c_i m_i = 0$ for some $s \in p$. Independence gives $s c_i = 0$, and $c_i = 0$ because $s$ is a nonzerodivisor. So $(f(m_i))$ is independent. Conversely, let $(n_i)$ be a finite independent family in $N$, with $n_i = f(m_i) / s_i$. A relation $\sum_i c_i m_i = 0$ gives $\sum_i c_i s_i n_i = 0$, so $c_i s_i = 0$ and $c_i = 0$. Independence is a condition on finite subfamilies, so the two suprema agree. $\square$

::: mathlib
`IsLocalizedModule.lift_rank_eq` · `Mathlib.LinearAlgebra.Dimension.Localization`

`lift (Module.rank R N) = lift (Module.rank R M)` for `[IsLocalizedModule p f]` and `p ≤ nonZeroDivisors R`. The rank over the localized ring is the same: `IsLocalization.rank_eq`.

<?decl IsLocalizedModule.lift_rank_eq?>
:::

**Theorem (Rank-nullity over a domain).** Let $R$ be a commutative domain and $N$ a submodule of an $R$-module $M$. Then $\operatorname{rank}(M / N) + \operatorname{rank} N = \operatorname{rank} M$.

*Proof idea.* Let $K$ be the field of fractions. Localization at $R^0$ is exact, so $N_K$ is a subspace of $M_K$ with the quotient $(M / N)_K$. Rank-nullity over $K$ gives $\dim (M / N)_K + \dim N_K = \dim M_K$. By the lemma, and by `IsLocalization.rank_eq` for the passage from $K$ to $R$, each of the three dimensions is the rank over $R$ of the module before localization. $\square$

::: mathlib
`rank_quotient_add_rank_of_isDomain` · `Mathlib.LinearAlgebra.Dimension.Localization`

`Module.rank R (M ⧸ M') + Module.rank R M' = Module.rank R M` for `[IsDomain R]`. The instance `IsDomain.hasRankNullity` packages it into the class `HasRankNullity R`, so the rank-nullity theorems of Section 3 hold over $\mathbb{Z}$ and over $K[X]$.

<?decl rank_quotient_add_rank_of_isDomain?>
:::

**Proposition (One vector).** Let $R$ be a domain and $M$ a torsion free $R$-module. A family of one vector $v$ is linearly independent if and only if $v \ne 0$.

*Proof.* If $v = 0$, then $1 \cdot v = 0$ is a nontrivial relation. If $v \ne 0$ and $a v = 0$, then $a = 0$, because a nonzero $a$ is a nonzerodivisor in a domain and $M$ is torsion free. $\square$

::: mathlib
`linearIndependent_unique_iff` · `Mathlib.LinearAlgebra.LinearIndependent.Basic`

`LinearIndependent R v ↔ v default ≠ 0` for a family indexed by a type with one element (`[Unique ι]`), over `[IsDomain R]` with `[Module.IsTorsionFree R M]`. Over $\mathbb{Z}$, the class $\bar{1} \in \mathbb{Z}/2$ is not zero, but it is not independent.

<?decl linearIndependent_unique_iff?>
:::

**Proposition (Torsion does not count).** Let $R$ be a commutative ring and $N$ a submodule of $M$ that consists of torsion elements. Then $\operatorname{rank}(M / N) = \operatorname{rank} M$.

*Proof.* A relation among lifts in $M$ maps to a relation in $M / N$, so the lift of an independent family of $M / N$ is independent, and $\operatorname{rank}(M / N) \le \operatorname{rank} M$. Conversely, let $(x_i)$ be independent in $M$ and $\sum_i a_i \bar{x}_i = 0$. Then $\sum_i a_i x_i \in N$, so $r \sum_i a_i x_i = 0$ for a nonzerodivisor $r$. Independence gives $r a_i = 0$, so $a_i = 0$. $\square$

::: mathlib
`rank_quotient_eq_of_le_torsion` · `Mathlib.LinearAlgebra.Dimension.Torsion.Basic`

`Module.rank R (M ⧸ M') = Module.rank R M` for `M' ≤ Submodule.torsion R M`. The form for `finrank` is `finrank_quotient_eq_of_le_torsion`.

<?decl rank_quotient_eq_of_le_torsion?>
:::

**Corollary (Abelian groups).** For an abelian group $A$ with the torsion subgroup $T$, $\operatorname{finrank}_{\mathbb{Z}}(A / T) = \operatorname{finrank}_{\mathbb{Z}} A$.

*Proof.* The elements of finite order are the torsion elements of $A$ as a $\mathbb{Z}$-module, since the nonzerodivisors of $\mathbb{Z}$ are the nonzero integers. Apply the proposition. $\square$

::: mathlib
`finrank_quotient_torsion_eq` · `Mathlib.LinearAlgebra.Dimension.Torsion.Basic`

`Module.finrank ℤ (M ⧸ AddSubgroup.toIntSubmodule (AddCommGroup.torsion M)) = Module.finrank ℤ M`. Chapter 7 proves that $A / T$ is free when $A$ is finitely generated.

<?decl finrank_quotient_torsion_eq?>
:::

The tower law of Section 5 needs free modules. Over domains, localization gives tower laws for modules that are not free. Let $R \to S$ be an algebra map of commutative rings, with $S$ without zero divisors, and let $M$ be an $S$-module with the scalar tower $R \to S \to M$. Let $F_S$ be the localization of $S$ at the image of the nonzerodivisors of $R$.

**Theorem (Tower law over domains).** If $F_S$ is a field, or more generally if $F_S$ is the field of fractions of $S$, then
$$\operatorname{rank}_R S \cdot \operatorname{rank}_S M = \operatorname{rank}_R M.$$

*Proof idea.* Let $K$ be the field of fractions of $R$. Localization at the nonzerodivisors of $R$ turns $R$ into $K$, $S$ into $F_S$ and $M$ into a vector space over $F_S$. By the lemma, the localization keeps the ranks over $R$, and since $F_S$ is also the localization of $S$ at all its nonzero elements, it keeps the rank over $S$. For the fields $K \subseteq F_S$, the tower law of free modules (`rank_mul_rank`) holds, because each vector space is free. $\square$

::: mathlib
`Module.rank_mul_rank_of_isFractionRing_isLocalization` · `Mathlib.LinearAlgebra.Dimension.Domain`

`Module.rank R S * Module.rank S M₁ = Module.rank R M₁`, with `[IsFractionRing S FS]` and `[IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) FS]`. The module `M₁` must be in the universe of `S`; the form with `Cardinal.lift` removes this condition.

<?decl Module.rank_mul_rank_of_isFractionRing_isLocalization?>
:::

::: mathlib
`Module.rank_mul_rank_of_field_isLocalization` · `Mathlib.LinearAlgebra.Dimension.Domain`

The same tower law when `FS` is a `Field`: a localization of $S$ that is a field is the field of fractions of $S$.

<?decl Module.rank_mul_rank_of_field_isLocalization?>
:::

**Corollary (Algebraic extensions).** If $S$ is algebraic over $R$, then $\operatorname{rank}_R S \cdot \operatorname{rank}_S M = \operatorname{rank}_R M$.

*Proof.* A domain that is algebraic over a field is a field. The ring $F_S$ is algebraic over $K$, so it is a field, and the theorem applies. $\square$

::: mathlib
`Algebra.IsAlgebraic.rank_mul_rank` · `Mathlib.LinearAlgebra.Dimension.Domain`

`Module.rank R S * Module.rank S M₁ = Module.rank R M₁` for `[Algebra.IsAlgebraic R S]`. The form for `finrank` is `Algebra.IsAlgebraic.finrank_mul_finrank`.

<?decl Algebra.IsAlgebraic.rank_mul_rank?>
:::

**Theorem (Tower law for torsion free modules).** If $M$ is torsion free over $S$, then the tower law holds for the ranks cut to $\mathbb{N} \cup \{\infty\}$, with all infinite cardinals sent to $\infty$.

*Proof idea.* If $\operatorname{rank}_R S$ is finite, then $F_S$ is a domain of finite dimension over $K$, so it is a field, and the theorem applies. If $\operatorname{rank}_R S$ is infinite, take $m \ne 0$ in $M$. The map $s \mapsto s m$ is injective, because $M$ is torsion free, so $\operatorname{rank}_R M \ge \operatorname{rank}_R S$ is infinite too. If $M = 0$, both sides are $0$. $\square$

::: mathlib
`Module.IsTorsionFree.erank_mul_erank` · `Mathlib.LinearAlgebra.Dimension.Domain`

`toENat (rank R S) * toENat (rank S M) = toENat (rank R M)` for `[Module.IsTorsionFree S M]`, with `Cardinal.toENat`.

<?decl Module.IsTorsionFree.erank_mul_erank?>
:::

::: mathlib
`Module.IsTorsionFree.finrank_mul_finrank` · `Mathlib.LinearAlgebra.Dimension.Domain`

`finrank R S * finrank S M = finrank R M` for `[Module.IsTorsionFree S M]`, with no freeness. It follows from the form above, since `finrank` is `0` for an infinite rank.

<?decl Module.IsTorsionFree.finrank_mul_finrank?>
:::

### Examples

**Example (Rank-nullity over $\mathbb{Z}$).** Let $M = \mathbb{Q}$ and $N = \mathbb{Z}$ as $\mathbb{Z}$-modules. Two nonzero rationals $a / b$ and $c / d$ satisfy $(b c) \cdot \tfrac{a}{b} - (a d) \cdot \tfrac{c}{d} = 0$, so $\operatorname{rank}_{\mathbb{Z}} \mathbb{Q} = 1$. Each element of $\mathbb{Q} / \mathbb{Z}$ has finite order, so $\operatorname{rank}(\mathbb{Q} / \mathbb{Z}) = 0$. The theorem over a domain gives $0 + 1 = 1$. The module $\mathbb{Q}$ is not free over $\mathbb{Z}$, so a proof with bases does not apply here.

**Counterexample (Zero divisors).** Let $R = \mathbb{Z}/6$, $M = R$ and $N = 2R = \{0, 2, 4\}$. The module $M$ has the basis $\{1\}$, so $\operatorname{rank} M = 1$. In $N$, each element $x$ satisfies $3 x = 0$ with $3 \ne 0$, so no nonempty set is independent and $\operatorname{rank} N = 0$. In $M / N \cong \mathbb{Z}/2$, the element $\bar{1}$ satisfies $2 \cdot \bar{1} = 0$, so $\operatorname{rank}(M / N) = 0$. The inequality is strict: $0 + 0 < 1$.

**Example (Torsion).** Let $A = \mathbb{Z} \oplus \mathbb{Z}/6$. Its torsion subgroup is $T = 0 \oplus \mathbb{Z}/6$, and $A / T \cong \mathbb{Z}$. The vector $(1, 0)$ is independent, and two vectors $(a, x)$ and $(b, y)$ satisfy $6 b \cdot (a, x) - 6 a \cdot (b, y) = 0$. So $\operatorname{finrank}_{\mathbb{Z}} A = 1 = \operatorname{finrank}_{\mathbb{Z}}(A / T)$, as the corollary on abelian groups says.

**Example (A tower with a module that is not free).** Let $R = \mathbb{Z}$, $S = \mathbb{Z}[i]$ and $M = \mathbb{Q}(i)$. The ring $S$ is algebraic over $\mathbb{Z}$, since $i^2 + 1 = 0$, and $\operatorname{rank}_{\mathbb{Z}} S = 2$ with the basis $1, i$. Two nonzero elements $x, y$ of $\mathbb{Q}(i)$ have the quotient $x / y = u / w$ with $u, w \in \mathbb{Z}[i]$, so $w x - u y = 0$. Hence $\operatorname{rank}_S M = 1$. The corollary on algebraic extensions gives $\operatorname{rank}_{\mathbb{Z}} \mathbb{Q}(i) = 2 \cdot 1 = 2$. This agrees with the lemma on localization: $\mathbb{Q}(i)$ is the localization of $\mathbb{Z}^2 \cong \mathbb{Z}[i]$ at the nonzero integers, and it has dimension $2$ over $\mathbb{Q}$.

### The library around it

The general rank-nullity theorems are in `Mathlib.LinearAlgebra.Dimension.RankNullity`, and they assume the class `HasRankNullity`. This section gives its two instances and the tools around them.

- `DivisionRing.hasRankNullity`: the instance of `HasRankNullity K` for a division ring `K`.
- `IsDomain.hasRankNullity`: the instance for a commutative domain.
- `IsLocalization.rank_eq` and `IsFractionRing.rank_right_eq`: the rank over a localization of the ring of scalars is the rank over the ring.
- `exists_set_linearIndependent_of_isDomain`: over a domain, an independent set has the cardinal of the rank, so the supremum is reached.
- `Module.rank_eq_zero_iff_isTorsion`: over a domain, the rank is $0$ if and only if the module is torsion.
- `Module.finrank_mul_finrank_of_field_isLocalization` and `Algebra.IsAlgebraic.finrank_mul_finrank`: the forms of the tower laws for `finrank`.

### Exercises

1. (A) Compute $\operatorname{rank}_{\mathbb{Z}}(\mathbb{Z}^2 / N)$ for $N$ the subgroup generated by $(2, 4)$, with the theorem over a domain.
2. (A) Show that $\operatorname{rank}_{\mathbb{Z}}(\mathbb{Z}/n) = 0$ for $n \ge 2$, and that $\operatorname{rank}_{\mathbb{Z}} \mathbb{Q}^2 = 2$.
3. (A) Give a module over $\mathbb{Z}/4$ in which the vector $2$ is not zero but is not independent.
4. (B) Show that $\operatorname{rank}_{\mathbb{Z}} \mathbb{Z}[X] = \aleph_0$, and that $\operatorname{rank}_{\mathbb{Z}[X]} \mathbb{Q}(X) = 1$.
5. (B) Let $R$ be a domain with the field of fractions $K$. Show that $\operatorname{rank}_R K = 1$, and that $K$ is a free $R$-module only if $K = R$.
6. (B) Find a nontrivial commutative ring $R$, a module $M$ and a submodule $N$ with $\operatorname{rank} N = 1$ and $\operatorname{rank} M = 1$, but $\operatorname{rank}(M / N) = 0$. Is this compatible with the half of rank-nullity?
7. (B) Use the tower law over domains to compute $\operatorname{rank}_{\mathbb{Z}} \mathbb{Q}(\sqrt{2}, i)$, with $S = \mathbb{Z}[\sqrt{2}]$.
8. (C) Let $R$ be a domain, $M$ a module and $T$ its torsion submodule. Show that $M / T$ is torsion free and that $\operatorname{rank}(M / T) = \operatorname{rank} M$. Then show that $M$ is torsion if and only if its rank is $0$.

### Notes and history

The rank of a module over a commutative domain, as the dimension of its localization at the nonzero elements, is a classical tool for abelian groups and for modules over Dedekind domains. Over a noncommutative ring, the localization needs the Ore condition, and Mathlib proves that a domain without it has infinite rank. Mathlib defines the rank for each ring as a supremum of independent sets. The two laws of this section show that this definition gives the expected values over domains, while rings with zero divisors keep only the inequality.

### Reference

<?reference?>
