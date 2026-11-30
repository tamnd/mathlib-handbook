---
title: The modular character, quotient measures and Følner families
kind: theory
modules:
  - Mathlib.MeasureTheory.Group.ModularCharacter
  - Mathlib.MeasureTheory.Measure.Haar.Quotient
  - Mathlib.MeasureTheory.Group.FoelnerFilter
explains:
  E3: [MeasureTheory.Measure.modularCharacter, IsFoelner.amenable]
  E2: [MeasureTheory.Measure.modularCharacterFun, MeasureTheory.Measure.modularCharacterFun_eq_haarScalarFactor, MeasureTheory.QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient, MeasureTheory.QuotientMeasureEqMeasurePreimage.mulInvariantMeasure_quotient, MeasureTheory.QuotientMeasureEqMeasurePreimage.haarMeasure_quotient, MeasureTheory.leftInvariantIsQuotientMeasureEqMeasurePreimage, isFoelner_iff_tendsto, amenable_of_maxFoelner_neBot]
  E1: auto
lower:
  MeasureTheory.Measure.modularCharacterFun: "the function under modularCharacter, which carries the E3 treatment"
  MeasureTheory.Measure.modularCharacterFun_eq_haarScalarFactor: "the independence of the choice of Haar measure, a step in the proof that modularCharacter is a homomorphism"
  MeasureTheory.QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient: "the invariance of a quotient measure under the group, a short consequence of left invariance"
  MeasureTheory.QuotientMeasureEqMeasurePreimage.mulInvariantMeasure_quotient: "the form of smulInvariantMeasure_quotient for a normal subgroup, where the quotient is a group"
  MeasureTheory.QuotientMeasureEqMeasurePreimage.haarMeasure_quotient: "a criterion for a quotient measure to be a Haar measure; the theory of lattices in groups belongs to another volume"
  MeasureTheory.leftInvariantIsQuotientMeasureEqMeasurePreimage: "the converse of mulInvariantMeasure_quotient, by the uniqueness of invariant measures"
  isFoelner_iff_tendsto: "a reformulation of IsFoelner with the filter maxFoelner, proved by unfolding the definitions"
  amenable_of_maxFoelner_neBot: "the form of IsFoelner.amenable for the filter maxFoelner"
families: []
requires: [V13, V18.C02, V18.C03, V18.C05, V18.C08]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The modular character, quotient measures and Følner families

### Overview

A left Haar measure $\mu$ on a locally compact group $G$ is invariant under left translations. A right translation $x \mapsto x g$ moves it to another left invariant measure, so by the uniqueness of Haar measure (Chapter 3, Section 7) it multiplies $\mu$ by a number $\Delta(g) > 0$. This number does not depend on $\mu$, and $g \mapsto \Delta(g)$ is a homomorphism to the positive reals, the modular character. The group is unimodular when $\Delta = 1$. Section 1 of this chapter names the modular character; this section proves its properties.

Unimodular groups are the setting of the second part. A countable subgroup $\Gamma$ with a fundamental domain gives a measure on the space $G/\Gamma$ of cosets. The section proves that this measure is invariant under $G$, that it is a Haar measure under conditions, and that an invariant measure with the right total mass is the quotient measure.

The third part treats Følner families: sets that are almost invariant under a group action. A Følner family gives a finitely additive invariant probability on all subsets, an invariant mean. This is one of the definitions of an amenable group action.

### Definitions

Let $G$ be a locally compact Hausdorff group with its Borel sets. For a measure $\mu$ on $G$ and $g \in G$, write $R_g \mu$ for the image of $\mu$ under $x \mapsto x g$, so that $R_g \mu(A) = \mu(A g^{-1})$. If $\mu$ is a Haar measure, then so is $R_g \mu$: $R_g \mu(h A) = \mu(h A g^{-1}) = \mu(A g^{-1})$, the set $K g^{-1}$ is compact for compact $K$, and $U g^{-1}$ is open for open $U$. Chapter 3, Section 7 defines the scalar factor $c(\mu', \mu) = \int f \, d\mu' / \int f \, d\mu$ for a fixed continuous $f \ge 0$ with compact support and $f(1) > 0$, and it chooses one Haar measure $\mu_0$.

**Definition (Modular character).** The modular character of $G$ is the function $\Delta : G \to (0, \infty)$ with
$$\Delta(g) = c(R_g \mu_0, \mu_0) = \frac{\int f(x g) \, d\mu_0(x)}{\int f \, d\mu_0}.$$
The group $G$ is *unimodular* when $\Delta(g) = 1$ for every $g$.

The second form of $\Delta(g)$ comes from the formula for the integral against an image measure (Chapter 5). The propositions below show that $\Delta$ does not depend on $\mu_0$ and that it is a homomorphism from $G$ to the multiplicative group of positive reals.

::: mathlib
`MeasureTheory.Measure.modularCharacter` · `Mathlib.MeasureTheory.Group.ModularCharacter`

The homomorphism `modularCharacter : G →* ℝ≥0` has the function `MeasureTheory.Measure.modularCharacterFun` under it. That function is `haarScalarFactor (map (· * g) haar) haar`, with the chosen Haar measure `MeasureTheory.Measure.haar`. Mathlib asks for a topological group that is locally compact; the measurable structure is the Borel one, fixed inside the definition.

<?decl MeasureTheory.Measure.modularCharacter?>
:::

Some texts define the modular function with $\mu(A g) = \Delta(g) \mu(A)$. That function is $g \mapsto \Delta(g^{-1})$, the inverse of the character of this section.

For the second part, let $\Gamma$ be a subgroup of $G$. It acts on $G$ on the right, by $x \mapsto x \gamma$. Let $\nu$ be a measure on $G$ and $\pi : G \to G/\Gamma$ the quotient map, $\pi(x) = x \Gamma$. A *fundamental domain* for this action is a set $\mathcal{F}$ as in Section 5 of this chapter, with right translates $\mathcal{F} \gamma$ in place of $\ell + F$.

**Definition (Quotient measure).** Suppose that the action of $\Gamma$ has a fundamental domain for $\nu$. A measure $\mu$ on $G/\Gamma$ is a *quotient measure* of $\nu$ if $\mu(V) = \nu(\pi^{-1}(V) \cap \mathcal{F})$ for every measurable $V \subseteq G/\Gamma$ and every fundamental domain $\mathcal{F}$.

When $\nu$ is invariant under the action, the value does not depend on $\mathcal{F}$: the indicator function of $\pi^{-1}(V)$ is invariant, and Section 2 of this chapter states that the integral of an invariant function over a fundamental domain does not depend on the domain. The *covolume* of $\Gamma$ is $\nu(\mathcal{F})$, the total mass of the quotient measure.

For the third part, let a group $G$ act on a measure space $(X, \mu)$, with $\mu(g A) = \mu(A)$ for $g \in G$ and $A \subseteq X$. Write $A \,\triangle\, B$ for the symmetric difference.

**Definition (Følner family).** Let $l$ be a filter on a set $I$. A family $(F_i)_{i \in I}$ of subsets of $X$ is a *Følner family* along $l$ if, for $i$ in a set of $l$, the set $F_i$ is measurable with $0 < \mu(F_i) < \infty$, and if for each $g \in G$
$$\frac{\mu(g F_i \,\triangle\, F_i)}{\mu(F_i)} \to 0 \quad \text{along } l.$$

The *maximal Følner filter* is the filter on subsets of $X$ that the sets of $\{A : A \text{ measurable}, 0 < \mu(A) < \infty\}$ and the sets $\{A : \mu(g A \triangle A)/\mu(A) < \varepsilon\}$, for $g \in G$ and $\varepsilon > 0$, generate. An *invariant mean* is a function $m$ on all subsets of $X$ with values in $[0, \infty]$, with $m(X) = 1$, $m(s \cup t) = m(s) + m(t)$ for disjoint $s, t$ with $t$ measurable, and $m(g s) = m(s)$ for all $g$ and $s$.

### Theorems and proofs

#### The modular character

**Proposition (Independence of the Haar measure).** For every Haar measure $\mu$ on $G$ and every $g \in G$, $\Delta(g) = c(R_g \mu, \mu)$.

*Proof.* Let $f$ be the function of the definition of the scalar factor. The function $x \mapsto f(x g)$ is continuous with compact support, since its support is the support of $f$ times $g^{-1}$. Put $k = c(\mu_0, \mu) > 0$. Theorem 2 of Chapter 3, Section 7 gives $\int h \, d\mu_0 = k \int h \, d\mu$ for every continuous $h$ with compact support. Apply it to $h = f$ and to $h = f(\cdot\, g)$:
$$\Delta(g) = \frac{\int f(x g) \, d\mu_0(x)}{\int f \, d\mu_0} = \frac{k \int f(x g) \, d\mu(x)}{k \int f \, d\mu} = c(R_g \mu, \mu). \qquad \square$$

**Theorem (The modular character is a homomorphism).** For all $g, h \in G$, $\Delta(g) > 0$, $\Delta(1) = 1$ and $\Delta(g h) = \Delta(g) \Delta(h)$. If $\mu$ is an inner regular Haar measure, then $R_g \mu = \Delta(g) \mu$, that is, $\mu(A g^{-1}) = \Delta(g) \mu(A)$ for every Borel set $A$.

*Proof.* The integral $\int f \, d\nu$ is positive for every Haar measure $\nu$, as in the definition of the scalar factor. With $\nu = R_g \mu_0$ this gives $\Delta(g) > 0$. Since $R_1 \mu_0 = \mu_0$, $\Delta(1) = 1$. The map $x \mapsto x g h$ is $x \mapsto x g$ followed by $x \mapsto x h$, so $R_{gh} \mu_0 = R_h (R_g \mu_0)$. Put $\nu = R_g \mu_0$, a Haar measure. Then
$$\Delta(g h) = \frac{\int f(x g h) \, d\mu_0(x)}{\int f(x g) \, d\mu_0(x)} \cdot \frac{\int f(x g) \, d\mu_0(x)}{\int f \, d\mu_0} = \frac{\int f(y h) \, d\nu(y)}{\int f \, d\nu} \cdot \Delta(g).$$
The first factor is $c(R_h \nu, \nu)$, which is $\Delta(h)$ by the previous proposition applied to $\nu$. For the last claim, $R_g \mu$ is a left invariant measure, finite on compact sets, and inner regular, because $x \mapsto x g^{-1}$ is a homeomorphism. Theorem 4 of Chapter 3, Section 7 gives $R_g \mu = c(R_g \mu, \mu) \, \mu$, and the factor is $\Delta(g)$ by the previous proposition. $\square$

**Corollary (Unimodular groups).** A commutative group and a compact group are unimodular.

*Proof.* If $G$ is commutative, then $R_g \mu_0$ is the image of $\mu_0$ under the left translation by $g$, which is $\mu_0$. So $\Delta(g) = c(\mu_0, \mu_0) = 1$. If $G$ is compact, take $f = 1$, which is continuous with compact support and $f(1) > 0$. Then $\Delta(g) = \mu_0(G) / \mu_0(G) = 1$, where $\mu_0(G) > 0$ because $G$ is open and not empty, and $\mu_0(G) < \infty$ because $G$ is compact. $\square$

#### Quotient measures

In this part, $G$ is a topological group whose topology comes from a complete separable metric, $\Gamma$ is a subgroup, the quotient $G/\Gamma$ is Hausdorff with a countable base, $\nu$ is a left invariant measure on $G$ such that the right action of $\Gamma$ has a fundamental domain, and $\mu$ is a quotient measure of $\nu$. The group $G$ acts on $G/\Gamma$ by $g \cdot x\Gamma = g x \Gamma$.

**Proposition (Invariance of the quotient measure).** For every $g \in G$ and every measurable $V \subseteq G/\Gamma$, $\mu(g \cdot V) = \mu(V)$.

*Proof.* Let $\mathcal{F}$ be a fundamental domain. Left multiplication by $g$ commutes with the right action of $\Gamma$ and preserves $\nu$, so $g \mathcal{F}$ is again a fundamental domain. Also $\pi^{-1}(g \cdot V) = g \, \pi^{-1}(V)$. By left invariance,
$$\mu(g \cdot V) = \nu(g \pi^{-1}(V) \cap g \mathcal{F}) = \nu(g (\pi^{-1}(V) \cap \mathcal{F})) = \nu(\pi^{-1}(V) \cap \mathcal{F}) = \mu(V),$$
where the first equality uses the domain $g \mathcal{F}$. $\square$

**Corollary (Normal subgroups).** If $\Gamma$ is normal, then $G/\Gamma$ is a group, and $\mu$ is a left invariant measure on it.

*Proof.* Left multiplication by $x\Gamma$ in the group $G/\Gamma$ is the action of $x$, so the previous proposition applies. $\square$

**Proposition (A Haar measure on the quotient).** Let $\Gamma$ be normal and countable, $G$ locally compact, $\nu$ a Haar measure that is also right invariant, and $\mu$ a finite quotient measure of $\nu$. Then $\mu$ is a Haar measure on $G/\Gamma$.

*Proof.* By the corollary, $\mu$ is left invariant, and it is finite, so it is finite on compact sets. Let $V \subseteq G/\Gamma$ be open and nonempty. Then $\pi^{-1}(V)$ is open and nonempty, so $\nu(\pi^{-1}(V)) > 0$. The set $\pi^{-1}(V)$ is a union of cosets, so it is the union of the sets $(\pi^{-1}(V) \cap \mathcal{F}) \gamma$, $\gamma \in \Gamma$, up to a null set. By right invariance each of them has the measure $\nu(\pi^{-1}(V) \cap \mathcal{F}) = \mu(V)$. If $\mu(V) = 0$, the countable union would be null. So $\mu(V) > 0$. $\square$

**Proposition (A converse).** Let $\Gamma$ be normal and countable, let $\nu$ be left and right invariant and $\sigma$-finite, and let $\mu$ be a finite left invariant measure on $G/\Gamma$ whose total mass is the covolume $\nu(\mathcal{F})$. Then $\mu$ is a quotient measure of $\nu$.

*Proof idea.* The image $\mu'$ of $\nu$ restricted to $\mathcal{F}$ is a quotient measure, so it is left invariant by the corollary. Two left invariant $\sigma$-finite measures are proportional, by the uniqueness theorem of Section 1 of this chapter: $\mu = \frac{\mu(G/\Gamma)}{\mu'(G/\Gamma)} \mu'$ when the masses are finite and not $0$. The two masses are equal by hypothesis, so $\mu = \mu'$. If the covolume is $0$, both measures are $0$. $\square$

#### Følner families and invariant means

**Theorem (Følner families give invariant means).** Let $G$ act on $(X, \mu)$ with $\mu(g A) = \mu(A)$ for all $g$ and $A$, and let $(F_i)$ be a Følner family along a filter $l \ne \bot$. Then $X$ has an invariant mean.

*Proof.* Every proper filter is contained in an ultrafilter, a well known fact of set theory. Let $u$ be an ultrafilter that contains $l$. Each condition of a Følner family is a statement that holds on a set of $l$ or a limit along $l$, so it holds along $u$ too. For $s \subseteq X$ put
$$d_i(s) = \frac{\mu(s \cap F_i)}{\mu(F_i)}.$$
For $i$ in a set of $u$, $0 < \mu(F_i) < \infty$, so $d_i(s) \in [0, 1]$. An ultrafilter on the compact interval $[0, 1]$ converges, another well known fact of topology. So $d_i(s)$ has a limit $m(s)$ along $u$. The function $m$ has the three properties of an invariant mean.

1. For $s = X$, $d_i(X) = 1$ for $i$ in a set of $u$, so $m(X) = 1$.
2. Let $s$ and $t$ be disjoint with $t$ measurable. For $i$ in a set of $u$, $F_i$ is measurable, so $t \cap F_i$ is measurable and disjoint from $s \cap F_i$. Additivity of $\mu$ for one measurable part (Chapter 2) gives $d_i(s \cup t) = d_i(s) + d_i(t)$. Pass to the limit.
3. Let $g \in G$. By invariance, $\mu(g s \cap F_i) = \mu(g(s \cap g^{-1} F_i)) = \mu(s \cap g^{-1} F_i)$. Both $s \cap g^{-1} F_i$ and $s \cap F_i$ have finite measure, at most $\mu(F_i)$. Their symmetric difference lies in $g^{-1} F_i \,\triangle\, F_i$, so
$$|d_i(g s) - d_i(s)| \le \frac{\mu(g^{-1} F_i \,\triangle\, F_i)}{\mu(F_i)},$$
which tends to $0$ by the Følner condition for $g^{-1}$. So $m(g s) = m(s)$.

So $m$ is an invariant mean. $\square$

::: mathlib
`IsFoelner.amenable` · `Mathlib.MeasureTheory.Group.FoelnerFilter`

The hypotheses are `IsFoelner G μ l F`, `[SMulInvariantMeasure G X μ]` and `[NeBot l]`. The conclusion gives `m : Set X → ℝ≥0∞` with the three properties of an invariant mean. The proof takes `IsFoelner.mean μ (Ultrafilter.of l) F`, the limit of the densities along an ultrafilter.

<?decl IsFoelner.amenable?>
:::

**Proposition (The maximal Følner filter).** A family $(F_i)$ is a Følner family along $l$ if and only if $i \mapsto F_i$ tends to the maximal Følner filter along $l$.

*Proof.* A map tends to a filter generated by some sets exactly when the preimage of each generating set is in $l$. For the set of measurable $A$ with $0 < \mu(A) < \infty$, this is the first condition. For the sets $\{A : \mu(g A \triangle A)/\mu(A) < \varepsilon\}$, it says that the ratio for $g$ tends to $0$ along $l$. $\square$

**Corollary (A nontrivial maximal filter).** If the maximal Følner filter is not $\bot$, then $X$ has an invariant mean.

*Proof.* By the proposition, the identity family along the maximal Følner filter is a Følner family. Apply the theorem. $\square$

### Examples

**Example (The ax + b group).** Let $G = \{(a, b) : a > 0, b \in \mathbb{R}\}$ with $(a, b)(a', b') = (a a', a b' + b)$, a locally compact group as an open subset of $\mathbb{R}^2$. Left multiplication by $(a_0, b_0)$ is $(a, b) \mapsto (a_0 a, a_0 b + b_0)$, with Jacobian determinant $a_0^2$. By the change of variables formula of Chapter 8, Section 2, the measure $\mu = a^{-2} \, da \, db$ is left invariant, so it is a Haar measure. Right multiplication by $g = (a_0, b_0)$ is $(a, b) \mapsto (a a_0, a b_0 + b)$, with Jacobian determinant $a_0$. The image of $\mu$ has the density $(a/a_0)^{-2} / a_0 = a_0 a^{-2}$ at $(a, b)$. So $R_g \mu = a_0 \mu$ and $\Delta(a_0, b_0) = a_0$. The group is not unimodular, and $\mu$ is not right invariant.

**Example (Commutative and compact groups).** On $\mathbb{R}^n$, on $\mathbb{Z}$ and on the circle $\mathbb{R}/\mathbb{Z}$, the modular character is $1$ by the corollary on unimodular groups. On a discrete group, the counting measure is left and right invariant, so $\Delta = 1$ also for a discrete group that is not commutative.

**Example (The circle as a quotient).** Let $G = \mathbb{R}$, $\Gamma = \mathbb{Z}$ and $\nu$ Lebesgue measure, with fundamental domain $[0, 1)$. The quotient measure is $\mu(V) = \lambda(\pi^{-1}(V) \cap [0, 1))$ on $\mathbb{R}/\mathbb{Z}$. It has mass $1$ and it is a Haar measure on the circle, by the proposition on a Haar measure on the quotient. Every finite translation invariant measure of mass $1$ on the circle is this one, by the converse.

**Example (Intervals).** Let $\mathbb{Z}$ act on $\mathbb{R}$ by translation, with Lebesgue measure, and $F_n = [-n, n]$. For $g \in \mathbb{Z}$ and $n \ge |g|$, the set $(g + F_n) \triangle F_n$ is two intervals of length $|g|$, so
$$\frac{\lambda((g + F_n) \triangle F_n)}{\lambda(F_n)} = \frac{2 |g|}{2 n} \to 0.$$
So $(F_n)$ is a Følner family along $n \to \infty$, and the theorem gives an invariant mean on all subsets of $\mathbb{R}$, finitely additive but not countably additive: it gives $0$ to each bounded set and $1$ to $\mathbb{R}$.

### The library around it

The file `Mathlib.MeasureTheory.Group.ModularCharacter` has:

- `MeasureTheory.Measure.modularCharacterFun`: the function $\Delta$, defined with the chosen Haar measure.
- `MeasureTheory.Measure.modularCharacterFun_eq_haarScalarFactor`: for every Haar measure `μ`, the value at `g` is `haarScalarFactor (map (· * g) μ) μ`, the proposition on independence.

The rules of the theorem are `MeasureTheory.Measure.modularCharacterFun_pos`, `MeasureTheory.Measure.modularCharacterFun_map_mul` and `MeasureTheory.Measure.map_right_mul_eq_modularCharacterFun_smul`, which needs `InnerRegular μ`.

The file `Mathlib.MeasureTheory.Measure.Haar.Quotient` uses the class `MeasureTheory.QuotientMeasureEqMeasurePreimage ν μ` for a quotient measure, and `MeasureTheory.HasFundamentalDomain` with the opposite group `Γ.op` for the right action:

- `MeasureTheory.QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient`: the quotient measure is a `SMulInvariantMeasure G (G ⧸ Γ) μ`, the proposition on invariance.
- `MeasureTheory.QuotientMeasureEqMeasurePreimage.mulInvariantMeasure_quotient`: for a normal subgroup, `μ.IsMulLeftInvariant`, the corollary on normal subgroups.
- `MeasureTheory.QuotientMeasureEqMeasurePreimage.haarMeasure_quotient`: for a countable normal subgroup, a Haar measure `ν` that is right invariant and a finite `μ`, `μ.IsHaarMeasure`.
- `MeasureTheory.leftInvariantIsQuotientMeasureEqMeasurePreimage`: a finite left invariant `μ` with `covolume Γ.op G ν = μ univ` is a quotient measure, the converse.

The file `Mathlib.MeasureTheory.Group.FoelnerFilter` has, besides the theorem:

- `isFoelner_iff_tendsto`: `IsFoelner G μ l F` holds if and only if `F` tends to `maxFoelner G μ` along `l`.
- `amenable_of_maxFoelner_neBot`: under `[NeBot (maxFoelner G μ)]`, an invariant mean exists, the corollary on a nontrivial maximal filter.

Common errors of a learner:

- Using the modular function of a text with $\mu(A g) = \Delta(g) \mu(A)$. Mathlib uses the image under $x \mapsto x g$, which gives the inverse.
- Expecting a countably additive invariant measure from a Følner family. The mean is only finitely additive.

### Exercises

1. (A) Show that $\Delta(g^{-1}) = \Delta(g)^{-1}$.
2. (A) Show that $\Delta(h g h^{-1}) = \Delta(g)$, so $\Delta$ is $1$ on each commutator $g h g^{-1} h^{-1}$.
3. (B) For the ax + b group, show that the measure $a^{-1} \, da \, db$ is right invariant, and that it is the image of $\mu = a^{-2} \, da \, db$ under $x \mapsto x^{-1}$.
4. (B) Show that the squares $\{-n, \dots, n\}^2$ form a Følner family for $\mathbb{Z}^2$ acting on itself with the counting measure.
5. (B) Show that on a space of finite measure that is not $0$, the constant family $F_i = X$ is a Følner family, and find the invariant mean that it gives.
6. (C) Let $\Gamma = \mathbb{Z}^n$ in $G = \mathbb{R}^n$. Show that the quotient measure of Lebesgue measure on the torus $\mathbb{R}^n / \mathbb{Z}^n$ is the image of Lebesgue measure on $[0, 1)^n$, and compute its mass.

### Notes and history

The modular function goes back to the construction of invariant integrals on locally compact groups. A group that carries a lattice $\Gamma$ of finite covolume is unimodular, and quotients $G/\Gamma$ of finite volume are the setting of the theory of automorphic forms. Følner gave the condition of almost invariant sets as an equivalent form of amenability for discrete groups. The free group on two generators has no Følner family for the counting measure.

### Reference

<?reference?>
