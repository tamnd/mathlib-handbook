---
title: The class group
kind: theory
modules:
  - Mathlib.RingTheory.ClassGroup.Basic
  - Mathlib.RingTheory.ClassGroup.ExtendedHom
  - Mathlib.RingTheory.DedekindDomain.PID
  - Mathlib.RingTheory.ClassGroup
  - Mathlib.RingTheory.PicardGroup
explains:
  E3: [ClassGroup, ClassGroup.mk0, card_classGroup_eq_one_iff, ClassGroup.extendedHom, IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid]
  E2: [toPrincipalIdeal, ClassGroup.mk, ClassGroup.equiv, ClassGroup.mk_eq_one_iff, ClassGroup.mk0_eq_one_iff, card_classGroup_eq_one, instFintypeClassGroupOfIsPrincipalIdealRing, ClassGroup.isPrincipal_pow_card, ClassGroup.exists_pow_isPrincipal, ClassGroup.mulEquiv, IsPrincipalIdealRing.of_finite_primes, Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime, Ideal.IsPrincipal.of_finite_maximals_of_isUnit, ClassGroup.mk0_eq_quotientMk, ClassGroup.map, ClassGroup.map_id, ClassGroup.map_map, ClassGroup.map_mk0, ClassGroup.extendedHom_mk, ClassGroup.extendedHom_mk0, ClassGroup.extendedHom_comp, ClassGroup.extendedHom_eq_one_of_forall_isPrincipal, Module.Invertible.right, Module.Invertible.free_iff_linearEquiv, Submodule.ker_unitsToPic, Submodule.range_unitsToPic]
  E1: auto
lower:
  toPrincipalIdeal: "the group map from the units of the fraction field to the fractional ideals, an auxiliary map in the definition of ClassGroup"
  IsPrincipalIdealRing.of_finite_primes: "the PID property of a semilocal Dedekind domain, a corollary of Ideal.IsPrincipal.of_finite_maximals_of_isUnit"
  Ideal.IsPrincipal.of_finite_maximals_of_isUnit: "a lemma on invertible ideals of a semilocal ring, a tool for IsPrincipalIdealRing.of_finite_primes"
  ClassGroup.mk0_eq_quotientMk: "the agreement of two descriptions of the class of an ideal, a check of definitions"
  ClassGroup.map: "the class group map along an injective ring map, the general form of ClassGroup.extendedHom, which has E3 here"
  ClassGroup.map_id: "the identity rule for ClassGroup.map, a check of definitions"
  ClassGroup.map_map: "the composition rule for ClassGroup.map, a short check from the definition"
  ClassGroup.map_mk0: "the value of ClassGroup.map on the class of an ideal, a computation rule"
  ClassGroup.extendedHom_mk: "the value of ClassGroup.extendedHom on the class of a fractional ideal, by definition"
  ClassGroup.extendedHom_mk0: "the value of ClassGroup.extendedHom on the class of an ideal, a computation rule"
  ClassGroup.extendedHom_comp: "the tower rule for ClassGroup.extendedHom, a short consequence of the surjectivity of ClassGroup.mk0"
  ClassGroup.extendedHom_eq_one_of_forall_isPrincipal: "a criterion for the triviality of ClassGroup.extendedHom, a short consequence of the surjectivity of ClassGroup.mk0"
  Module.Invertible.right: "the invertibility of a tensor inverse, a basic lemma of the Picard group"
  Module.Invertible.free_iff_linearEquiv: "the free invertible modules are the trivial ones, a basic lemma of the Picard group"
  Submodule.ker_unitsToPic: "the kernel of the map from unit submodules to the Picard group, one half of an exact sequence that gives ClassGroup.equivPic"
  Submodule.range_unitsToPic: "the image of the map from unit submodules to the Picard group, one half of an exact sequence that gives ClassGroup.equivPic"
families: []
requires: [V05, V10.C04]
reads_with: ["MIL"]
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The class group

### Overview

Let $A$ be a domain with fraction field $K$. The invertible fractional ideals of $A$ form a group under multiplication, and the principal fractional ideals $xA$, $x \in K^\times$, form a subgroup. The quotient is the class group $\operatorname{Cl}(A)$. Two invertible ideals lie in the same class when one is the other times a principal fractional ideal.

For a Dedekind domain every nonzero fractional ideal is invertible (Chapter 4, Section 2), so the class group is the group of all nonzero fractional ideals modulo the principal ones. The section proves that $\operatorname{Cl}(A)$ is trivial if and only if $A$ is a PID, and that a Dedekind domain is a UFD if and only if it is a PID. Ring maps induce maps of class groups.

### Definitions

**Definition (Class group).** Let $A$ be a domain with fraction field $K$, $\mathcal I(A)$ the group of invertible fractional ideals, and $\mathcal P(A) = \{xA : x \in K^\times\}$ its subgroup of principal fractional ideals. The class group is $\operatorname{Cl}(A) = \mathcal I(A)/\mathcal P(A)$. The class of $I$ is written $[I]$. When $\operatorname{Cl}(A)$ is finite, its order is the class number $h(A)$.

**Proposition (Principal fractional ideals).** The map $K^\times \to \mathcal I(A)$, $x \mapsto xA$, is a group map with kernel $A^\times$.

*Proof.* The ideal $xA$ is invertible with inverse $x^{-1}A$, and $(xy)A = (xA)(yA)$. If $xA = A$, then $x \in A$ and $1 = xa$ for some $a \in A$, so $x$ is a unit. Conversely, $uA = A$ for a unit $u$. $\square$

So there is an exact sequence
$$1 \to A^\times \to K^\times \to \mathcal I(A) \to \operatorname{Cl}(A) \to 1.$$

::: mathlib
`ClassGroup` · `Mathlib.RingTheory.ClassGroup.Basic`

`ClassGroup R` is the quotient of the units of `FractionalIdeal R⁰ (FractionRing R)` by the range of `toPrincipalIdeal R (FractionRing R) : Kˣ →* (FractionalIdeal R⁰ K)ˣ`. It is defined for any domain, with the canonical fraction field. The class of a unit fractional ideal for any fraction field `K` is `ClassGroup.mk K`, and `ClassGroup.equiv K` identifies `ClassGroup R` with the quotient built from `K`. An instance gives the commutative group structure.

<?decl ClassGroup?>
:::

For a Dedekind domain, every class contains an integral ideal: if $I = d^{-1}J$ with $J$ an ideal, then $[I] = [J]$, since $d^{-1}A$ is principal. So it is enough to work with nonzero ideals of $A$, and $[I] = [J]$ if and only if $xI = yJ$ for some nonzero $x, y \in A$.

::: mathlib
`ClassGroup.mk0` · `Mathlib.RingTheory.ClassGroup.Basic`

For a Dedekind domain, `ClassGroup.mk0 : (Ideal R)⁰ →* ClassGroup R` sends a nonzero ideal to its class. The criteria are `ClassGroup.mk0_eq_one_iff : mk0 ⟨I, hI⟩ = 1 ↔ I.IsPrincipal` and `ClassGroup.mk0_eq_mk0_iff`, which says that two ideals have the same class if and only if `span {x} * I = span {y} * J` for nonzero `x`, `y`. The map is surjective, `ClassGroup.mk0_surjective`. For a fractional ideal, `ClassGroup.mk_eq_one_iff` says that the class is trivial if and only if the submodule is principal.

<?decl ClassGroup.mk0?>
:::

### Theorems and proofs

**Theorem (Trivial class group).** Let $A$ be a Dedekind domain. Then $\operatorname{Cl}(A)$ is trivial if and only if $A$ is a PID.

*Proof.* If $A$ is a PID, every ideal is principal, so every fractional ideal $d^{-1}J$ is principal, and $\operatorname{Cl}(A) = 1$. Conversely, if $\operatorname{Cl}(A) = 1$, every nonzero ideal $I$ has trivial class, so $I = xA$ for some $x \in K^\times$. Since $x = x \cdot 1 \in I \subseteq A$, $x \in A$ and $I$ is a principal ideal. The zero ideal is principal. $\square$

::: mathlib
`card_classGroup_eq_one_iff` · `Mathlib.RingTheory.ClassGroup.Basic`

For a Dedekind domain with `[Fintype (ClassGroup R)]`: `Fintype.card (ClassGroup R) = 1 ↔ IsPrincipalIdealRing R`. The instance `instFintypeClassGroupOfIsPrincipalIdealRing` gives the finiteness for a PID, and `card_classGroup_eq_one` the class number $1$.

<?decl card_classGroup_eq_one_iff?>
:::

**Theorem (UFD and PID).** A Dedekind domain is a UFD if and only if it is a PID.

*Proof.* A PID is a UFD (Volume 9). Conversely, let $A$ be a Dedekind domain that is a UFD. Every nonzero ideal is a product of nonzero primes, so it is enough to show that every nonzero prime $\mathfrak p$ is principal. Take $a \in \mathfrak p$ nonzero, and factor $a$ into prime elements. Since $\mathfrak p$ is prime, it contains one of them, $\pi$. Then $(\pi)$ is a nonzero prime ideal inside $\mathfrak p$, so $(\pi) = \mathfrak p$, because nonzero primes are maximal in a Dedekind domain. $\square$

::: mathlib
`IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid` · `Mathlib.RingTheory.DedekindDomain.PID`

For a Dedekind domain `R` with `[UniqueFactorizationMonoid R]`, the instance `IsPrincipalIdealRing R`. The same file proves `IsPrincipalIdealRing.of_finite_primes`: a Dedekind domain with finitely many primes is a PID.

<?decl IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid?>
:::

**Theorem (Torsion).** Let $A$ be a Dedekind domain with finite class group of order $h$. For every nonzero ideal $I$, the ideal $I^h$ is principal. If $I^n$ is principal for some $n$ prime to $h$, then $I$ is principal.

*Proof.* In a finite group of order $h$, $g^h = 1$ for every $g$ (Lagrange, Volume 5), and $[I]^h = [I^h]$. For the second claim, $[I]^n = 1$ and $[I]^h = 1$ with $\gcd(n, h) = 1$. Write $1 = un + vh$; then $[I] = ([I]^n)^u ([I]^h)^v = 1$. $\square$

::: mathlib
`ClassGroup.isPrincipal_pow_card` · `Mathlib.RingTheory.ClassGroup.Basic`

`(I ^ Nat.card (ClassGroup R)).IsPrincipal` for every ideal `I` of a Dedekind domain. With `Nat.card`, the statement holds also when the class group is infinite, since then `Nat.card` is `0` and `I ^ 0 = ⊤`. The second claim is `Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime`, and `ClassGroup.exists_pow_isPrincipal` gives a power for a torsion class group.

<?decl ClassGroup.isPrincipal_pow_card?>
:::

**Theorem (Functoriality).** Let $A \to B$ be an injective map of domains. Extension of ideals, $I \mapsto IB$, induces a group map $\operatorname{Cl}(A) \to \operatorname{Cl}(B)$.

*Proof.* For fractional ideals, $(IJ)B = (IB)(JB)$, and $(xA)B = xB$ for $x$ in the fraction field of $A$, viewed in that of $B$. Invertible fractional ideals go to invertible ones, since $IJ = A$ gives $(IB)(JB) = B$. So extension is a group map $\mathcal I(A) \to \mathcal I(B)$ that sends $\mathcal P(A)$ into $\mathcal P(B)$, and it passes to the quotients. $\square$

::: mathlib
`ClassGroup.extendedHom` · `Mathlib.RingTheory.ClassGroup.ExtendedHom`

`ClassGroup.extendedHom A B : ClassGroup A →* ClassGroup B` for an algebra `B` over `A` of domains with `[Module.IsTorsionFree A B]`. The isomorphism induced by a ring isomorphism is `ClassGroup.mulEquiv`.

<?decl ClassGroup.extendedHom?>
:::

**Lemma (Classes of ideals).** Let $A$ be a Dedekind domain and $I$ a nonzero ideal. The class of $I$ as a nonzero ideal is the image of $I$, as an invertible fractional ideal, under the quotient map $\mathcal I(A) \to \operatorname{Cl}(A)$.

*Proof.* The ideal $I$ is an invertible fractional ideal by Chapter 4, Section 2. Both constructions send $I$ to its coset modulo $\mathcal P(A)$, so they agree. $\square$

**Definition (Map of class groups).** Let $f : A \to B$ be an injective map of domains. The map $\operatorname{Cl}(f) : \operatorname{Cl}(A) \to \operatorname{Cl}(B)$ sends the class of $I$ to the class of the $B$-submodule generated by $f(I)$ in the fraction field of $B$. Here $f$ acts on fractions by $f(a/s) = f(a)/f(s)$, which makes sense because $f$ is injective. The proof of the functoriality theorem shows that $\operatorname{Cl}(f)$ is well defined and a group map.

::: mathlib
`ClassGroup.map` · `Mathlib.RingTheory.ClassGroup.ExtendedHom`

`ClassGroup.map f hf : ClassGroup A →* ClassGroup B` for a ring map `f` with `hf : Function.Injective f`. The map `ClassGroup.extendedHom A B` is `ClassGroup.map (algebraMap A B) _`.

<?decl ClassGroup.map?>
:::

**Proposition (Functoriality rules).** Let $f : A \to B$ and $g : B \to C$ be injective maps of domains.

1. $\operatorname{Cl}(\mathrm{id}_A)$ is the identity.
2. $\operatorname{Cl}(g) \circ \operatorname{Cl}(f) = \operatorname{Cl}(g \circ f)$.
3. If $A$ and $B$ are Dedekind domains and $I$ is a nonzero ideal of $A$, then $\operatorname{Cl}(f)$ sends $[I]$ to $[f(I)B]$, the class of the extended ideal.

*Proof.* For (1), the $A$-submodule generated by $I$ is $I$. For (2), the $C$-submodule generated by $g$ of the $B$-submodule generated by $f(I)$ is the $C$-submodule generated by $g(f(I))$, since both are the smallest $C$-submodule that contains $g(f(I))$. For (3), by the lemma on classes of ideals, $[I]$ is the class of $I$ as a fractional ideal, and the $B$-submodule generated by $f(I)$ is the ideal $f(I)B$. $\square$

::: mathlib
`ClassGroup.map_map` · `Mathlib.RingTheory.ClassGroup.ExtendedHom`

The equation `map g hg (map f hf x) = map (g.comp f) _ x`. The identity rule is `ClassGroup.map_id`, and `ClassGroup.map_mk0` computes `map f hf (mk0 I)` as `mk0` of `I.map f`.

<?decl ClassGroup.map_map?>
:::

**Proposition (Extension of classes).** Let $A \to B \to C$ be injective algebra maps of Dedekind domains.

1. The map $\operatorname{Cl}(A) \to \operatorname{Cl}(B)$ sends $[I]$ to $[IB]$, for an invertible fractional ideal $I$ and for a nonzero ideal $I$.
2. The composite $\operatorname{Cl}(A) \to \operatorname{Cl}(B) \to \operatorname{Cl}(C)$ is the map $\operatorname{Cl}(A) \to \operatorname{Cl}(C)$.
3. If $IB$ is principal for every ideal $I$ of $A$, then the map $\operatorname{Cl}(A) \to \operatorname{Cl}(B)$ is trivial.

*Proof.* Part (1) is the definition, with the lemma on classes of ideals for a nonzero ideal. For (2) and (3), every class of $A$ is the class $[I]$ of a nonzero ideal, by Section 2. Then $(IB)C = IC$ gives (2), and $[IB] = 1$ when $IB$ is principal gives (3). $\square$

::: mathlib
`ClassGroup.extendedHom_eq_one_of_forall_isPrincipal` · `Mathlib.RingTheory.ClassGroup.ExtendedHom`

From `∀ I : Ideal A, (I.map (algebraMap A B)).IsPrincipal`, the equation `ClassGroup.extendedHom A B = 1`. The other parts are `ClassGroup.extendedHom_mk` for a unit fractional ideal, `ClassGroup.extendedHom_mk0` for a nonzero ideal, and `ClassGroup.extendedHom_comp` for a tower.

<?decl ClassGroup.extendedHom_eq_one_of_forall_isPrincipal?>
:::

**Lemma (Invertible ideals of a semilocal ring).** Let $A$ be a commutative ring with finitely many maximal ideals. Then every invertible ideal of $A$ is principal.

*Proof.* Let $I$ be invertible, with $IJ = A$. For each maximal ideal $M$, there are $a_M \in I$ and $b_M \in J$ with $a_M b_M \notin M$, since $IJ \not\subseteq M$. By the Chinese remainder theorem, choose $u_M$ in every other maximal ideal and not in $M$. Let $v = \sum_M u_M b_M \in J$, so $vI \subseteq A$. For each $M$, $a_M v = u_M a_M b_M + \sum_{M' \ne M} u_{M'} a_M b_{M'}$; the first term is not in $M$ and the others are in $M$. So $vI$ is in no maximal ideal, $vI = A$, and $I = v^{-1}A$ with $v^{-1} \in I$. $\square$

::: mathlib
`Ideal.IsPrincipal.of_finite_maximals_of_isUnit` · `Mathlib.RingTheory.DedekindDomain.PID`

From `{I : Ideal R | I.IsMaximal}.Finite` and `IsUnit (I : FractionalIdeal R⁰ (FractionRing R))`, the conclusion `I.IsPrincipal`.

<?decl Ideal.IsPrincipal.of_finite_maximals_of_isUnit?>
:::

**Proposition (Finitely many primes).** A Dedekind domain with finitely many prime ideals is a PID.

*Proof.* The maximal ideals are among the primes, so there are finitely many. Every nonzero ideal is invertible by Chapter 4, Section 2, so it is principal by the lemma. The zero ideal is principal. $\square$

So a Dedekind domain with finitely many maximal ideals has a trivial class group.

**Invertible modules.** Section 3 describes the Picard group $\operatorname{Pic}(R)$ of invertible modules over a commutative ring $R$. An $R$-module $M$ is invertible when the contraction $M \otimes_R M^\vee \to R$ is bijective. Two facts of the library link this definition with the class group.

**Proposition (Invertible modules).** Let $R$ be a commutative ring.

1. If $M \otimes_R N \cong R$, then $M$ and $N$ are invertible.
2. An invertible module $M$ is free if and only if $M \cong R$.

*Proof idea.* For (1), the isomorphism makes $P \mapsto P \otimes_R N$ an equivalence of the category of $R$-modules, with inverse $P \mapsto P \otimes_R M$. So $\operatorname{Hom}_R(N, R) \cong \operatorname{Hom}_R(R, M) = M$, that is, $M \cong N^\vee$, and under this isomorphism the contraction of $N$ is the given isomorphism, so it is bijective. The same holds with $M$ and $N$ exchanged. For (2), $R$ is free. Conversely, if $M$ has a basis indexed by a set $I$, then $M \otimes_R M^\vee$ is free with a basis indexed by $I \times I$, and the isomorphism with $R$ forces $I$ to have one element when $R \ne 0$. $\square$

**Proposition (Units of submodules).** Let $A$ be an $R$-algebra in which $R$ acts faithfully, for instance the fraction field of a domain. A unit $I$ of the monoid of $R$-submodules of $A$ is an invertible module. The map $I \mapsto [I] \in \operatorname{Pic}(R)$ has as kernel the submodules $Ra$ with $a \in A^\times$, and as image the classes that become trivial in $\operatorname{Pic}(A)$.

*Proof idea.* If $I \cong R$, an isomorphism $R \to I$ sends $1$ to some $a$ with $I = Ra$; if $IJ = R$, then $1 = ab$ with $b \in J$, so $a$ is a unit. Conversely, $Ra \cong R$ for a unit $a$, since $R$ acts faithfully. For the image, $A \otimes_R I \cong AI = A$, so the class of $I$ becomes trivial over $A$; conversely, an isomorphism $A \otimes_R M \cong A$ embeds $M$ in $A$ as a unit submodule, as Section 3 explains. $\square$

For a domain with fraction field $K$, the units of submodules of $K$ are the invertible fractional ideals, and $\operatorname{Pic}(K) = 1$. So the proposition identifies $\operatorname{Cl}(R)$ with $\operatorname{Pic}(R)$, which is `ClassGroup.equivPic` of Section 3.

### Examples

**Example (PIDs).** The class groups of $\mathbb{Z}$, $k[X]$, $\mathbb{Z}[i]$, $\mathbb{Z}[\omega]$ with $\omega^2 + \omega + 1 = 0$, and every DVR are trivial. So is the class group of every semilocal Dedekind domain, such as $\mathbb{Z}_{(p)} \cap \mathbb{Z}_{(q)}$.

**Example ($\mathbb{Z}[\sqrt{-5}]$).** The ideal $\mathfrak p = (2, 1 + \sqrt{-5})$ is not principal (Chapter 4, Section 3), so $[\mathfrak p] \ne 1$, and $\mathfrak p^2 = (2)$ gives $[\mathfrak p]^2 = 1$. So $\operatorname{Cl}(\mathbb{Z}[\sqrt{-5}])$ contains an element of order $2$. Section 2 shows that it has no other nontrivial element. The ideals $\mathfrak q = (3, 1 + \sqrt{-5})$ and $\mathfrak q'$ lie in the same class as $\mathfrak p$, since $\mathfrak p\mathfrak q = (1 + \sqrt{-5})$ gives $[\mathfrak q] = [\mathfrak p]^{-1} = [\mathfrak p]$.

**Example (A class that becomes trivial).** Let $B$ be the ring of integers of $\mathbb{Q}(\sqrt{-5}, i)$, and $\mathfrak p = (2, 1 + \sqrt{-5})$ as above. In $B$, $(\mathfrak pB)^2 = 2B$ and $2 = -i(1 + i)^2$, so $(\mathfrak pB)^2 = ((1 + i)B)^2$. By unique factorization of ideals in $B$, $\mathfrak pB = (1 + i)B$. So the extension map $\operatorname{Cl}(\mathbb{Z}[\sqrt{-5}]) \to \operatorname{Cl}(B)$ sends $[\mathfrak p]$ to $1$, and it is trivial.

**Example (An elliptic curve).** Let $k$ be a field of characteristic not $2$ and $A = k[X, Y]/(Y^2 - X^3 + X)$. The curve is smooth, so $A$ is a Dedekind domain. The maximal ideal $\mathfrak m = (x, y)$ at the origin satisfies $\mathfrak m^2 = (x)$: the generators $x^2$, $xy$, $y^2 = x^3 - x = x(x^2 - 1)$ are multiples of $x$, and $x$ is a combination of them, as $x = x^3 - y^2$ with $x^3 = x \cdot x^2$. So $[\mathfrak m]^2 = 1$. In fact $\mathfrak m$ is not principal, and the class group of $A$ is the group of points of the elliptic curve, which can be infinite. This example shows that class groups of Dedekind domains need not be finite.

**Example (Function fields).** For the coordinate ring of the affine line, $k[X]$, the class group is trivial. For the ring $\mathbb{R}[X, Y]/(X^2 + Y^2 - 1)$ of the real circle, the maximal ideal $(x - 1, y)$ is not principal, and the class group has order $2$. The class group of the complex circle $\mathbb{C}[X, Y]/(X^2 + Y^2 - 1) \cong \mathbb{C}[t, t^{-1}]$, with $t = x + iy$, is trivial, since $\mathbb{C}[t, t^{-1}]$ is a localization of a PID.

### The library around it

The file `Mathlib/RingTheory/ClassGroup/Basic.lean` has the definition, the map from ideals, the criteria and the class number 1 theorem. `ClassGroup/ExtendedHom.lean` has the functoriality. The Picard group `CommRing.Pic R`, the group of invertible modules up to isomorphism, is in `Mathlib/RingTheory/PicardGroup.lean`; for a Dedekind domain it is isomorphic to the class group, since every invertible module is isomorphic to an invertible ideal. The finiteness of the class group of a ring of integers and the class number of a number field are in Volume 12.

- `toPrincipalIdeal R K`: the group map $x \mapsto xA$ from `Kˣ` to the units of the fractional ideals.
- `IsPrincipalIdealRing.of_finite_primes`: a Dedekind domain with finitely many primes is a PID.
- `ClassGroup.mk0_eq_quotientMk`: the class of a nonzero ideal is its coset as a fractional ideal.
- `ClassGroup.extendedHom_mk0`: the class of $I$ goes to the class of $IB$.
- `Module.Invertible.right`: from `e : M ⊗[R] N ≃ₗ[R] R`, the instance `Module.Invertible R N`; `Module.Invertible.left` gives `M`.
- `Module.Invertible.free_iff_linearEquiv`: `Module.Free R M ↔ Nonempty (M ≃ₗ[R] R)` for an invertible `M`.
- `Submodule.ker_unitsToPic`: the kernel of `Submodule.unitsToPic R A` is the range of `Units.map` of `Submodule.spanSingleton R`.
- `Submodule.range_unitsToPic`: the range of `Submodule.unitsToPic R A` is `CommRing.relPic R A`.

Common errors of a learner:

- `ClassGroup R` needs `[IsDomain R]`, and the definition uses `FractionRing R`. Lemmas stated with another fraction field `K` pass through `ClassGroup.mk K`.
- `ClassGroup.mk0` takes an element of `(Ideal R)⁰`, a subtype, so its argument is a pair `⟨I, hI⟩` with `hI : I ∈ (Ideal R)⁰`. The membership follows from `I ≠ 0`, since `Ideal R` has no zero divisors when `R` is a domain.
- The class number theorem uses `Fintype.card`, so it needs a `Fintype` instance, while `ClassGroup.isPrincipal_pow_card` uses `Nat.card`.

### Exercises

1. (A) Show that $[I][J] = [IJ]$ and $[I]^{-1} = [I^{-1}]$ in $\operatorname{Cl}(A)$.
2. (A) Let $A$ be a Dedekind domain with class number $3$, and $I$ an ideal with $I^2$ principal. Show that $I$ is principal.
3. (A) Show that every class of a Dedekind domain contains an integral ideal.
4. (B) Let $A$ be a Dedekind domain and $S$ a multiplicative subset. Show that $\operatorname{Cl}(A) \to \operatorname{Cl}(S^{-1}A)$ is surjective, with kernel generated by the classes of the primes that meet $S$.
5. (B) In $\mathbb{Z}[\sqrt{-5}]$, show that the primes over $3$ and over $7$ are not principal, and that the primes over $29$ are principal.
6. (B) Verify the identity $\mathfrak m^2 = (x)$ in the elliptic curve example, and show that $\mathfrak m$ is not principal by computing $\dim_k \mathfrak m/\mathfrak m^2$ at the origin and the degree of a putative generator. Use the grading by $\deg x = 2$, $\deg y = 3$.
7. (C) Show that $(x - 1, y)$ is not principal in $\mathbb{R}[X, Y]/(X^2 + Y^2 - 1)$.

### Notes and history

The class group goes back to Gauss's composition of binary quadratic forms in the *Disquisitiones Arithmeticae* (1801), which is the class group of a quadratic order in another language. Dedekind proved that the class group of a ring of integers of a number field is finite. Claborn proved in 1966 that every abelian group is the class group of some Dedekind domain.

### Reference

<?reference?>
