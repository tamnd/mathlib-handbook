---
title: Nilpotent groups and p-groups
kind: theory
modules:
  - Mathlib.GroupTheory.Nilpotent
explains:
  E3: [Group.IsNilpotent, IsPGroup.isNilpotent]
  E1: auto
families: []
requires: [V05.C03, V05.C05, V05.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Nilpotent groups and p-groups

### Overview

In a commutative group each commutator is $1$, and the center is the whole group. A nilpotent group is a group that becomes commutative after finitely many steps, where each step divides out the center. This section defines nilpotent groups by the upper central series, proves the first properties from the definition, and proves that each finite $p$-group is nilpotent. It also proves that each nontrivial normal subgroup of a nilpotent group meets the center. Examples show that $S_3$ is not nilpotent, that the groups of order $8$ are nilpotent, and that an infinite group can be nilpotent.

Section 2 of this chapter describes the library of nilpotent groups: the lower central series, the equivalent conditions for a finite group, and the Frattini subgroup. This section gives the proofs that the library uses at the start of that theory. The class equation and the nontrivial center of a $p$-group come from Chapter 6, Section 2. The quotient groups come from Chapter 3, and the commutators from Chapter 5.

In this section $G$ is a group, the commutator of $x, y \in G$ is $[x, y] = x y x^{-1} y^{-1}$, and $Z(G)$ is the center of $G$.

### Definitions

**Definition (Upper central series).** The upper central series of $G$ is the sequence of subsets $Z_0 \subseteq Z_1 \subseteq \cdots$ with $Z_0 = \{1\}$ and
$$Z_{n+1} = \{x \in G \mid [x, y] \in Z_n \text{ for all } y \in G\}.$$

Lemma 1 below shows that each $Z_n$ is a normal subgroup and that $Z_{n+1}/Z_n$ is the center of $G/Z_n$. So $Z_1 = Z(G)$: an element $x$ is in $Z_1$ if and only if $x y x^{-1} y^{-1} = 1$ for all $y$, that is, $x y = y x$ for all $y$. The library term is `Subgroup.upperCentralSeries G n`. It is a subgroup by construction, and `Subgroup.mem_upperCentralSeries_succ_iff` states the condition that defines the step. The facts $Z_0 = ⊥$ and $Z_1 = Z(G)$ are `Subgroup.upperCentralSeries_zero` and `Subgroup.upperCentralSeries_one`.

**Definition (Nilpotent group).** The group $G$ is nilpotent if $Z_n = G$ for some $n$. The least such $n$ is the nilpotency class of $G$.

::: mathlib
`Group.IsNilpotent` · `Mathlib.GroupTheory.Nilpotent`

`Group.IsNilpotent G` is a class with one field: there is an $n$ with `upperCentralSeries G n = ⊤`. The lemma `Group.isNilpotent_iff` states this form, and `Group.nilpotencyClass G` is the least such $n$.

<?decl Group.IsNilpotent?>
:::

The first properties follow from the definition. A group of class $0$ has $G = Z_0 = \{1\}$, so it is trivial. A group has class at most $1$ if and only if $G = Z(G)$, that is, if and only if $G$ is commutative. So each commutative group is nilpotent, and the library has this as the instance `CommGroup.isNilpotent`. A group $G$ is nilpotent of class at most $2$ if and only if $G / Z(G)$ is commutative, by Lemma 1 with $n = 1$. The class of a group that is not nilpotent is $0$ in the library, and a statement about `Group.nilpotencyClass G` needs the hypothesis `Group.IsNilpotent G`.

The definition does not say that the series stops at $G$ once it is stationary. If $Z_n = Z_{n+1}$, then $Z_m = Z_n$ for all $m \ge n$, since each step depends only on the step before it. So $G$ is nilpotent if and only if the series reaches $G$ before it becomes stationary. In a finite group the series becomes stationary after at most $\log_2 |G|$ strict steps, since each strict step at least doubles the order.

### Theorems and proofs

**Lemma 1 (The steps of the series).** For each $n$, $Z_n$ is a normal subgroup of $G$, and $Z_{n+1}$ is the preimage of $Z(G/Z_n)$ under the quotient map $\pi \colon G \to G/Z_n$.

*Proof.* Use induction on $n$. The subgroup $Z_0 = \{1\}$ is normal. Suppose that $Z_n$ is a normal subgroup, and let $\pi \colon G \to G/Z_n$ be the quotient map. For $x \in G$,
$$x \in Z_{n+1} \iff [x, y] \in Z_n \text{ for all } y \iff [\pi(x), \pi(y)] = 1 \text{ for all } y \iff \pi(x) \in Z(G/Z_n),$$
since $\pi$ is surjective and $\pi([x, y]) = [\pi(x), \pi(y)]$. So $Z_{n+1} = \pi^{-1}(Z(G/Z_n))$. The center of a group is a normal subgroup, and the preimage of a normal subgroup under a homomorphism is a normal subgroup. So $Z_{n+1}$ is a normal subgroup. $\square$

The library form of the second claim is `Subgroup.upperCentralSeriesStep_eq_comap_center`. The terms of the series are also characteristic, by an instance.

**Theorem 1 (The series of $G / Z(G)$).** Let $\bar G = G / Z(G)$ and let $\pi \colon G \to \bar G$ be the quotient map. Then $Z_{n+1}(G) = \pi^{-1}(Z_n(\bar G))$ for each $n$. So $G$ is nilpotent of class at most $c + 1$ if and only if $\bar G$ is nilpotent of class at most $c$.

*Proof.* Use induction on $n$. For $n = 0$, $\pi^{-1}(\{1\}) = Z(G) = Z_1(G)$. Suppose that $Z_{n+1}(G) = \pi^{-1}(Z_n(\bar G))$. For $x \in G$, $\pi(x) \in Z_{n+1}(\bar G)$ if and only if $[\pi(x), \pi(y)] \in Z_n(\bar G)$ for all $y \in G$, since $\pi$ is surjective. This holds if and only if $\pi([x, y]) \in Z_n(\bar G)$ for all $y$, that is, $[x, y] \in \pi^{-1}(Z_n(\bar G)) = Z_{n+1}(G)$ for all $y$. By the definition, this is the condition $x \in Z_{n+2}(G)$. So $\pi^{-1}(Z_{n+1}(\bar G)) = Z_{n+2}(G)$.

For the second claim, $Z_c(\bar G) = \bar G$ if and only if $\pi^{-1}(Z_c(\bar G)) = G$, since $\pi$ is surjective. By the first claim, this is the condition $Z_{c+1}(G) = G$. $\square$

The library form of the first claim is `Subgroup.comap_upperCentralSeries_quotient_center`. The second claim gives `Group.of_quotient_center_nilpotent`: if $G/Z(G)$ is nilpotent, then $G$ is nilpotent. The induction principle `Group.nilpotent_center_quotient_ind` comes from the same fact.

**Theorem 2 (Finite $p$-groups are nilpotent).** Let $p$ be a prime and let $G$ be a finite group of order $p^k$. Then $G$ is nilpotent.

::: mathlib
`IsPGroup.isNilpotent` · `Mathlib.GroupTheory.Nilpotent`

The hypothesis is `IsPGroup p G` for a finite group $G$ and a prime $p$ given as `Fact (Nat.Prime p)`. The predicate `IsPGroup p G` says that the order of each element is a power of $p$, and for a finite group this is the same as $|G| = p^k$.

<?decl IsPGroup.isNilpotent?>
:::

*Proof.* Use strong induction on $|G|$. If $|G| = 1$, then $G = Z_0$, so $G$ is nilpotent. Suppose that $|G| > 1$. By the class equation, the center of a nontrivial finite $p$-group is nontrivial (Chapter 6, Section 2, `IsPGroup.center_nontrivial`). So $|Z(G)| > 1$, and the quotient $\bar G = G / Z(G)$ has order $|G| / |Z(G)| < |G|$. The order of $\bar G$ divides $p^k$, so it is a power of $p$, and $\bar G$ is a $p$-group (`IsPGroup.to_quotient`). By the induction hypothesis, $\bar G$ is nilpotent. By Theorem 1, $G$ is nilpotent. $\square$

The proof also bounds the class. Each step divides out a subgroup of order at least $p$, so a group of order $p^k$ with $k \ge 1$ has class at most $k$. Exercise 4 improves this bound to $k - 1$ for $k \ge 2$.

**Theorem 3 (Normal subgroups meet the center).** Let $G$ be nilpotent and let $N \ne \{1\}$ be a normal subgroup of $G$. Then $N \cap Z(G) \ne \{1\}$. In particular, a nontrivial nilpotent group has a nontrivial center.

*Proof.* Let $c$ be the class of $G$. Then $N \cap Z_0 = \{1\}$ and $N \cap Z_c = N \ne \{1\}$. So there is a least $k$ with $N \cap Z_k \ne \{1\}$, and $k \ge 1$. Take $x \in N \cap Z_k$ with $x \ne 1$, and let $y \in G$. Since $x \in Z_k$, $[x, y] \in Z_{k-1}$. Since $N$ is normal, $y x^{-1} y^{-1} \in N$, so $[x, y] = x \cdot (y x^{-1} y^{-1}) \in N$. So $[x, y] \in N \cap Z_{k-1} = \{1\}$, by the choice of $k$. So $x y = y x$ for all $y$, and $x \in N \cap Z(G)$. For the second claim, take $N = G$. $\square$

The library forms are `Group.IsNilpotent.inf_center_ne_bot_of_normal` and `Group.IsNilpotent.center_ne_bot`.

**Corollary (Minimal normal subgroups).** In a nilpotent group, each minimal normal subgroup $N$ lies in the center. If $G$ is also finite, then $N$ has prime order.

*Proof.* By Theorem 3, $N \cap Z(G)$ is a normal subgroup of $G$ that is not trivial and lies in $N$. By minimality, $N \cap Z(G) = N$, so $N \le Z(G)$. Each subgroup of $N$ is then normal in $G$, since its elements commute with $G$. By minimality, $N$ has no subgroups except $\{1\}$ and $N$. A finite group with this property is cyclic of prime order: take $x \in N$ with $x \ne 1$, so $N = \langle x \rangle$, and if $p$ is a prime that divides the order $m$ of $x$, then $\langle x^{m/p} \rangle$ has order $p$, so it is $N$. $\square$

### Examples

**Example (Commutative groups).** If $G$ is commutative, then $Z_1 = Z(G) = G$. So $G$ is nilpotent of class at most $1$. The class is $1$ if $G$ is not trivial. In Lean, the instance `CommGroup.isNilpotent` gives `Group.IsNilpotent G` with no proof from the user.

**Example (The group $S_3$ is not nilpotent).** The center of $S_3$ is trivial. A permutation $\sigma \ne 1$ moves some point, and a transposition that does not commute with $\sigma$ exists: for $\sigma = (1\,2)$ take $(1\,3)$, and for $\sigma = (1\,2\,3)$ take $(1\,2)$. The other cases are the same up to a change of names. So $Z_1 = \{1\} = Z_0$, and the series is stationary at $\{1\}$. So $S_3$ is not nilpotent. But $S_3$ is solvable, since $A_3$ is commutative and $S_3 / A_3$ has order $2$. So the nilpotent groups are a strictly smaller class than the solvable groups. Theorem 3 gives the same conclusion: the normal subgroup $A_3$ does not meet the center.

**Example (Groups of order $8$).** Let $D_4$ be the dihedral group of order $8$, with a rotation $r$ of order $4$ and a reflection $s$ with $s r s^{-1} = r^{-1}$. Then $r^2$ commutes with $r$ and with $s$, since $s r^2 s^{-1} = r^{-2} = r^2$. The element $r$ does not commute with $s$, and the other elements $r^i s$ do not commute with $r$. So $Z(D_4) = \{1, r^2\}$. The quotient $D_4 / Z(D_4)$ has order $4$, so it is commutative, and $Z_2 = D_4$. The group is nilpotent of class $2$, as Theorem 2 predicts. The quaternion group of order $8$ is the same: its center is $\{1, -1\}$ and the quotient has order $4$.

**Example (An infinite nilpotent group).** Let $H$ be the set $\mathbb{Z}^3$ with the product
$$(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b').$$
This is the group of upper triangular $3 \times 3$ integer matrices with $1$ on the diagonal, written by the three entries above the diagonal. The identity is $(0, 0, 0)$ and $(a, b, c)^{-1} = (-a, -b, -c + a b)$. A computation gives $[(1, 0, 0), (0, 1, 0)] = (0, 0, 1)$. An element $(a, b, c)$ commutes with $(1, 0, 0)$ if and only if $b = 0$, and with $(0, 1, 0)$ if and only if $a = 0$. The elements $(0, 0, c)$ commute with all elements. So $Z(H) = \{(0, 0, c) \mid c \in \mathbb{Z}\}$, and $H / Z(H) \cong \mathbb{Z}^2$ is commutative. So $H$ is nilpotent of class $2$. It is infinite, so Theorem 2 does not apply to it. This group is the Heisenberg group over $\mathbb{Z}$.

### The library around it

The file `Mathlib.GroupTheory.Nilpotent` contains all the results of this section. The upper central series is `Subgroup.upperCentralSeries`, with the step `Subgroup.upperCentralSeriesStep` and the membership lemma `Subgroup.mem_upperCentralSeries_succ_iff`. The class `Group.IsNilpotent` is stated with this series, and `Group.isNilpotent_iff` unfolds it.

The induction of Theorem 2 has the library form `Group.nilpotent_center_quotient_ind`. It proves a property of all nilpotent groups from two cases: the trivial groups, and the step from $G/Z(G)$ to $G$. The step of Theorem 1 that the induction uses is `Group.of_quotient_center_nilpotent`. The nontrivial center of a $p$-group, `IsPGroup.center_nontrivial`, comes from the class equation of Chapter 6, and `IsPGroup.to_quotient` passes the $p$-group property to quotients.

Instances make products nilpotent (`Group.isNilpotent_prod`), and Section 2 lists the instances for subgroups, quotients and finite products. A nilpotent group is solvable, by the instance `Group.IsNilpotent.to_isSolvable`, and Section 2 proves it from the lower central series. For finite groups, `Group.isNilpotent_of_product_of_sylow_group` gives the converse of Theorem 2 in a strong form: a finite group that is the product of its Sylow subgroups is nilpotent.

### Exercises

1. (A) Show from the definition that a subgroup $H$ of a nilpotent group of class $c$ with $H \le Z(G)$ is normal in $G$, and that $G/H$ is nilpotent of class at most $c$.
2. (A) Show that $S_n$ is not nilpotent for $n \ge 3$, by Theorem 3 applied to the normal subgroup $A_n$ for $n \ge 4$ and to $S_3$ directly. Then state the fact in Lean with `Group.IsNilpotent`.
3. (B) Show that $G_1 \times G_2$ is nilpotent if $G_1$ and $G_2$ are nilpotent, by showing $Z_n(G_1 \times G_2) = Z_n(G_1) \times Z_n(G_2)$ by induction on $n$. Compare with `Group.isNilpotent_prod`.
4. (B) Let $G$ be a group of order $p^k$ with $k \ge 2$. Show that $G / Z(G)$ is not a nontrivial cyclic group, and deduce that the class of $G$ is at most $k - 1$. Hint: if $G / Z(G)$ is cyclic, then $G$ is commutative.
5. (B) Show that a finite nilpotent group $G$ with $|G| > 1$ has a normal subgroup of index $p$ for each prime $p$ that divides $|G|$. Hint: write $G$ as the product of its Sylow subgroups (Section 2), and use Exercise 6 to show that a maximal subgroup of a $p$-group is normal.
6. (C) Let $G$ be nilpotent and let $H < G$ be a proper subgroup. Show that $H$ is a proper subgroup of its normalizer $N_G(H)$. Hint: take the least $k$ with $Z_k \not\le H$, and show that $Z_k$ normalizes $H$. Compare with `Group.normalizerCondition_of_isNilpotent`.

### Notes and history

The name of the class comes from the theory of rings and Lie algebras, where an element $a$ is nilpotent if $a^n = 0$ for some $n$. A group is nilpotent if the commutators of a fixed length are trivial, as Section 2 shows with the lower central series. The finite nilpotent groups are the direct products of finite $p$-groups, so the theory of finite nilpotent groups is in large part the theory of finite $p$-groups. The Heisenberg group of the last example has its name from quantum mechanics, where the same commutator relation $[x, y] = z$ with $z$ central appears for position and momentum operators. In Mathlib the definition uses the upper central series, and the lower central series is in a separate file, `Mathlib.GroupTheory.Nilpotent.LowerCentralSeries`.

### Reference

<?reference?>
