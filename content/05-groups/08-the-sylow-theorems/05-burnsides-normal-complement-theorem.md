---
title: The normal complement theorem of Burnside
kind: theory
modules:
  - Mathlib.GroupTheory.Transfer
  - Mathlib.GroupTheory.Focal
explains:
  E3: [MonoidHom.ker_transferSylow_isComplement']
  E2: [Subgroup.transferFocal_eq_pow]
  E1: auto
lower:
  Subgroup.transferFocal_eq_pow: "the evaluation of the transfer to H modulo its focal subgroup on the elements of H, a step of the proofs of Subgroup.commutator_inf_eq_focalSubgroup and of MonoidHom.ker_transferSylow_isComplement'"
families: []
requires: [V05.C04, V05.C05, V05.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The normal complement theorem of Burnside

### Overview

The Sylow theorems give subgroups of a finite group $G$. A harder question asks for quotients. Let $P$ be a Sylow $p$-subgroup of $G$. When is $P$ a quotient of $G$, that is, when is there a normal subgroup $K$ with $K \cap P = 1$ and $K P = G$? Such a $K$ is a normal $p$-complement. It contains all the elements of order prime to $p$, and $G / K \cong P$. A group with a normal $p$-complement is not simple, unless $K$ or $P$ is trivial.

The theorem of Burnside gives a simple sufficient condition: $N_G(P) \le C_G(P)$. So if each element that normalizes $P$ also centralizes $P$, then $P$ has a normal complement. The condition holds in a common case: when $P$ is cyclic and $p$ is the smallest prime factor of $\lvert G \rvert$. This gives the classical fact that a group of order $2m$ with $m$ odd and $m > 1$ is not simple.

The proof uses the transfer of Sections 3 and 4 of this chapter. The transfer $V : G \to P$ is a homomorphism out of $G$, and its kernel is the complement. The work is to compute $V$ on $P$. The section first proves the general computation on $H$ modulo the focal subgroup $H^*$. Then the fusion lemma of Burnside shows that, under the condition of the theorem, two elements of $P$ that are conjugate in $G$ are equal. So $V$ is the power map $x \mapsto x^{[G : P]}$ on $P$, and this power map is a bijection of $P$.

The section uses the Sylow theorems of Sections 1 and 2, the transfer and its evaluation (Lemma 2 of Section 4), the focal subgroup of Section 4, and the quotients of Chapter 5.

### Definitions

**Definition (Normal $p$-complement).** Let $P$ be a Sylow $p$-subgroup of a finite group $G$. A normal $p$-complement of $P$ is a normal subgroup $K$ of $G$ with $K \cap P = 1$ and $K P = G$.

Then $\lvert K \rvert = [G : P]$, so $\lvert K \rvert$ is prime to $p$, and the map $P \to G / K$ is an isomorphism. In Mathlib the complement property is `Subgroup.IsComplement'`: `K.IsComplement' P` says that each $g \in G$ is $k x$ for a unique pair $(k, x) \in K \times P$.

**Definition (The transfer to a commutative Sylow subgroup).** Let $P$ be a commutative Sylow $p$-subgroup of $G$, with $n = [G : P]$. The transfer of the identity map of $P$ is a homomorphism $V : G \to P$. For a left transversal $(t_q)_{q \in G / P}$, the element $V(g)$ is the product of the elements $t_{g q}^{-1} g t_q \in P$.

This is the transfer of Section 4 with $H = P$, $A = P$ and $\varphi = \mathrm{id}$. In Mathlib it is `MonoidHom.transferSylow P hP` for a proof `hP` of $N_G(P) \le C_G(P)$. The hypothesis makes $P$ commutative, since $P \le N_G(P) \le C_G(P)$.

### Theorems and proofs

**Lemma (The transfer on $H$).** Let $H \le G$ have finite index $n$, let $H^*$ be the focal subgroup of $H$ and let $V : G \to H / H^*$ be the transfer of the quotient map $\varphi : H \to H / H^*$. Then $V(x) = \varphi(x)^n$ for each $x \in H$.

*Proof.* By Lemma 2 of Section 4, $V(x) = \prod_i \varphi(y_i)$ with $y_i = g_i^{-1} x^{k_i} g_i \in H$ and $\sum_i k_i = n$. The elements $y_i$ and $x^{k_i}$ lie in $H$ and they are conjugate in $G$. By the fourth property of the focal subgroup in Section 4, $\varphi(y_i) = \varphi(x^{k_i}) = \varphi(x)^{k_i}$. So $V(x) = \varphi(x)^{\sum_i k_i} = \varphi(x)^n$. $\square$

::: mathlib
`Subgroup.transferFocal_eq_pow` · `Mathlib.GroupTheory.Focal`

For `[H.FiniteIndex]` and `x : H`, the equation `H.transferFocal ↑x = ↑x ^ H.index` in the quotient `H ⧸ H.focalSubgroupOf`. The transfer `Subgroup.transferFocal H` is defined for each subgroup of finite index, with no Sylow hypothesis.

<?decl Subgroup.transferFocal_eq_pow?>
:::

When $H$ is commutative and two elements of $H$ that are conjugate in $G$ are equal, each generator $x y^{-1}$ of $H^*$ is $1$. Then $H^* = 1$, $\varphi$ is the identity, and the lemma says that the transfer $G \to H$ is $x \mapsto x^n$ on $H$. The next lemma gives this situation for a Sylow subgroup.

**Lemma (Fusion lemma of Burnside).** Let $P$ be a commutative Sylow $p$-subgroup of a finite group $G$. Let $x, y \in P$ and $g \in G$ with $y = g^{-1} x g$. Then $y = m^{-1} x m$ for some $m \in N_G(P)$.

*Proof.* Let $C = C_G(y)$. Since $P$ is commutative and $y \in P$, $P \le C$. The subgroup $g^{-1} P g$ is commutative and contains $g^{-1} x g = y$, so $g^{-1} P g \le C$ too. Both subgroups have the order of a Sylow $p$-subgroup of $G$, and $C \le G$, so both are Sylow $p$-subgroups of $C$. By the second Sylow theorem in $C$, there is $c \in C$ with $c^{-1} (g^{-1} P g) c = P$. Put $m = g c$. Then $m^{-1} P m = P$, so $m \in N_G(P)$. Since $c$ commutes with $y$,
$$m^{-1} x m = c^{-1} (g^{-1} x g) c = c^{-1} y c = y. \qquad \square$$

**Theorem (Normal complement theorem of Burnside).** Let $P$ be a Sylow $p$-subgroup of a finite group $G$ with $N_G(P) \le C_G(P)$. Let $V : G \to P$ be the transfer, and let $K = \ker V$. Then $K$ is a normal $p$-complement of $P$: $K$ is normal, $K \cap P = 1$ and $K P = G$.

*Proof.* Let $n = [G : P]$. Since $P \le N_G(P) \le C_G(P)$, the group $P$ is commutative, so the transfer $V : G \to P$ is defined, and it is a homomorphism by Lemma 1 of Section 4.

Step 1: $V(x) = x^n$ for $x \in P$. Lemma 2 of Section 4 gives $V(x) = \prod_i y_i$ with $y_i = g_i^{-1} x^{k_i} g_i \in P$ and $\sum_i k_i = n$. The elements $x^{k_i}$ and $y_i$ lie in $P$ and are conjugate in $G$. By the fusion lemma, $y_i = m^{-1} x^{k_i} m$ for some $m \in N_G(P)$. Since $N_G(P) \le C_G(P)$, $m$ commutes with $x^{k_i}$, and $y_i = x^{k_i}$. So $V(x) = x^{\sum_i k_i} = x^n$.

Step 2: the restriction of $V$ to $P$ is a bijection $P \to P$. Let $\lvert P \rvert = p^a$. Since $P$ is a Sylow subgroup, $p \nmid n$, so there is an integer $m$ with $n m \equiv 1 \pmod{p^a}$. Each $x \in P$ satisfies $x^{p^a} = 1$, so $(x^n)^m = x$ and $(x^m)^n = x$. So $x \mapsto x^n$ is a bijection of $P$, with inverse $x \mapsto x^m$.

Step 3: the complement. The kernel $K$ of a homomorphism is normal. By Step 2, $V(P) = P$, so $V$ is onto $P$, and $K \cap P = \ker(V|_P) = 1$. By the first isomorphism theorem, $\lvert K \rvert = \lvert G \rvert / \lvert P \rvert$. The product set $K P$ has $\lvert K \rvert \lvert P \rvert / \lvert K \cap P \rvert = \lvert G \rvert$ elements, so $K P = G$. $\square$

::: mathlib
`MonoidHom.ker_transferSylow_isComplement'` · `Mathlib.GroupTheory.Transfer`

For `P : Sylow p G` and `hP : Subgroup.normalizer ↑P ≤ Subgroup.centralizer ↑P`, the statement `(MonoidHom.transferSylow P hP).ker.IsComplement' ↑P`. The group need not be finite: the hypotheses are `[Finite (Sylow p G)]` and `[(↑P).FiniteIndex]`. Step 1 of the proof is `MonoidHom.transferSylow_eq_pow`, and the fusion lemma is `Sylow.conj_eq_normalizer_conj_of_mem`.

<?decl MonoidHom.ker_transferSylow_isComplement'?>
:::

**Corollary.** Let $p$ be the smallest prime factor of $\lvert G \rvert$, and let a Sylow $p$-subgroup $P$ be cyclic. Then $P$ has a normal complement.

*Proof.* By the proposition on cyclic Sylow subgroups in Section 3, $N_G(P) \le C_G(P)$. The theorem gives the complement. $\square$

**Corollary.** Let $\lvert G \rvert = 2 m$ with $m$ odd and $m > 1$. Then $G$ is not simple.

*Proof.* A Sylow $2$-subgroup $P$ has order $2$, so it is cyclic, and $2$ is the smallest prime factor of $\lvert G \rvert$. By the first corollary, $P$ has a normal complement $K$ of order $m$. Since $1 < m < 2m$, $K$ is a proper nontrivial normal subgroup. $\square$

### Examples

**Example ($S_3$ and $p = 2$).** Let $P = \langle (1\ 2) \rangle$ in $S_3$, with $n = 3$. The normalizer of $P$ is $P$ itself, since the three subgroups of order $2$ are conjugate and $[S_3 : N(P)] = 3$. So $N(P) = P \le C(P)$, and the theorem applies. The transfer is $x \mapsto x^3 = x$ on $P$, and its kernel is $A_3 = \langle (1\ 2\ 3) \rangle$, the normal complement.

**Example ($A_4$ and $p = 3$).** Let $P = \langle (1\ 2\ 3) \rangle$ in $A_4$, with $n = 4$. The group $A_4$ has four Sylow $3$-subgroups, so $[A_4 : N(P)] = 4$ and $N(P) = P$. The theorem applies, and the normal complement is the Klein four-group $V = \{e, (1\ 2)(3\ 4), (1\ 3)(2\ 4), (1\ 4)(2\ 3)\}$. On $P$ the transfer is $x \mapsto x^4 = x$.

**Counterexample ($A_4$ and $p = 2$).** Let $P = V$ in $A_4$. Then $P$ is normal, so $N(P) = A_4$, but $C(P) = V$, since $(1\ 2\ 3)$ does not commute with $(1\ 2)(3\ 4)$. The hypothesis fails. The conclusion fails too: a normal $2$-complement would be a normal subgroup of order $3$, so it would be the only Sylow $3$-subgroup, but $A_4$ has four of them.

**Example (A group of order $30$).** Let $\lvert G \rvert = 30 = 2 \cdot 15$. By the second corollary, $G$ has a normal subgroup $K$ of order $15$. A group of order $15$ is cyclic, so $G$ has a normal cyclic subgroup of index $2$.

**Example (A central Sylow subgroup).** Let $P \le Z(G)$ be a Sylow subgroup. Then $C_G(P) = G$, so the hypothesis holds, and $G = K P$ with $K$ normal and $K \cap P = 1$. Both $K$ and $P$ are normal, so $G \cong K \times P$.

### The library around it

The module `Mathlib.GroupTheory.Transfer` builds the transfer `MonoidHom.transfer` for a subgroup of finite index and a commutative target. For a Sylow subgroup with $N_G(P) \le C_G(P)$, the transfer to $P$ is `MonoidHom.transferSylow P hP`, and `MonoidHom.transferSylow_domRestrict_eq_pow` states Step 1 as an equality of functions on $P$. The order of the kernel is prime to $p$, by `MonoidHom.not_dvd_card_ker_transferSylow`, and the kernel meets each $p$-subgroup trivially, by `MonoidHom.ker_transferSylow_disjoint`.

The first corollary is `IsCyclic.isComplement'`, with the hypothesis `(Nat.card G).minFac = p`, and its main step is `IsCyclic.normalizer_le_centralizer`. The module `Mathlib.GroupTheory.Focal` defines the transfer `Subgroup.transferFocal` to $H / H^*$, and Section 4 uses it for the focal subgroup theorem `Subgroup.commutator_inf_eq_focalSubgroup`.

Common errors of a learner:

- The hypothesis is about the normalizer and the centralizer of the subgroup $P$, not of one element. In Lean both are `Subgroup.normalizer` and `Subgroup.centralizer` of the set `↑P`.
- The complement is the kernel of the transfer, not the transfer itself. The transfer is a homomorphism $G \to P$.
- The order of `Subgroup.IsComplement'` matters: the lemma gives `K.IsComplement' P` with the kernel first.

### Exercises

1. (A) Use the theorem to show that a group of order $6$ has a normal subgroup of order $3$.
2. (A) Let $p < q$ be primes. Show that a group of order $p q$ has a normal subgroup of order $q$.
3. (B) Compute the transfer $V : S_3 \to \langle (1\ 2) \rangle$ on all six elements of $S_3$.
4. (B) Show that the order of a finite simple group that is not commutative is odd or divisible by $4$.
5. (B) Let $P$ be a Sylow $p$-subgroup of $G$ that lies in the center of $N_G(P)$. Show that two elements of $P$ that are conjugate in $G$ are equal.
6. (C) Let $G$ be a finite group in which every Sylow subgroup is cyclic. Use the first corollary and induction on $\lvert G \rvert$ to show that $G$ has a normal series with cyclic factors.

### Notes and history

Textbooks call the result the normal $p$-complement theorem or the transfer theorem of Burnside. The normal complement theorem of Frobenius generalizes it: $G$ has a normal $p$-complement if and only if $N_G(Q) / C_G(Q)$ is a $p$-group for each $p$-subgroup $Q \ne 1$. The second corollary is the first step of many classifications of simple groups of small order.

### Reference

<?reference?>
