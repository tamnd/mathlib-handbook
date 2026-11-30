---
title: The four functions theorem, correlation and dual families
kind: theory
modules:
  - Mathlib.Combinatorics.SetFamily.FourFunctions
  - Mathlib.Combinatorics.SetFamily.DualVC
  - Mathlib.Combinatorics.SetFamily.Intersecting
  - Mathlib.Combinatorics.SetFamily.Compression.Down
explains:
  E3: [Finset.four_functions_theorem, fkg]
  E2: [holley, Finset.le_card_infs_mul_card_sups, Finset.card_le_card_diffs, Finset.memberSubfamily, Finset.nonMemberSubfamily, Set.IsIntersectingOf, Finset.dualFamily, Finset.mem_dualFamily, Finset.exists_shatters_of_dualFamily_shatters, Finset.vcDim_dualFamily_le]
  E1: auto
lower:
  holley: "a corollary of four_functions_theorem with an upper set and the whole lattice, then a sum over the level sets"
  Finset.le_card_infs_mul_card_sups: "the case of four_functions_theorem with all four functions equal to 1"
  Finset.card_le_card_diffs: "a corollary of Finset.le_card_infs_mul_card_sups for a family and the family of its complements"
  Finset.memberSubfamily: "a tool for the proofs by induction on the ground set, as in IsLowerSet.le_card_inter_finset"
  Finset.nonMemberSubfamily: "a tool for the proofs by induction on the ground set, the twin of Finset.memberSubfamily"
  Set.IsIntersectingOf: "a variant of Set.Intersecting that fixes the allowed sizes of the pairwise intersections; Mathlib has only its first properties"
  Finset.dualFamily: "the definition behind Finset.vcDim_dualFamily_le, the family of the columns of the incidence matrix"
  Finset.mem_dualFamily: "the API of the definition Finset.dualFamily: its members"
  Finset.exists_shatters_of_dualFamily_shatters: "the main step of the proof of Finset.vcDim_dualFamily_le"
  Finset.vcDim_dualFamily_le: "a bound of Assouad on the VC dimension of Finset.dualFamily, with a short proof from Finset.exists_shatters_of_dualFamily_shatters"
families: []
requires: [V03.C03, V03.C06, V04.C01, V04.C03]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The four functions theorem, correlation and dual families

### Overview

Section 3 proves the Harris-Kleitman inequality: two upper sets of subsets of $X$ are positively correlated. This section proves the general form, the four functions theorem of Ahlswede and Daykin, and its corollaries in Mathlib: the FKG inequality, the inequality of Holley, the inequality of Daykin and the inequality of Marica and Schönheim.

The proof of the four functions theorem has two parts. The first part is an inequality between eight non-negative numbers. It is the case of a ground set with one point. The second part is an induction on the ground set, which merges the sets with and without a fixed point $x$. Mathlib writes this induction with the subfamilies `Finset.memberSubfamily` and `Finset.nonMemberSubfamily`. The form for a finite distributive lattice then follows from the representation theorem of Birkhoff, and all the corollaries follow from the form for lattices with a good choice of the four functions.

The last part is on the dual family, the family of the columns of the incidence matrix of $\mathcal{A}$. Its VC dimension is bounded in terms of the VC dimension of $\mathcal{A}$. The section also defines the $L$-intersecting families, a variant of the intersecting families of Section 3.

### Definitions

Fix a finite set $X$ with $n$ elements. For families $\mathcal{A}$ and $\mathcal{B}$, put $$\mathcal{A} \wedge \mathcal{B} = \{A \cap B : A \in \mathcal{A},\ B \in \mathcal{B}\}, \qquad \mathcal{A} \vee \mathcal{B} = \{A \cup B : A \in \mathcal{A},\ B \in \mathcal{B}\}.$$ In a lattice $L$, the same notation $S \wedge T$ and $S \vee T$ is used for the sets of the meets $a \wedge b$ and of the joins $a \vee b$ with $a \in S$ and $b \in T$. In Mathlib these are `𝒜 ⊼ ℬ` and `𝒜 ⊻ ℬ`. The set of the differences $\{a \setminus b : a \in S,\ b \in T\}$ is `Finset.diffs`, with the notation `s \\ t`.

**Definition (Subfamilies at a point).** Let $\mathcal{A}$ be a family and $a$ a point. The *non-member subfamily* of $\mathcal{A}$ at $a$ is $\mathcal{A}_0 = \{A \in \mathcal{A} : a \notin A\}$. The *member subfamily* is $\mathcal{A}_1 = \{A \setminus \{a\} : A \in \mathcal{A},\ a \in A\}$.

Both are families of sets without $a$. A set $B$ with $a \notin B$ is in $\mathcal{A}_1$ exactly when $B \cup \{a\} \in \mathcal{A}$, and the map $A \mapsto A \setminus \{a\}$ is injective on the members that contain $a$. So $|\mathcal{A}| = |\mathcal{A}_0| + |\mathcal{A}_1|$. These two subfamilies are the tool of each proof by induction on the ground set in this chapter. If $\mathcal{A}$ is a lower set, then $\mathcal{A}_1 \subseteq \mathcal{A}_0$, since $B \cup \{a\} \in \mathcal{A}$ gives $B \in \mathcal{A}$.

::: mathlib
`Finset.memberSubfamily` · `Mathlib.Combinatorics.SetFamily.Compression.Down`

`Finset.memberSubfamily a 𝒜` is the image of `{s ∈ 𝒜 | a ∈ s}` under `fun s => erase s a`, and `Finset.mem_memberSubfamily` gives `s ∈ memberSubfamily a 𝒜 ↔ insert a s ∈ 𝒜 ∧ a ∉ s`. The count is `Finset.card_memberSubfamily_add_card_nonMemberSubfamily`, and the inclusion for lower sets is `IsLowerSet.memberSubfamily_subset_nonMemberSubfamily`.

<?decl Finset.memberSubfamily?>
:::

::: mathlib
`Finset.nonMemberSubfamily` · `Mathlib.Combinatorics.SetFamily.Compression.Down`

`Finset.nonMemberSubfamily a 𝒜` is `{s ∈ 𝒜 | a ∉ s}`, and `Finset.mem_nonMemberSubfamily` gives `s ∈ nonMemberSubfamily a 𝒜 ↔ s ∈ 𝒜 ∧ a ∉ s`.

<?decl Finset.nonMemberSubfamily?>
:::

**Definition ($L$-intersecting family).** Let $L \subseteq \mathbb{N}$. A family $\mathcal{A}$ of finite sets is *$L$-intersecting* when $|A \cap B| \in L$ for any two different members $A \ne B$ of $\mathcal{A}$.

The definition fixes the sizes that the pairwise intersections can have. With $L = \{1, 2, 3, \dots\}$, it says that any two different members meet. This differs from the intersecting families of Section 3 only in the pairs $A = B$: an intersecting family must also avoid $\emptyset$. With $L = \{\lambda\}$ for one number $\lambda$, it is the condition of the theorem of Fisher on block designs. The first properties are direct. A subfamily of an $L$-intersecting family is $L$-intersecting, an $L$-intersecting family is $L'$-intersecting for each $L' \supseteq L$, the empty family is $L$-intersecting, and each family is $\mathbb{N}$-intersecting.

::: mathlib
`Set.IsIntersectingOf` · `Mathlib.Combinatorics.SetFamily.Intersecting`

`Set.IsIntersectingOf L 𝒜` is `𝒜.Pairwise fun s t ↦ #(s ∩ t) ∈ L` for `𝒜 : Set (Finset α)`. The four properties above are `Set.IsIntersectingOf.anti`, `Set.IsIntersectingOf.mono`, `Set.IsIntersectingOf.empty` and `Set.IsIntersectingOf.univ`. The index of this edition has no bound on the size of an $L$-intersecting family.

<?decl Set.IsIntersectingOf?>
:::

**Definition (Dual family).** Let $\mathcal{A}$ be a family of subsets of $X$. For $x \in X$, let $D_x = \{A \in \mathcal{A} : x \in A\}$. The *dual family* of $\mathcal{A}$ with respect to $X$ is $\mathcal{A}^*_X = \{D_x : x \in X\}$, a family of subfamilies of $\mathcal{A}$.

Write $\mathcal{A}$ as a matrix with a row for each member $A$, a column for each point $x$, and the entry $1$ when $x \in A$. Then the members of $\mathcal{A}$ are the rows, and the members of the dual family are the columns. Two points with the same column give the same member of $\mathcal{A}^*_X$, so $|\mathcal{A}^*_X| \le |X|$. The dual family is a family on the ground set $\mathcal{A}$, so it can shatter a set $\mathcal{S} \subseteq \mathcal{A}$ of members.

::: mathlib
`Finset.dualFamily` · `Mathlib.Combinatorics.SetFamily.DualVC`

`𝒜.dualFamily X` has the type `Finset (Finset (Finset α))`, and `Finset.mem_dualFamily` states `𝒞 ∈ 𝒜.dualFamily X ↔ ∃ x ∈ X, {A ∈ 𝒜 | x ∈ A} = 𝒞`. Its shattering and its VC dimension are the notions `Finset.Shatters` and `Finset.vcDim` of Section 3, on the type `Finset α`.

<?decl Finset.dualFamily?>
:::

### Theorems and proofs

#### The four functions theorem

In this part the values of the functions are non-negative real numbers. Mathlib allows any linearly ordered commutative semiring with the property `ExistsAddOfLE`, and the proof is the same.

**Lemma (one point).** Let $a_0, a_1, b_0, b_1, c_0, c_1, d_0, d_1 \ge 0$ satisfy $$a_0 b_0 \le c_0 d_0, \qquad a_0 b_1 \le c_0 d_1, \qquad a_1 b_0 \le c_0 d_1, \qquad a_1 b_1 \le c_1 d_1.$$ Then $(a_0 + a_1)(b_0 + b_1) \le (c_0 + c_1)(d_0 + d_1)$.

*Proof.* The left side is $a_0 b_0 + a_1 b_1 + (a_0 b_1 + a_1 b_0)$, and the right side is at least $c_0 d_0 + c_1 d_1 + c_0 d_1 + c_1 d_0$. Since $a_0 b_0 \le c_0 d_0$ and $a_1 b_1 \le c_1 d_1$, it suffices to show $a_0 b_1 + a_1 b_0 \le c_0 d_1 + c_1 d_0$. Put $z = c_0 d_1$. If $z = 0$, then $a_0 b_1 = a_1 b_0 = 0$ and there is nothing to prove. Let $z > 0$. Then $$c_1 d_0 = \frac{(c_0 d_0)(c_1 d_1)}{z} \ge \frac{(a_0 b_0)(a_1 b_1)}{z} = \frac{(a_0 b_1)(a_1 b_0)}{z}.$$ So it suffices to show $z^2 - z (a_0 b_1 + a_1 b_0) + (a_0 b_1)(a_1 b_0) \ge 0$. The left side is $(z - a_0 b_1)(z - a_1 b_0)$, a product of two numbers that are $\ge 0$ by the hypotheses. $\square$

**Theorem (four functions theorem on a power set).** Let $u$ be a finite set and let $f_1, f_2, f_3, f_4 \ge 0$ be functions on the subsets of $u$ with $$f_1(s)\, f_2(t) \le f_3(s \cap t)\, f_4(s \cup t) \qquad \text{for all } s, t \subseteq u.$$ Then for all families $\mathcal{A}, \mathcal{B}$ of subsets of $u$, $$\Big(\sum_{s \in \mathcal{A}} f_1(s)\Big)\Big(\sum_{t \in \mathcal{B}} f_2(t)\Big) \le \Big(\sum_{r \in \mathcal{A} \wedge \mathcal{B}} f_3(r)\Big)\Big(\sum_{r \in \mathcal{A} \vee \mathcal{B}} f_4(r)\Big).$$

*Proof.* First, the theorem for $\mathcal{A} = \mathcal{B} = 2^u$, the family of all subsets of $u$, gives the general case. Indeed, replace $f_1$ by $f_1 \cdot 1_{\mathcal{A}}$, $f_2$ by $f_2 \cdot 1_{\mathcal{B}}$, $f_3$ by $f_3 \cdot 1_{\mathcal{A} \wedge \mathcal{B}}$ and $f_4$ by $f_4 \cdot 1_{\mathcal{A} \vee \mathcal{B}}$, where $1_{\mathcal{F}}$ is the indicator of $\mathcal{F}$. The new functions satisfy the hypothesis: if $s \in \mathcal{A}$ and $t \in \mathcal{B}$, then $s \cap t \in \mathcal{A} \wedge \mathcal{B}$ and $s \cup t \in \mathcal{A} \vee \mathcal{B}$, and otherwise the left side is $0$. Their sums over $2^u$ are the four sums of the theorem.

So let $\mathcal{A} = \mathcal{B} = 2^u$, and use induction on $|u|$. For $u = \emptyset$ the only subset is $\emptyset$, and the claim is the hypothesis for $s = t = \emptyset$. For the step, let $u = u' \cup \{x\}$ with $x \notin u'$. For $s \subseteq u'$ and $i = 1, 2, 3, 4$, put $$g_i(s) = f_i(s) + f_i(s \cup \{x\}).$$ Each subset of $u$ is either a subset $s$ of $u'$ or a set $s \cup \{x\}$ with $s \subseteq u'$, so $\sum_{s \subseteq u} f_i(s) = \sum_{s \subseteq u'} g_i(s)$. By the induction hypothesis for $u'$, it suffices to show $g_1(s)\, g_2(t) \le g_3(s \cap t)\, g_4(s \cup t)$ for $s, t \subseteq u'$.

Fix $s, t \subseteq u'$ and put $$a_j = f_1(s \cup x_j), \quad b_j = f_2(t \cup x_j), \quad c_j = f_3((s \cap t) \cup x_j), \quad d_j = f_4((s \cup t) \cup x_j),$$ where $x_0 = \emptyset$ and $x_1 = \{x\}$. Since $x \notin s$ and $x \notin t$, $$(s \cup x_j) \cap (t \cup x_k) = (s \cap t) \cup (x_j \cap x_k), \qquad (s \cup x_j) \cup (t \cup x_k) = (s \cup t) \cup (x_j \cup x_k).$$ So the hypothesis for the pairs $(s \cup x_j, t \cup x_k)$ gives $a_0 b_0 \le c_0 d_0$, $a_0 b_1 \le c_0 d_1$, $a_1 b_0 \le c_0 d_1$ and $a_1 b_1 \le c_1 d_1$. The lemma gives $(a_0 + a_1)(b_0 + b_1) \le (c_0 + c_1)(d_0 + d_1)$, which is $g_1(s)\, g_2(t) \le g_3(s \cap t)\, g_4(s \cup t)$. $\square$

::: mathlib
`Finset.four_functions_theorem` · `Mathlib.Combinatorics.SetFamily.FourFunctions`

The statement takes `u : Finset α`, the four functions `Finset α → β`, the hypotheses `0 ≤ fᵢ`, and the inequality `f₁ s * f₂ t ≤ f₃ (s ∩ t) * f₄ (s ∪ t)` for `s ⊆ u` and `t ⊆ u`. For `𝒜 ⊆ u.powerset` and `ℬ ⊆ u.powerset` it concludes `(∑ s ∈ 𝒜, f₁ s) * ∑ s ∈ ℬ, f₂ s ≤ (∑ s ∈ 𝒜 ⊼ ℬ, f₃ s) * ∑ s ∈ 𝒜 ⊻ ℬ, f₄ s`. The lemma on one point is a private lemma of the file, and the induction step uses the subfamilies at the point $x$.

<?decl Finset.four_functions_theorem?>
:::

The form for lattices follows. Let $L$ be a finite distributive lattice and $f_1, \dots, f_4 \ge 0$ functions on $L$ with $f_1(a) f_2(b) \le f_3(a \wedge b) f_4(a \vee b)$. By the theorem of Birkhoff (Volume 4, Chapter 3), there is an injective map $\varphi$ from $L$ to the subsets of a finite set $u$ that keeps the meets and the joins. Extend each $f_i$ by $0$ outside $\varphi(L)$. The extended functions satisfy the hypothesis on $2^u$: if $s = \varphi(a)$ and $t = \varphi(b)$, then $s \cap t = \varphi(a \wedge b)$ and $s \cup t = \varphi(a \vee b)$, and otherwise the left side is $0$. For $S, T \subseteq L$, the theorem on $2^u$ with $\mathcal{A} = \varphi(S)$ and $\mathcal{B} = \varphi(T)$ gives $$\Big(\sum_{a \in S} f_1(a)\Big)\Big(\sum_{b \in T} f_2(b)\Big) \le \Big(\sum_{c \in S \wedge T} f_3(c)\Big)\Big(\sum_{d \in S \vee T} f_4(d)\Big).$$ This is `four_functions_theorem`, with the embedding `LatticeHom.birkhoffFinset`.

#### The corollaries

**Theorem (FKG inequality).** Let $L$ be a finite distributive lattice and $\mu \ge 0$ a function on $L$ with $\mu(a)\mu(b) \le \mu(a \wedge b)\mu(a \vee b)$ for all $a, b$. Let $f, g \ge 0$ be monotone functions on $L$. Then $$\Big(\sum_a \mu(a) f(a)\Big)\Big(\sum_a \mu(a) g(a)\Big) \le \Big(\sum_a \mu(a)\Big)\Big(\sum_a \mu(a) f(a) g(a)\Big).$$

*Proof.* Apply the four functions theorem for $L$ with $S = T = L$ and $$f_1 = \mu f, \qquad f_2 = \mu g, \qquad f_3 = \mu, \qquad f_4 = \mu f g.$$ The four functions are $\ge 0$. For the hypothesis, $a \le a \vee b$ and $b \le a \vee b$, and $f$ and $g$ are monotone and $\ge 0$, so $f(a) g(b) \le f(a \vee b) g(a \vee b)$. Multiply this by $\mu(a)\mu(b) \le \mu(a \wedge b)\mu(a \vee b)$, an inequality between non-negative numbers: $$\mu(a) f(a) \cdot \mu(b) g(b) \le \mu(a \wedge b) \cdot \mu(a \vee b) f(a \vee b) g(a \vee b).$$ Finally $L \wedge L = L$ and $L \vee L = L$, since $a \wedge a = a \vee a = a$. So the conclusion of the four functions theorem is the claim. $\square$

::: mathlib
`fkg` · `Mathlib.Combinatorics.SetFamily.FourFunctions`

The statement is `(∑ a, μ a * f a) * ∑ a, μ a * g a ≤ (∑ a, μ a) * ∑ a, μ a * (f a * g a)` for `[DistribLattice α]` and `[Fintype α]`, from `0 ≤ μ`, `0 ≤ f`, `0 ≤ g`, `Monotone f`, `Monotone g` and the condition on `μ`. The name is in the root namespace.

<?decl fkg?>
:::

In probability, the condition on $\mu$ says that $\mu$ is a log-supermodular weight. Divide by $(\sum \mu)^2$: the FKG inequality says that two increasing functions are positively correlated for the probability measure $\mu / \sum \mu$. With $L = 2^X$, $\mu = 1$, and $f, g$ the indicators of two upper sets $\mathcal{A}, \mathcal{B}$, it is $|\mathcal{A}|\,|\mathcal{B}| \le 2^n |\mathcal{A} \cap \mathcal{B}|$, the Harris-Kleitman inequality of Section 3.

**Proposition (Holley).** Let $L$ be a finite distributive lattice, and let $f, g \ge 0$ be functions on $L$ with $\sum f = \sum g$ and $f(a) g(b) \le f(a \wedge b) g(a \vee b)$ for all $a, b$. Then $\sum_a \mu(a) f(a) \le \sum_a \mu(a) g(a)$ for each monotone $\mu \ge 0$.

*Proof.* If $\sum f = 0$, then $f = g = 0$. Otherwise let $U$ be a non-empty upper set of $L$. Then $U \wedge L = L$, since $\top \in U$ and $\top \wedge a = a$, and $U \vee L = U$. The four functions theorem with $f_1 = f_3 = f$, $f_2 = f_4 = g$, $S = U$ and $T = L$ gives $(\sum_U f)(\sum g) \le (\sum f)(\sum_U g)$, so $\sum_U f \le \sum_U g$. Let $0 = t_0 < t_1 < \dots < t_m$ be the values of $\mu$ together with $0$, and let $U_k = \{a : \mu(a) \ge t_k\}$, an upper set since $\mu$ is monotone. Then $\mu = \sum_{k=1}^m (t_k - t_{k-1}) 1_{U_k}$, and the claim is a sum of the inequalities for the sets $U_k$ with the weights $t_k - t_{k-1} > 0$. $\square$

**Proposition (Daykin).** For finite subsets $S, T$ of a distributive lattice, $|S|\,|T| \le |S \wedge T|\,|S \vee T|$.

*Proof.* This is the four functions theorem with $f_1 = f_2 = f_3 = f_4 = 1$, on the finite distributive sublattice that $S \cup T$ generates. $\square$

**Proposition (Marica and Schönheim).** For a finite family $\mathcal{A}$ of subsets of $X$, the family $\mathcal{A} \setminus\setminus \mathcal{A} = \{A \setminus B : A, B \in \mathcal{A}\}$ has at least $|\mathcal{A}|$ members.

*Proof.* Let $\mathcal{A}^c = \{X \setminus B : B \in \mathcal{A}\}$, so $|\mathcal{A}^c| = |\mathcal{A}|$. Then $\mathcal{A} \wedge \mathcal{A}^c = \{A \setminus B\} = \mathcal{A} \setminus\setminus \mathcal{A}$, and $\mathcal{A} \vee \mathcal{A}^c = \{X \setminus (B \setminus A)\}$ is the family of the complements of $\mathcal{A} \setminus\setminus \mathcal{A}$, of the same size. Daykin's inequality gives $|\mathcal{A}|^2 \le |\mathcal{A} \setminus\setminus \mathcal{A}|^2$. $\square$

Mathlib states the last result in a generalized Boolean algebra, where there is no top element. The proof there works below the supremum of the finite set, where complements exist.

::: mathlib
`holley` · `Mathlib.Combinatorics.SetFamily.FourFunctions`

The statement is `∑ a, μ a * f a ≤ ∑ a, μ a * g a` from `0 ≤ μ`, `0 ≤ f`, `0 ≤ g`, `Monotone μ`, `∑ a, f a = ∑ a, g a` and `f a * g b ≤ f (a ⊓ b) * g (a ⊔ b)`. Daykin's inequality is `Finset.le_card_infs_mul_card_sups`, `#s * #t ≤ #(s ⊼ t) * #(s ⊻ t)`, and the inequality of Marica and Schönheim is `Finset.card_le_card_diffs`, `#s ≤ #(s \\ s)`.

<?decl holley?>
:::

#### The dual family

**Lemma.** A family $\mathcal{C}$ is a member of $\mathcal{A}^*_X$ exactly when $\mathcal{C} = D_x$ for some $x \in X$.

*Proof.* The dual family is the image of $X$ under $x \mapsto D_x$. $\square$

**Lemma (Assouad).** Let the dual family $\mathcal{A}^*_X$ shatter a set $\mathcal{S}$ of members of $\mathcal{A}$ with $|\mathcal{S}| \ge 2^m$. Then $\mathcal{A}$ shatters a set $T \subseteq X$ with $|T| = m$.

*Proof.* Choose $2^m$ different members $A_w \in \mathcal{S}$, one for each word $w \in \{0, 1\}^m$. Since the dual family shatters $\mathcal{S}$, for $i = 1, \dots, m$ there is $x_i \in X$ with $\mathcal{S} \cap D_{x_i} = \{A_w : w_i = 1\}$. So $x_i \in A_w$ exactly when $w_i = 1$. The points $x_1, \dots, x_m$ are different, since for $i \ne j$ the word with $w_i = 1$ and $w_j = 0$ separates them. Let $T = \{x_1, \dots, x_m\}$. For $R \subseteq T$, let $w_i = 1$ exactly when $x_i \in R$. Then $T \cap A_w = R$, and $A_w \in \mathcal{A}$. So $\mathcal{A}$ shatters $T$. $\square$

**Corollary.** If $\mathcal{A}$ has VC dimension at most $d$, then $\mathcal{A}^*_X$ has VC dimension at most $2^{d+1} - 1$.

*Proof.* If the dual family shatters a set of $2^{d+1}$ or more members, the lemma gives a set of $d + 1$ points that $\mathcal{A}$ shatters, which is false. $\square$

::: mathlib
`Finset.vcDim_dualFamily_le` · `Mathlib.Combinatorics.SetFamily.DualVC`

The statement is `𝒜.vcDim ≤ d → (𝒜.dualFamily X).vcDim ≤ 2 ^ (d + 1) - 1`. The lemma is `Finset.exists_shatters_of_dualFamily_shatters`, with the hypothesis `(𝒜.dualFamily X).Shatters S` and `2 ^ n ≤ #S`, and the conclusion `∃ T ⊆ X, #T = n ∧ 𝒜.Shatters T`.

<?decl Finset.vcDim_dualFamily_le?>
:::

### Examples

**Example (Daykin on a small family).** In $2^{\{1, 2\}}$, let $S = \{\{1\}, \{2\}\}$ and $T = \{\{1\}\}$. Then $S \wedge T = \{\emptyset, \{1\}\}$ and $S \vee T = \{\{1\}, \{1, 2\}\}$, and $|S|\,|T| = 2 \le 4$. For $\mathcal{A} = \{\emptyset, \{1\}, \{1, 2\}\}$, the differences are $\emptyset$, $\{1\}$, $\{2\}$ and $\{1, 2\}$, four sets, at least $|\mathcal{A}| = 3$.

**Example (a dual family).** Let $X = \{1, 2, 3\}$ and $\mathcal{A} = \{A, B\}$ with $A = \{1, 2\}$ and $B = \{2, 3\}$. Then $D_1 = \{A\}$, $D_2 = \{A, B\}$ and $D_3 = \{B\}$. No column is empty, so the dual family does not shatter $\{A, B\}$. It shatters $\{A\}$, with $D_1$ and $D_3$.

### The library around it

- `Finset.mem_dualFamily`: the members of `𝒜.dualFamily X` are the sets `{A ∈ 𝒜 | x ∈ A}` for `x ∈ X`; this is the first lemma on the dual family.
- `Finset.exists_shatters_of_dualFamily_shatters`: the lemma of Assouad above.
- `Finset.le_card_infs_mul_card_sups` and `Finset.card_le_card_diffs`: the inequalities of Daykin and of Marica and Schönheim, in the box of `holley`.

### Exercises

1. (A) Check the hypotheses of the one point lemma for $a_1 = d_1 = 2$ and all other numbers $1$, and show that its conclusion holds with equality.
2. (A) Show that $\mathcal{A}$ is intersecting exactly when it is $\{1, 2, \dots\}$-intersecting and $\emptyset \notin \mathcal{A}$.
3. (B) Deduce the Harris-Kleitman inequality for two lower sets from the FKG inequality.
4. (B) Find a family $\mathcal{A}$ on $\{1, 2, 3\}$ with $|\mathcal{A} \setminus\setminus \mathcal{A}| = |\mathcal{A}| = 4$.
5. (C) Let $|X| = m \ge 1$. Show that the dual family of $2^X$ has VC dimension $\lfloor \log_2 m \rfloor$.

### Notes and history

The four functions theorem is due to Ahlswede and Daykin, and the FKG inequality to Fortuin, Kasteleyn and Ginibre, who found it in statistical physics. The dual bound is due to Assouad.

### Reference

<?reference?>
