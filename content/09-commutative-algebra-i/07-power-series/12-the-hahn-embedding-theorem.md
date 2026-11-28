---
title: The Hahn embedding theorem
kind: theory
modules:
  - Mathlib.RingTheory.HahnSeries.HahnEmbedding
explains:
  E3: [hahnEmbedding_isOrderedAddMonoid]
  E1: auto
families: []
requires: [V04, V06.C07]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The Hahn embedding theorem

### Overview

An archimedean ordered abelian group is a subgroup of $\mathbb{R}$, up to isomorphism. A general ordered abelian group can contain elements that are infinitely larger than others, such as $(1, 0)$ and $(0, 1)$ in $\mathbb{Z}^2$ with the lexicographic order. The theorem of Hahn says that the Hahn series of Section 3 are a universal model for this situation: every ordered abelian group $M$ embeds into the group of Hahn series with real coefficients, indexed by the archimedean classes of $M$, and the embedding sends the class of an element to the order of its image. This section proves the theorem. The proof reduces to an ordered $\mathbb{Q}$-vector space, embeds each archimedean layer into $\mathbb{R}$, and extends the embedding by Zorn's lemma.

### Definitions

Let $M$ be an ordered abelian group: an abelian group with a linear order such that $a \le b$ implies $a + c \le b + c$. Write $|a| = \max(a, -a)$. Volume 6, Chapter 7, Section 8 defines the archimedean classes.

**Definition (Archimedean class).** Two elements $a, b \in M$ are in the same archimedean class if $|b| \le m |a|$ and $|a| \le n |b|$ for some $m, n \in \mathbb{N}$. The class of $a$ is $\operatorname{mk} a$. The classes are ordered by $\operatorname{mk} a \le \operatorname{mk} b$ if $|b| \le n |a|$ for some $n \in \mathbb{N}$. Let $\Gamma$ be the set of classes other than $\operatorname{mk} 0$.

So a large element has a small class, and $\operatorname{mk} 0 = \top$ is the largest class. The relation $\operatorname{mk} a < \operatorname{mk} b$ says that $|b|$ is infinitely smaller than $|a|$: $n |b| < |a|$ for every $n$. The group $M$ is archimedean exactly when $\Gamma$ has at most one element. In $\mathbb{Z}^2$ with the lexicographic order, $\Gamma$ has two elements, $\operatorname{mk}(1, 0) < \operatorname{mk}(0, 1)$.

Two rules on classes are used all the time.

1. $\operatorname{mk}(a + b) \ge \min(\operatorname{mk} a, \operatorname{mk} b)$, and $\operatorname{mk}(a + b) = \operatorname{mk} a$ if $\operatorname{mk} a < \operatorname{mk} b$.
2. $\operatorname{mk}(n a) = \operatorname{mk} a$ for every integer $n \ne 0$.

*Proof.* For rule 1, $|a + b| \le |a| + |b| \le 2 \max(|a|, |b|)$, so $\operatorname{mk}(a + b) \ge \min(\operatorname{mk} a, \operatorname{mk} b)$. If $\operatorname{mk} a < \operatorname{mk} b$, then $2 |b| < |a|$, so $|a| \le 2|a| - 2|b| \le 2 |a + b|$, and $\operatorname{mk}(a + b) \le \operatorname{mk} a$. Rule 2 follows from $|a| \le |n a| \le |n| \, |a|$. $\square$

Let $H$ be the group of Hahn series over $\Gamma$ with real coefficients (Section 3): the functions $s \colon \Gamma \to \mathbb{R}$ whose support is well ordered. For $s \ne 0$ the order $\operatorname{ord} s$ is the least element of the support, and $\operatorname{ord} 0 = \top$. With the lexicographic order of Section 3, $H$ is an ordered abelian group, and $s > 0$ exactly when $s \ne 0$ and the coefficient of $s$ at $\operatorname{ord} s$ is positive.

### Theorems and proofs

**Theorem (Hahn embedding).** Let $M$ be an ordered abelian group and $\Gamma$ the set of its nonzero archimedean classes. There is an injective group homomorphism $\varphi \colon M \to H$ that preserves the order and satisfies $\operatorname{ord} \varphi(a) = \operatorname{mk} a$ for all $a \in M$.

::: mathlib
`hahnEmbedding_isOrderedAddMonoid` · `Mathlib.RingTheory.HahnSeries.HahnEmbedding`

The statement `∃ f : M →+o Lex ℝ⟦FiniteArchimedeanClass M⟧, Function.Injective f ∧ ∀ a, ArchimedeanClass.mk a = FiniteArchimedeanClass.withTopOrderIso M (ofLex (f a)).orderTop`. Here `FiniteArchimedeanClass M` is the set $\Gamma$, the type `Lex` carries the lexicographic order, `HahnSeries.orderTop` is $\operatorname{ord}$, and the isomorphism `FiniteArchimedeanClass.withTopOrderIso M` identifies $\Gamma$ with $\top$ added with all classes. The form for ordered $\mathbb{Q}$-vector spaces, a strictly monotone $\mathbb{Q}$-linear map, is `hahnEmbedding_isOrderedModule_rat`.

<?decl hahnEmbedding_isOrderedAddMonoid?>
:::

The proof has five steps, each a lemma. The idea is to build $\varphi$ one layer at a time. The elements of one class $c$, modulo the elements of larger classes, form an archimedean group, and Hölder's lemma embeds it into $\mathbb{R}$; this gives the coefficient of $\varphi(a)$ at $c$. The coefficients at the other places are then chosen by Zorn's lemma.

**Lemma 1 (Reduction to $\mathbb{Q}$-vector spaces).** It is enough to prove the theorem when $M$ is an ordered $\mathbb{Q}$-vector space, that is, a $\mathbb{Q}$-vector space with an order as above. Then $\varphi$ can be taken $\mathbb{Q}$-linear.

*Proof.* An ordered abelian group is torsion free: $a > 0$ gives $n a > 0$ for $n \ge 1$. Let $D$ be its divisible hull, the set of formal quotients $a / n$ with $a \in M$ and $n \ge 1$, where $a / n = b / m$ if $m a = n b$. It is a $\mathbb{Q}$-vector space, and $a / n \le b / m$ if $m a \le n b$ is a well defined order that makes $D$ an ordered group. The map $a \mapsto a / 1$ embeds $M$ into $D$ and preserves the order. By $|a / n| \le |a| \le n |a / n|$, every class of $D$ contains an element of $M$, so the classes of $M$ and $D$ are the same, with the same order. The restriction to $M$ of an embedding of $D$ is an embedding of $M$. $\square$

From now on $V$ is an ordered $\mathbb{Q}$-vector space. For $q \in \mathbb{Q}$ with $q \ne 0$, $\operatorname{mk}(q v) = \operatorname{mk} v$ by rule 2 applied to the numerator and the denominator. For $c \in \Gamma$ let
$$V^c = \{v \in V : \operatorname{mk} v \ge c\}, \qquad V_c = \{v \in V : \operatorname{mk} v > c\}.$$
By the two rules these are $\mathbb{Q}$-subspaces, and $V_c \subseteq V^c$. Choose a complement $C_c$, so that $V^c = C_c \oplus V_c$. Every vector space has a basis, and a subspace has a complement; this is linear algebra outside the subject of this section (Volume 7). Let $\pi_c \colon V^c \to C_c$ be the projection along $V_c$. Every nonzero $u \in C_c$ has $\operatorname{mk} u = c$, since $u \in V^c$ and $u \notin V_c$.

**Lemma 2 (Hölder).** Let $C$ be an ordered $\mathbb{Q}$-vector space in which all nonzero elements have the same class. There is an injective $\mathbb{Q}$-linear map $\iota \colon C \to \mathbb{R}$ that preserves the order.

*Proof.* If $C = 0$, take $\iota = 0$. Otherwise fix $e > 0$ in $C$. For $u \in C$ let $L(u) = \{q \in \mathbb{Q} : q e \le u\}$ and $U(u) = \{q \in \mathbb{Q} : q e \ge u\}$. There is $n$ with $|u| \le n e$, so $-n \in L(u)$ and $n \in U(u)$. Each $q \in L(u)$ is at most each $q' \in U(u)$, and $L(u) \cup U(u) = \mathbb{Q}$ because the order is linear. So $\iota(u) = \sup L(u) = \inf U(u)$ is a real number.

If $q \in L(u)$ and $q' \in L(u')$, then $(q + q') e \le u + u'$. So $\iota(u + u') \ge \iota(u) + \iota(u')$. Also $L(-u) = -U(u)$, so $\iota(-u) = -\iota(u)$. Then $\iota(u) = \iota((u + u') - u') \ge \iota(u + u') - \iota(u')$, and $\iota$ is additive. An additive map between $\mathbb{Q}$-vector spaces is $\mathbb{Q}$-linear. If $u \le u'$, then $L(u) \subseteq L(u')$, so $\iota$ preserves the order. If $u > 0$, then $u$ and $e$ have the same class, so $e \le n u$ for some $n \ge 1$, and $1/n \in L(u)$. So $\iota(u) \ge 1/n > 0$, and $\iota$ is injective. $\square$

For each $c \in \Gamma$ fix such a map $\iota_c \colon C_c \to \mathbb{R}$. Call a pair $(W, \varphi)$ good if $W$ is a subspace of $V$, $\varphi \colon W \to H$ is $\mathbb{Q}$-linear, and every nonzero $w \in W$ with $c = \operatorname{mk} w$ satisfies
$$\operatorname{ord} \varphi(w) = c \quad \text{and} \quad \varphi(w)(c) = \iota_c(\pi_c(w)). \tag{G}$$

**Lemma 3 (A good map is an embedding).** If $(W, \varphi)$ is good, then $\varphi$ is injective and preserves the order.

*Proof.* Let $w \in W$ with $w > 0$, and $c = \operatorname{mk} w$. Write $w = \pi_c(w) + v$ with $v \in V_c$. Then $\operatorname{mk} v > c$, so $|v| < w$, and $\pi_c(w) = w - v > 0$. By Lemma 2, $\iota_c(\pi_c(w)) > 0$. By (G) the coefficient of $\varphi(w)$ at its order is positive, so $\varphi(w) > 0$. A homomorphism of ordered groups that maps positive elements to positive elements preserves the strict order, so it is injective. $\square$

**Lemma 4 (The start).** The sum $W_0 = \sum_{c \in \Gamma} C_c$ is direct, and $\varphi_0 \bigl( \sum_c u_c \bigr) = \sum_c \iota_c(u_c) \, t^c$ makes $(W_0, \varphi_0)$ good. Here $t^c$ is the series with the coefficient $1$ at $c$ and $0$ elsewhere.

*Proof.* Let $w = u_{c_1} + \cdots + u_{c_r}$ with $c_1 < \cdots < c_r$ and nonzero $u_{c_i} \in C_{c_i}$. The classes of the terms are $c_1 < \cdots < c_r$, so rule 1 gives $\operatorname{mk} w = c_1$, and $w \ne 0$. So the sum is direct, and $\varphi_0$ is well defined and linear. The series $\varphi_0(w)$ has finite support $\{c_1, \dots, c_r\}$, because each $\iota_{c_i}$ is injective. So $\operatorname{ord} \varphi_0(w) = c_1 = \operatorname{mk} w$. Also $u_{c_2} + \cdots + u_{c_r} \in V_{c_1}$, so $\pi_{c_1}(w) = u_{c_1}$, and the coefficient at $c_1$ is $\iota_{c_1}(\pi_{c_1}(w))$. $\square$

**Lemma 5 (Extension).** Let $(W, \varphi)$ be good with $W_0 \subseteq W$, and let $x \in V \setminus W$. Then $\varphi$ extends to a good map on $W + \mathbb{Q} x$.

*Proof.* Let $A = \{\operatorname{mk}(x - w) : w \in W\}$. Since $x \notin W$, $A \subseteq \Gamma$.

First, $A$ has no largest element. Let $c = \operatorname{mk}(x - w)$ with $w \in W$, and $u = \pi_c(x - w)$. Then $u \in C_c \subseteq W_0 \subseteq W$, and $x - (w + u) \in V_c$. So $\operatorname{mk}(x - (w + u)) > c$, and this class is in $A$.

For each $c \in A$ choose $w_c \in W$ with $\operatorname{mk}(x - w_c) = c$. Define $h \colon \Gamma \to \mathbb{R}$: for $\gamma \in \Gamma$, let $h(\gamma) = \varphi(w_c)(\gamma)$ for any $c \in A$ with $c > \gamma$, and $h(\gamma) = 0$ if no element of $A$ is larger than $\gamma$. This does not depend on $c$. If $c, c' \in A$ are both larger than $\gamma$, then
$$\operatorname{mk}(w_c - w_{c'}) = \operatorname{mk} \bigl( (x - w_{c'}) - (x - w_c) \bigr) \ge \min(c, c') > \gamma$$
by rule 1. By (G), $\operatorname{ord} \varphi(w_c - w_{c'}) > \gamma$, so $\varphi(w_c)$ and $\varphi(w_{c'})$ have the same coefficient at $\gamma$.

The support of $h$ is well ordered. Let $S$ be a nonempty subset of the support, $\gamma \in S$, and $c \in A$ with $c > \gamma$. The set $S' = \{s \in S : s < c\}$ contains $\gamma$, and it lies in the support of $\varphi(w_c)$, which is well ordered. Its least element is the least element of $S$, since every $s \in S$ smaller than it is also smaller than $c$. So $h \in H$. By the construction, for each $c \in A$,
$$\operatorname{ord} \bigl( h - \varphi(w_c) \bigr) \ge c. \tag{1}$$

The sum $W + \mathbb{Q} x$ is direct. Define $\varphi'(w + q x) = \varphi(w) + q h$. It is $\mathbb{Q}$-linear and extends $\varphi$. It remains to check (G) for $z = w + q x$ with $q \ne 0$. Write $z = q (x - w')$ with $w' = -w / q \in W$. Both sides of (G) are multiplied by $q$ when $x - w'$ is replaced by $q(x - w')$, and the class does not change. So it is enough to check (G) for $y = x - w'$.

Let $c = \operatorname{mk} y \in A$. Choose $c' \in A$ with $c' > c$. Then $y = (x - w_{c'}) + (w_{c'} - w')$, and $\operatorname{mk}(x - w_{c'}) = c' > c$, so rule 1 gives $\operatorname{mk}(w_{c'} - w') = c$. Now
$$\varphi'(y) = h - \varphi(w') = \bigl( h - \varphi(w_{c'}) \bigr) + \varphi(w_{c'} - w').$$
The first term has order at least $c' > c$ by (1). The second term has order $c$ and the coefficient $\iota_c(\pi_c(w_{c'} - w'))$ at $c$, by (G) for $W$. So $\operatorname{ord} \varphi'(y) = c$, and the coefficient of $\varphi'(y)$ at $c$ is $\iota_c(\pi_c(w_{c'} - w'))$. Finally $x - w_{c'} \in V_c$, so $\pi_c(y) = \pi_c(w_{c'} - w')$. This is (G) for $y$. $\square$

*Proof of the theorem.* By Lemma 1, let $M = V$ be an ordered $\mathbb{Q}$-vector space. Consider the set of good pairs $(W, \varphi)$ with $W_0 \subseteq W$ and $\varphi$ an extension of $\varphi_0$, ordered by extension. It is not empty by Lemma 4. The union of a chain is a good pair, because (G) is a condition on one element at a time. By Zorn's lemma (Volume 4) there is a maximal good pair $(W, \varphi)$. By Lemma 5, $W = V$. By Lemma 3, $\varphi$ is injective and preserves the order. By (G), $\operatorname{ord} \varphi(v) = \operatorname{mk} v$ for $v \ne 0$, and $\operatorname{ord} \varphi(0) = \top = \operatorname{mk} 0$. $\square$

### Examples

**Example (An archimedean group).** Let $M = \mathbb{Z} + \mathbb{Z} \sqrt 2 \subseteq \mathbb{R}$. All nonzero elements are in one class $c$, so $\Gamma = \{c\}$ and $H = \mathbb{R}$, the series with support in $\{c\}$. The theorem gives an injective order preserving homomorphism $M \to \mathbb{R}$, as Lemma 2 does. Here the inclusion is one, and so is $a \mapsto \lambda a$ for every $\lambda > 0$: the embedding is not unique.

**Example (The lexicographic plane).** Let $M = \mathbb{Z}^2$ with $(a, b) > 0$ if $a > 0$, or $a = 0$ and $b > 0$. Every $(a, b)$ with $a \ne 0$ has the class $c_1 = \operatorname{mk}(1, 0)$, since $|(a, b)| \le |a| \, (2, 0)$ and $(1, 0) \le |(a, b)|$. The elements $(0, b)$ with $b \ne 0$ have the class $c_2 = \operatorname{mk}(0, 1)$, and $c_1 < c_2$ because $n (0, 1) < (1, 0)$ for all $n$. So $\Gamma = \{c_1, c_2\}$, and $\varphi(a, b) = a \, t^{c_1} + b \, t^{c_2}$ is an embedding: the order of $\varphi(a, b)$ is $c_1$ if $a \ne 0$ and $c_2$ if $a = 0 \ne b$, and the lexicographic order of $H$ is the order of $M$.

**Example (Polynomials as infinitely large elements).** Let $M = \mathbb{R}[X]$, ordered by the sign of the leading coefficient, so that $X$ is larger than every real number. The class of $p \ne 0$ is determined by $\deg p$, and a larger degree gives a smaller class. Write $c_d$ for the class of $X^d$, so $\Gamma = \{c_0 > c_1 > c_2 > \cdots\}$. The map $\varphi(\sum a_d X^d) = \sum a_d t^{c_d}$ is an embedding. Its leading term is the term of the highest degree, because $c_d$ is the least class in the support.

**Counterexample (Monotone is not enough).** The map $\mathbb{Z}^2 \to \mathbb{R}$, $(a, b) \mapsto a$, of the lexicographic plane is an order preserving homomorphism, but it is not injective. In fact no injective order preserving homomorphism $\varphi \colon \mathbb{Z}^2 \to \mathbb{R}$ exists. Let $r = \varphi(1, 0)$ and $s = \varphi(0, 1)$. Since $(0, 1) > 0$ and $\varphi$ is injective, $s > 0$, so $n s > r$ for some $n$. But $n (0, 1) < (1, 0)$ gives $n s \le r$. So a single real number cannot record two classes, and the Hahn series are needed.

### The library around it

Section 3 of this chapter is the guide to Hahn series and to their lexicographic order, `HahnSeries.leadingCoeff_pos_iff`. Volume 6, Chapter 7, Section 8 is the guide to `ArchimedeanClass` and `ArchimedeanClass.mk_le_mk`. The divisible hull of Lemma 1 is `DivisibleHull`, with `DivisibleHull.coe_injective` and `DivisibleHull.archimedeanClassOrderIso`. Hölder's lemma for one class is `Archimedean.exists_orderAddMonoidHom_real_injective`. The general form for ordered modules over an archimedean field, with the strata $C_c$ as `HahnEmbedding.ArchimedeanStrata` and the maps $\iota_c$ as `HahnEmbedding.Seed`, is `hahnEmbedding_isOrderedModule`, which Volume 7 treats. The Mathlib proof follows the same steps as this section.

### Exercises

1. (A) Find the archimedean classes of $\mathbb{Z}^3$ with the lexicographic order, and write down an embedding into $H$.
2. (A) Show that $\operatorname{mk}(a + b) = \operatorname{mk} b$ when $\operatorname{mk} b < \operatorname{mk} a$, and that $\operatorname{mk}(a + b) > \operatorname{mk} a$ can happen when $\operatorname{mk} a = \operatorname{mk} b$.
3. (B) Show that the map $\iota$ of Lemma 2 is unique up to a positive factor: every injective order preserving homomorphism $C \to \mathbb{R}$ is $\lambda \iota$ with $\lambda > 0$.
4. (B) Let $M$ be an ordered abelian group with finitely many classes $c_1 < \cdots < c_r$. Show without Zorn's lemma that $M$ embeds into $\mathbb{R}^r$ with the lexicographic order.
5. (B) Show that the field $\mathbb{R}(X)$ of rational functions, ordered so that $X$ is larger than every real number, has the classes of the elements $X^d$ with $d \in \mathbb{Z}$, and show that the map that sends an expansion $\sum_{d \le N} a_d X^d$ at infinity to $\sum_{d \le N} a_d t^{c_d}$ is an embedding. Compute the image of $1/(X - 1)$.
6. (C) Show that an ordered abelian group is archimedean if and only if it is isomorphic, as an ordered group, to a subgroup of $\mathbb{R}$.

### Notes and history

The theorem is named after Hans Hahn. The Mathlib modules cite Hausner and Wendel for the proof by archimedean strata and Zorn's lemma, and Clifford for the form for groups. Lemma 2 is Hölder's theorem on archimedean groups.

### Reference

<?reference?>
