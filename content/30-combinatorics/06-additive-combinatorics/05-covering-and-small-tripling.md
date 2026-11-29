---
title: Covering and small tripling
kind: theory
modules:
  - Mathlib.Combinatorics.Additive.RuzsaCovering
  - Mathlib.Combinatorics.Additive.SmallTripling
  - Mathlib.Combinatorics.Additive.PluenneckeRuzsa
explains:
  E3: [Set.ruzsa_covering_add, Finset.small_pow_of_small_tripling]
  E2: [Finset.ruzsa_triangle_inequality_invMul_mul_mul, Finset.small_nsmul_of_small_tripling, Finset.small_alternating_pow_of_small_tripling, Set.ruzsa_covering_mul]
  E1: auto
families: []
requires: [V03.C03, V03.C06, V05.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Covering and small tripling

### Overview

Section 2 of this chapter studies a finite set $A$ in an abelian group with small doubling, $|A + A| \le K|A|$. The Plünnecke-Ruzsa inequality of that section then bounds every iterated sumset $mA - nA$. This section treats two results that go beyond that setting.

The first result is the Ruzsa covering lemma for finite sets, in the form that Mathlib states for sets and not for finsets. It says that a set $A$ with $|A + B| \le K|B|$ is covered by at most $K$ translates of $B - B$. The proof is a reduction to the form for finite sets of Section 2. The reduction is short, but it shows how Mathlib passes between `Set` and `Finset`.

The second result is about groups that are not abelian. In such a group, a set can have small doubling and large tripling: the second example of this section has $|A^2| \le 3|A|$ and $|A^3|$ close to $(n - 1)|A|$. Thus the doubling alone does not control the powers. The tripling does: if $A^{-1} = A$ and $|A^3| \le K|A|$, then $|A^m| \le K^{m-2}|A|$ for each $m \ge 3$. The proof uses a form of the Ruzsa triangle inequality that holds in every group.

Throughout, $G$ is a group, and for finite sets $A, B \subseteq G$ the product set is $AB = \{ab : a \in A,\ b \in B\}$, the inverse set is $A^{-1} = \{a^{-1} : a \in A\}$, and $A^m$ is the product of $m$ copies of $A$. In an additive group these are $A + B$, $-A$ and $mA$.

### Definitions

**Definition (Symmetric set, tripling constant).** A set $A \subseteq G$ is *symmetric* when $A^{-1} = A$. For a finite non-empty set $A$, the *tripling constant* is the number $|A^3|/|A|$. The set $A$ has *tripling at most $K$* when $|A^3| \le K|A|$.

A symmetric set is closed under inverses, so the powers $A^m$ are also symmetric: $(a_1 \cdots a_m)^{-1} = a_m^{-1} \cdots a_1^{-1}$. If $1 \in A$, then $A \subseteq A^2 \subseteq A^3 \subseteq \cdots$. In general, for non-empty $A$, $|A^m| \ge |A^{m-1}|$, because $A^{m-1} a \subseteq A^m$ for a fixed $a \in A$, and right multiplication by $a$ is injective. This is `Finset.Nonempty.card_pow_mono`. Thus a set with tripling at most $K$ and $A \ne \emptyset$ has $|A^2| \le |A^3| \le K|A|$, and $K \ge 1$.

### Theorems and proofs

**Theorem (Ruzsa covering lemma for finite sets).** Let $G$ be an additive group, and let $A, B \subseteq G$ be finite sets with $B$ non-empty and $|A + B| \le K|B|$ for a real number $K$. Then there is a finite set $F \subseteq A$ with $|F| \le K$ and $A \subseteq F + (B - B)$.

::: mathlib
`Set.ruzsa_covering_add` · `Mathlib.Combinatorics.Additive.RuzsaCovering`

`Set.ruzsa_covering_add (hA : A.Finite) (hB : B.Finite) (hB₀ : B.Nonempty) (hK : Nat.card (A + B) ≤ K * Nat.card B) : ∃ F ⊆ A, Nat.card F ≤ K ∧ A ⊆ F + (B - B) ∧ F.Finite`, for `A B : Set G` in an `AddGroup`. The size of a set is `Nat.card` of its subtype, which is $0$ for an infinite set, so the hypotheses of finiteness are needed. The group need not be commutative, and the multiplicative form is `Set.ruzsa_covering_mul`.

<?decl Set.ruzsa_covering_add?>
:::

*Proof.* Since $A$ and $B$ are finite, they are the sets of elements of two finsets $A'$ and $B'$. The pointwise sum of two finsets has the sum of the two sets as its set of elements, so $A + B$ is the set of elements of $A' + B'$. For a finset $S$, the cardinality `Nat.card` of its set of elements is the number of elements of $S$. Thus the hypothesis says $|A' + B'| \le K|B'|$, and $B'$ is non-empty. The Ruzsa covering lemma of Section 2 of this chapter, `Finset.ruzsa_covering_add`, gives a finset $F' \subseteq A'$ with $|F'| \le K$ and $A' \subseteq F' + (B' - B')$. Let $F$ be the set of elements of $F'$. Then $F$ is finite, $F \subseteq A$, $|F| = |F'| \le K$, and $F + (B - B)$ is the set of elements of $F' + (B' - B')$, so it contains $A$. $\square$

The proof in Section 2 is for an abelian group, but it does not use commutativity. It chooses a maximal $F \subseteq A$ such that the translates $f + B$, $f \in F$, are pairwise disjoint. It then shows that each $a \in A$ has $a + b = f + b'$ for some $f \in F$ and $b, b' \in B$, so $a = f + (b' - b)$. In a non-abelian group, the same steps give $a = f + b' - b$, which is in $F + (B - B)$.

**Lemma (Ruzsa triangle inequality in a group).** For finite sets $A, B, C$ in a group $G$,
$$|B|\,|A^{-1}C| \le |BA|\,|BC|.$$

::: mathlib
`Finset.ruzsa_triangle_inequality_invMul_mul_mul` · `Mathlib.Combinatorics.Additive.PluenneckeRuzsa`

`ruzsa_triangle_inequality_invMul_mul_mul (A B C : Finset G) : #B * #(A⁻¹ * C) ≤ #(B * A) * #(B * C)`, for a `Group G` with `DecidableEq G`. The additive form is `Finset.ruzsa_triangle_inequality_negAdd_add_add`.

<?decl Finset.ruzsa_triangle_inequality_invMul_mul_mul?>
:::

*Proof.* For each $x \in A^{-1}C$, choose one representation $x = a_x^{-1} c_x$ with $a_x \in A$ and $c_x \in C$. Define
$$\phi : B \times A^{-1}C \to BA \times BC, \qquad \phi(b, x) = (b a_x,\ b c_x).$$
The map is injective. Let $\phi(b, x) = (u, v)$. Then $u^{-1} v = a_x^{-1} b^{-1} b c_x = a_x^{-1} c_x = x$, so $x$ is determined by $(u, v)$. Then $a_x$ is determined, and $b = u a_x^{-1}$. The sizes of the two sides of an injection give the inequality. $\square$

The form with $A - C$ in Section 2 is the case of an abelian group, with $A$ replaced by $-A$. The present form puts the inverse on the left factor, and this order is the one that the next proof needs.

**Theorem (Small tripling gives small powers).** Let $A$ be a finite symmetric set in a group $G$ with $|A^3| \le K|A|$. Then for each $m \ge 3$,
$$|A^m| \le K^{m-2}\,|A|.$$

::: mathlib
`Finset.small_pow_of_small_tripling` · `Mathlib.Combinatorics.Additive.SmallTripling`

`small_pow_of_small_tripling (hm : 3 ≤ m) (hA : #(A ^ 3) ≤ K * #A) (hAsymm : A⁻¹ = A) : #(A ^ m) ≤ K ^ (m - 2) * #A`, with `K : ℝ` and `m : ℕ`. The additive form is `Finset.small_nsmul_of_small_tripling`, with `3 • A`, `m • A` and `-A = A`. Mathlib proves it from `Finset.small_alternating_pow_of_small_tripling`, which needs no symmetry and bounds each product of $m$ factors $A$ or $A^{-1}$ by $K^{3(m-2)}|A|$.

<?decl Finset.small_pow_of_small_tripling?>
:::

*Proof.* If $A$ is empty, then $A^m$ is empty for $m \ge 1$, and both sides are $0$. Let $A$ be non-empty. The proof is by induction on $m$. For $m = 3$, the claim is the hypothesis $|A^3| \le K^1|A|$.

Let $m \ge 3$ and suppose that $|A^m| \le K^{m-2}|A|$. Apply the lemma with the three sets $A^2$, $A$ and $A^{m-1}$ in the places of $A$, $B$ and $C$:
$$|A|\,|(A^2)^{-1} A^{m-1}| \le |A \cdot A^2|\,|A \cdot A^{m-1}| = |A^3|\,|A^m|.$$
Since $A$ is symmetric, $(A^2)^{-1} = A^{-1}A^{-1} = A^2$, so $(A^2)^{-1}A^{m-1} = A^{m+1}$. The two factors on the right are non-negative and bounded by $K|A|$ and by $K^{m-2}|A|$. Thus
$$|A|\,|A^{m+1}| \le K|A| \cdot K^{m-2}|A| = |A| \cdot K^{m-1}|A|.$$
Divide by $|A| > 0$. This gives $|A^{m+1}| \le K^{(m+1)-2}|A|$, and the induction is complete. $\square$

The idea of the proof is that the triangle inequality trades one long product for two short ones. The symmetry of $A$ makes the inverse in the lemma harmless. Without symmetry, the product $(A^2)^{-1}A^{m-1}$ is not a power of $A$, and the induction must follow all products of $A$ and $A^{-1}$. Mathlib does this in `Finset.small_alternating_pow_of_small_tripling`, and it first bounds the products of three factors, such as $|A A^{-1} A| \le K^3|A|$, by the lemma.

### Examples

**Example (Covering an interval).** Let $k, n \ge 1$ in $\mathbb{Z}$, let $A = \{0, 1, \dots, kn - 1\}$ and let $B = \{0, 1, \dots, n - 1\}$. Then $A + B = \{0, \dots, kn + n - 2\}$ has $kn + n - 1$ elements, so $|A + B| \le (k + 1)|B|$. The lemma with $K = k + 1$ gives a set $F \subseteq A$ with at most $k + 1$ elements and $A \subseteq F + (B - B)$. Here an explicit choice is $F = \{0, n, 2n, \dots, (k - 1)n\}$ with $k$ elements. Indeed $B - B = \{-(n - 1), \dots, n - 1\}$, and each $a \in A$ is $a = jn + r$ with $0 \le j < k$ and $0 \le r < n$, so $a \in jn + (B - B)$. The disjoint translates $jn + B$ in this choice are the ones that the proof of Section 2 can find.

**Example (A symmetric interval).** Let $n \ge 1$ and $A = \{-n, \dots, n\}$ in $\mathbb{Z}$. Then $-A = A$, $|A| = 2n + 1$ and $mA = \{-mn, \dots, mn\}$ has $2mn + 1$ elements. The tripling constant is $K = (6n + 1)/(2n + 1) < 3$. The theorem gives $|mA| \le K^{m-2}(2n + 1)$. Check for $m = 4$: $K^2(2n + 1) = (6n + 1)^2/(2n + 1)$, and $(6n + 1)^2 = 36n^2 + 12n + 1 \ge (8n + 1)(2n + 1) = 16n^2 + 10n + 1$. So $|4A| = 8n + 1$ satisfies the bound. In an abelian group the theorem is weaker than the Plünnecke-Ruzsa inequality, but this example shows the order of the bound.

**Counterexample (Small doubling and large tripling).** Let $n \ge 3$, let $G = S_n$ be the symmetric group on $\{1, \dots, n\}$, let $H$ be the stabiliser of $n$, a subgroup with $(n - 1)!$ elements, and let $x = (1\ n)$. Let $A = H \cup \{x\}$. Then $A$ is symmetric, since $H$ is a subgroup and $x^{-1} = x$, and $|A| = (n - 1)! + 1$.

The doubling is small: $A^2 = H H \cup H x \cup x H \cup \{x^2\} = H \cup Hx \cup xH$, since $x^2 = 1 \in H$. Thus $|A^2| \le 3(n - 1)! < 3|A|$.

The tripling is large. The set $A^3$ contains $HxH$. Let $\sigma \in S_n$ with $\sigma \notin H$, so $j = \sigma(n) \ne n$. Choose $h_1 \in H$ with $h_1(1) = j$; this is possible because $H$ acts transitively on $\{1, \dots, n - 1\}$. Let $h_2 = x h_1^{-1} \sigma$. Then $h_2(n) = x(h_1^{-1}(j)) = x(1) = n$, so $h_2 \in H$, and $\sigma = h_1 x h_2$. Thus $HxH$ contains each permutation outside $H$, and
$$|A^3| \ge n! - (n - 1)! = (n - 1)(n - 1)!.$$
So $|A^3|/|A|$ is at least $(n - 1)(n - 1)!/((n - 1)! + 1)$, which is close to $n - 1$. The doubling constant stays below $3$ for all $n$, but the tripling constant has no bound. This shows that the theorem needs the hypothesis on $A^3$ and not only on $A^2$ when $G$ is not abelian.

### The library around it

The module `Mathlib.Combinatorics.Additive.RuzsaCovering` has the two forms of the covering lemma. The forms for finsets are `Finset.ruzsa_covering_mul` and `Finset.ruzsa_covering_add`, and Section 2 proves them. The forms for sets are `Set.ruzsa_covering_mul` and `Set.ruzsa_covering_add`. They use `Nat.card` and return the finiteness of $F$ as a separate conclusion, because a `Set` has no number of elements by itself. The passage from a finite set to a finset is `Set.Finite.toFinset`, and `Nat.card_eq_card_toFinset` relates the two cardinalities. The lemma `Set.Finite.toFinset_add` computes the finset of a sum.

The module `Mathlib.Combinatorics.Additive.SmallTripling` has the two theorems on small tripling. The theorem `Finset.small_alternating_pow_of_small_tripling` takes a function `ε : Fin m → ℤ` with each value $\pm 1$, and it bounds the product of the sets `A ^ ε i` by `K ^ (3 * (m - 2)) * #A`. Its additive form is `Finset.small_alternating_nsmul_of_small_tripling`. The symmetric forms `Finset.small_pow_of_small_tripling` and `Finset.small_nsmul_of_small_tripling` have the better base $K$.

These theorems feed the theory of approximate subgroups of Section 4. A finset with $1 \in A$, $A^{-1} = A$ and small tripling generates an approximate subgroup, by `IsApproximateSubgroup.of_small_tripling`. In an abelian group, the Plünnecke-Ruzsa inequality `Finset.pluennecke_ruzsa_inequality_pow_mul` gives small powers from small doubling, and no symmetry is needed.

### Exercises

1. (A) Let $A = B = \{0, 2, 4, \dots, 2n - 2\}$ in $\mathbb{Z}$. Compute $|A + B|$, and find a set $F$ with $|F| \le 2$ and $A \subseteq F + (B - B)$. Then find such a set with one element.
2. (A) Let $H$ be a finite subgroup of a group $G$ and $A = H$. Show that $|A^m| = |A|$ for all $m \ge 1$, and that the theorem on small tripling holds with $K = 1$.
3. (B) Let $A, B$ be finite non-empty sets in a group with $|AB| \le K|B|$. Show that there is $F \subseteq A$ with $|F| \le K$ and $A \subseteq F B B^{-1}$, by the maximal argument with the left translates $fB$.
4. (B) Show that the covering lemma for sets fails without the hypothesis that $B$ is finite. Hint: take $B$ infinite in $\mathbb{Z}$, so that `Nat.card B` is $0$.
5. (A) Let $A$ be a finite symmetric non-empty set. Use the lemma with the sets $A$, $A$ and $A$ to show $|A^2| \le |A^2|^2/|A|$, and explain why this bound says nothing new. Then show that $|A^3| \le K|A|$ gives $K \ge 1$.
6. (B) In the counterexample, compute $|A^2|$ exactly for $n = 3$, and show that $A^3 = S_3$.
7. (C) Let $A$ be a finite set in a group, not necessarily symmetric, with $|A^3| \le K|A|$. Show that $|A^{-1} A A| \le K^2|A|$. Hint: apply the lemma with $A$, $A$ and $A^2$.

### Notes and history

The covering lemma carries the name of Ruzsa, and the textbook of Tao and Vu, *Additive Combinatorics*, gives it with the Ruzsa triangle inequality. The fact that small tripling controls all powers in a non-abelian group is also in that book, and it is a basic tool of the theory of approximate groups. The counterexample with the stabiliser of a point is the standard example that small doubling is not enough in a non-abelian group.

### Reference

<?reference?>
