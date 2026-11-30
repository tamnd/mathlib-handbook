---
title: The lemma of Blichfeldt and the theorem of Minkowski
kind: theory
modules:
  - Mathlib.MeasureTheory.Group.GeometryOfNumbers
  - Mathlib.MeasureTheory.Group.FundamentalDomain
explains:
  E3: [MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure, MeasureTheory.IsFundamentalDomain, MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd]
  E2: [MeasureTheory.fundamentalInterior, MeasureTheory.fundamentalFrontier]
  E1: auto
lower:
  MeasureTheory.fundamentalInterior: "an auxiliary set that turns a fundamental domain up to null sets into one with disjoint translates"
  MeasureTheory.fundamentalFrontier: "the null part that fundamentalInterior removes, used only in the proofs on fundamental domains"
families: []
requires: [V13, V18.C02, V18.C03, V18.C04, V18.C05]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The lemma of Blichfeldt and the theorem of Minkowski

### Overview

Take the integer lattice $\mathbb{Z}^2$ in the plane and a disc centred at $0$. If the disc is small, it contains no lattice point other than $0$. The theorem of Minkowski gives a size that forces a second lattice point: a convex set that is symmetric about $0$ and has area larger than $4$ contains a point of $\mathbb{Z}^2 \setminus \{0\}$. The bound $4$ comes from the area $1$ of the unit square, multiplied by $2^2$. In dimension $n$ the factor is $2^n$, and the unit square becomes a fundamental domain of the lattice.

The proof has two steps. The first step is a counting argument with measures, the lemma of Blichfeldt: a set of measure larger than a fundamental domain cannot have pairwise disjoint translates by the lattice. The second step applies this lemma to the half set $\frac{1}{2} s$ and uses symmetry and convexity to move a difference of two points back into $s$. Section 2 of this chapter describes the Mathlib API for fundamental domains. This section proves the two results in full and gives the classical application to sums of two squares.

### Definitions

The section works with a finite dimensional real vector space $E$ of dimension $n$, a Haar measure $\mu$ on $E$ (Chapter 3, Section 2) and a countable subgroup $L$ of $E$. The group $L$ acts on $E$ by translation, $\ell + x$, and $\mu$ is invariant under each translation.

**Definition (Fundamental domain).** A null measurable set $F \subseteq E$ is a *fundamental domain* of $L$ for $\mu$ if two conditions hold. First, for almost every $x \in E$ there is $\ell \in L$ with $\ell + x \in F$. Second, for $\ell \ne \ell'$ in $L$ the sets $\ell + F$ and $\ell' + F$ are almost disjoint: $\mu((\ell + F) \cap (\ell' + F)) = 0$.

A fundamental domain is one copy of the quotient $E / L$ inside $E$. The half open square $[0, 1)^2$ is a fundamental domain of $\mathbb{Z}^2$, and so is the closed square $[0, 1]^2$, since the boundary is a null set. Two fundamental domains of $L$ have the same measure (Section 2 of this chapter). For a basis $b_1, \dots, b_n$ of $E$ and the lattice $L = \mathbb{Z} b_1 + \dots + \mathbb{Z} b_n$, the half open parallelepiped $\{\sum_i t_i b_i : 0 \le t_i < 1\}$ is a fundamental domain. In $\mathbb{R}^n$ with Lebesgue measure its measure is $|\det(b_1, \dots, b_n)|$ (Chapter 3, Section 2).

::: mathlib
`MeasureTheory.IsFundamentalDomain` · `Mathlib.MeasureTheory.Group.FundamentalDomain`

The structure `IsFundamentalDomain G s μ` is the definition for a group `G` that acts on the left by `g • x`. It has three fields: `s` is null measurable, almost every `x` has some `g • x ∈ s`, and the sets `g • s` are pairwise almost disjoint. The form for an additive group, such as a lattice, is `MeasureTheory.IsAddFundamentalDomain`, with `g +ᵥ x`. The measure has the default value `volume`.

<?decl MeasureTheory.IsFundamentalDomain?>
:::

A fundamental domain has a part that is a fundamental domain with disjoint translates. For a set $F$, the *fundamental interior* is the set of the points of $F$ that are in no other translate $\ell + F$ with $\ell \ne 0$, and the *fundamental frontier* is the set of the other points of $F$.

**Proposition (Interior and frontier).** Let $F$ be a fundamental domain of $L$ for $\mu$. Then the fundamental frontier of $F$ is a null set. The fundamental interior $F^\circ$ is a fundamental domain, and its translates $\ell + F^\circ$ for $\ell \in L$ are pairwise disjoint.

*Proof.* The frontier is the union over $\ell \ne 0$ of the sets $F \cap (\ell + F)$. Each of them is null by the second condition of the definition, and $L$ is countable, so the union is null. So $F^\circ$ differs from $F$ by a null set, and each translate $\ell + F^\circ$ differs from $\ell + F$ by a null set, since $\mu$ is invariant under translation. So $F^\circ$ is null measurable, almost every point has a translate in it, and its translates are almost disjoint, because the translates of $F$ are. Let $x \in (\ell + F^\circ) \cap (\ell' + F^\circ)$ with $\ell \ne \ell'$. Then $y = x - \ell'$ is in $F^\circ$, and $y = (\ell - \ell') + (x - \ell)$ is in the translate $(\ell - \ell') + F$ with $\ell - \ell' \ne 0$. So $y$ is in the frontier, which contradicts $y \in F^\circ$. $\square$

The interior of the half open square $[0, 1)^2$ for $\mathbb{Z}^2$ is the square itself. For the closed square $[0, 1]^2$, the frontier is the boundary of the square, a null set, and the interior is the open square $(0, 1)^2$.

### Theorems and proofs

The first lemma cuts a set along the translates of a fundamental domain. It is the measure form of the decomposition of an integral in Section 2 of this chapter.

**Lemma (Cutting a set along a fundamental domain).** Let $F$ be a fundamental domain of $L$ for $\mu$, and let $t \subseteq E$ be null measurable. Then
$$\mu(t) = \sum_{\ell \in L} \mu((\ell + t) \cap F).$$

*Proof.* For $\ell \in L$ put $A_\ell = t \cap (-\ell + F)$. Each $A_\ell$ is null measurable, as an intersection of null measurable sets. A point $x$ lies in $A_\ell$ if and only if $x \in t$ and $\ell + x \in F$. By the first condition of the definition, almost every $x \in t$ lies in some $A_\ell$. So $\bigcup_\ell A_\ell$ differs from $t$ by a null set. For $\ell \ne \ell'$, the set $A_\ell \cap A_{\ell'}$ lies in $(-\ell + F) \cap (-\ell' + F)$, which is null by the second condition. So the sets $A_\ell$ are pairwise almost disjoint. The group $L$ is countable, and countable additivity for almost disjoint null measurable sets (Chapter 2, Section 3) gives
$$\mu(t) = \mu\Big(\bigcup_{\ell} A_\ell\Big) = \sum_{\ell \in L} \mu(A_\ell).$$
Translation by $\ell$ maps $A_\ell$ onto $(\ell + t) \cap F$, and $\mu$ is invariant under translation. So $\mu(A_\ell) = \mu((\ell + t) \cap F)$ for each $\ell$. $\square$

::: mathlib
`MeasureTheory.IsAddFundamentalDomain.measure_eq_tsum` · `Mathlib.MeasureTheory.Group.FundamentalDomain`

Mathlib proves the formula for every set `t`, with the measure as an outer measure, and writes the sum as a `tsum` over the group. The hypotheses `[Countable G]` and `[VAddInvariantMeasure G α μ]` are the countability of the group and the invariance of the measure.

<?decl MeasureTheory.IsAddFundamentalDomain.measure_eq_tsum?>
:::

**Lemma (Blichfeldt).** Let $F$ be a fundamental domain of $L$ for $\mu$, and let $t \subseteq E$ be null measurable with $\mu(F) < \mu(t)$. Then there are $\ell \ne \ell'$ in $L$ such that $\ell + t$ and $\ell' + t$ meet. Equivalently, there are $a, b \in t$ with $a - b \in L \setminus \{0\}$.

*Proof.* Suppose that the translates $\ell + t$, $\ell \in L$, are pairwise disjoint. Then the sets $(\ell + t) \cap F$ are pairwise disjoint null measurable subsets of $F$. By countable additivity,
$$\sum_{\ell \in L} \mu((\ell + t) \cap F) = \mu\Big(\bigcup_{\ell} (\ell + t) \cap F\Big) \le \mu(F).$$
The left side is $\mu(t)$ by the previous lemma. So $\mu(t) \le \mu(F)$, which contradicts the hypothesis. Hence two translates $\ell + t$ and $\ell' + t$ with $\ell \ne \ell'$ meet. A common point is $\ell + a = \ell' + b$ with $a, b \in t$. Then $a - b = \ell' - \ell$ is in $L$ and is not $0$. $\square$

::: mathlib
`MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd` · `Mathlib.MeasureTheory.Group.GeometryOfNumbers`

This is the first form of the lemma. Mathlib states it for any countable additive group `L` that acts on `E` and preserves the measure, so the action need not be a translation. The second form, with two points of `t`, is `MeasureTheory.IsAddFundamentalDomain.exists_ne_zero_vadd_eq`.

<?decl MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd?>
<?decl MeasureTheory.IsAddFundamentalDomain.exists_ne_zero_vadd_eq?>
:::

The theorem of Minkowski needs one fact on Haar measure: a dilation by $r$ multiplies the measure by $|r|^n$. This is Theorem `MeasureTheory.Measure.addHaar_smul` of Chapter 3, Section 2. The theorem also needs that the half set $\frac{1}{2} s$ is measurable when $s$ is, which holds because $x \mapsto 2x$ is a homeomorphism of $E$.

**Theorem (Minkowski).** Let $E$ have dimension $n$, let $\mu$ be a Haar measure on $E$, let $L$ be a countable subgroup of $E$ with a fundamental domain $F$, and let $s \subseteq E$ be a measurable convex set with $-s = s$. If
$$2^n \mu(F) < \mu(s),$$
then $s$ contains a point of $L$ other than $0$.

*Proof.* Put $t = \frac{1}{2} s = \{\frac{1}{2} x : x \in s\}$. The set $t$ is measurable. By the scaling of Haar measure,
$$\mu(t) = \Big(\frac{1}{2}\Big)^n \mu(s) > \Big(\frac{1}{2}\Big)^n 2^n \mu(F) = \mu(F).$$
The lemma of Blichfeldt gives $a, b \in t$ with $\ell = a - b \in L$ and $\ell \ne 0$. Write $a = \frac{1}{2} p$ and $b = \frac{1}{2} q$ with $p, q \in s$. The set $s$ is symmetric, so $-q \in s$. The set $s$ is convex, so the midpoint of $p$ and $-q$ is in $s$:
$$\ell = \frac{1}{2} p - \frac{1}{2} q = \frac{1}{2} p + \frac{1}{2} (-q) \in s.$$
So $\ell$ is a point of $L \setminus \{0\}$ in $s$. $\square$

The proof uses each hypothesis once. The measure bound feeds the lemma of Blichfeldt. Symmetry turns $q$ into $-q$. Convexity puts the midpoint into $s$. The counterexamples below show that the theorem fails without symmetry or without convexity.

::: mathlib
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure` · `Mathlib.MeasureTheory.Group.GeometryOfNumbers`

The lattice is an `AddSubgroup E` with `[Countable L]`, and the measure has `[μ.IsAddHaarMeasure]`. The bound is written `μ F * 2 ^ finrank ℝ E < μ s`, and the result is `∃ x : L, x ≠ 0 ∧ ↑x ∈ s`. Mathlib does not ask that `s` be measurable: a convex set is null measurable for a Haar measure, by `Convex.nullMeasurableSet`, and the proof uses this fact for $\frac{1}{2} s$.

<?decl MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure?>
:::

For a compact set the strict inequality can be relaxed to an equality. The proof is a limit argument and needs a discrete lattice.

**Corollary (Compact form).** Let $E \ne 0$, let $L$ be a countable subgroup of $E$ that is discrete, with a fundamental domain $F$, and let $s$ be a compact convex set with $-s = s$ and $2^n \mu(F) \le \mu(s)$. Then $s$ contains a point of $L$ other than $0$.

*Proof.* First, $\mu(F) > 0$. Indeed the translates $\ell + F$ cover almost all of $E$, so $\mu(E) \le \sum_\ell \mu(\ell + F) = \sum_\ell \mu(F)$, and $\mu(E) > 0$ for a Haar measure on $E \ne 0$. So $\mu(s) > 0$, and $\mu(s) < \infty$ since $s$ is compact. For $k \ge 1$ let $s_k = (1 + \frac{1}{k}) s$. It is compact, convex and symmetric, and
$$\mu(s_k) = \Big(1 + \frac{1}{k}\Big)^n \mu(s) > \mu(s) \ge 2^n \mu(F).$$
The theorem gives $\ell_k \in L \setminus \{0\}$ in $s_k \subseteq 2 s$. The set $L \cap 2 s$ is finite, since $L$ is discrete and closed and $2 s$ is compact. So one point $\ell \ne 0$ is equal to $\ell_k$ for infinitely many $k$. For these $k$ the point $\frac{k}{k + 1} \ell$ lies in $s$. These points tend to $\ell$, and $s$ is closed, so $\ell \in s$. $\square$

::: mathlib
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure` · `Mathlib.MeasureTheory.Group.GeometryOfNumbers`

It adds `[Nontrivial E]`, `[DiscreteTopology L]` and `IsCompact s` to the hypotheses of the strict form.

<?decl MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure?>
:::

### Examples

**Example (Fundamental domains of $\mathbb{Z}$ in $\mathbb{R}$).** Let $L = \mathbb{Z}$ act on $\mathbb{R}$ by translation, with Lebesgue measure. The interval $[a, a + 1)$ is a fundamental domain for each $a$: each $x$ has exactly one integer $k$ with $x + k \in [a, a + 1)$. The set $[0, \frac12) \cup [\frac32, 2)$ is also one, since its translates by $0$ and $-1$ fill $[0, 1)$. The interval $[0, 2)$ is not a fundamental domain: it meets its translate by $1$ in $[1, 2)$, which is not null. The interval $[0, \frac12)$ is not one either: no translate of $\frac34$ lies in it. All fundamental domains of $\mathbb{Z}$ have measure $1$.

**Example (The lemma of Blichfeldt on the line).** Let $t = [0, \frac32)$ and $L = \mathbb{Z}$, with $F = [0, 1)$. Then $\lambda(t) = \frac32 > 1 = \lambda(F)$, and the lemma gives two points of $t$ whose difference is a nonzero integer, for example $\frac14$ and $\frac54$. For $t = [0, 1)$ the translates $k + t$ are disjoint, so the strict inequality is necessary.

**Example (A disc and the square lattice).** Let $L = \mathbb{Z}^2$ in $\mathbb{R}^2$ with Lebesgue measure. The square $F = [0, 1)^2$ is a fundamental domain with $\mu(F) = 1$, so the bound is $2^2 \mu(F) = 4$. The open disc of radius $r$ has area $\pi r^2$. It is larger than $4$ when $r > 2 / \sqrt{\pi}$, a number close to $1.128$. So every such disc contains a nonzero lattice point. The conclusion is weak here: the point $(1, 0)$ already lies in the disc of radius $1.01$. The theorem is useful for lattices whose short vectors are hard to see, as in the next example.

**Example (Sums of two squares).** Let $p$ be a prime such that $4$ divides $p - 1$. Elementary number theory gives an integer $u$ such that $p$ divides $u^2 + 1$. This is a well known fact outside measure theory: the group $(\mathbb{Z} / p \mathbb{Z})^\times$ is cyclic of order divisible by $4$. Let
$$L = \{(a, b) \in \mathbb{Z}^2 : p \text{ divides } b - u a\}.$$
It is the lattice with basis $(1, u)$ and $(0, p)$. The parallelogram spanned by these vectors is a fundamental domain of area $|\det| = p$. The open disc $s = \{x^2 + y^2 < 2p\}$ is convex and symmetric, with area $2 \pi p > 4 p = 2^2 \mu(F)$. The theorem gives $(a, b) \in L$, $(a, b) \ne 0$, with $0 < a^2 + b^2 < 2p$. Write $b = u a + p k$. Then $a^2 + b^2 = a^2 (1 + u^2) + p (2 u a k + p k^2)$, and $p$ divides $a^2 + b^2$. The only multiple of $p$ strictly between $0$ and $2p$ is $p$. So $p = a^2 + b^2$. For $p = 13$ one can take $u = 5$, and $13 = 2^2 + 3^2$ with $(a, b) = (2, -3)$: indeed $-3 - 5 \cdot 2 = -13$.

**Example (The bound is sharp).** The open square $s = (-1, 1)^2$ is convex and symmetric with area exactly $4 = 2^2 \mu([0, 1)^2)$. It contains no point of $\mathbb{Z}^2$ other than $0$, since each nonzero integer point has a coordinate of absolute value at least $1$. So the strict inequality cannot be replaced by an equality for open sets. The closed square $[-1, 1]^2$ is compact and contains $(1, 0)$, as the compact form says.

**Counterexample (Symmetry is needed).** Let $s = (-R, R) \times (0, 1)$ for a large $R$. It is convex and has area $2R$, which is larger than $4$ for $R > 2$. It contains no integer point, since the second coordinate of a point of $s$ lies strictly between $0$ and $1$. The set is not symmetric: its image under $x \mapsto -x$ lies in the lower half plane.

**Counterexample (Convexity is needed).** Let $s = \{(x, y) : |x| < R, \ 0 < |y| < 1\}$. It is symmetric and has area $4R$. A nonzero integer point $(a, b)$ has $b = 0$ or $|b| \ge 1$, and both cases put it outside $s$. The set $s$ is the union of two strips and is not convex: the midpoint of $(0, \frac{1}{2})$ and $(0, -\frac{1}{2})$ is $0 \notin s$.

### The library around it

The file `Mathlib.MeasureTheory.Group.GeometryOfNumbers` has the two forms of the theorem of Minkowski and the lemma of Blichfeldt for lattices. The general lemmas on fundamental domains are in `Mathlib.MeasureTheory.Group.FundamentalDomain`, and Section 2 of this chapter lists them. The multiplicative and additive versions of each lemma come in pairs: `MeasureTheory.IsFundamentalDomain.exists_ne_one_smul_eq` is the multiplicative twin of `MeasureTheory.IsAddFundamentalDomain.exists_ne_zero_vadd_eq`.

The fundamental interior and frontier of the proposition on interior and frontier have these names:

- `MeasureTheory.fundamentalInterior`: for a group `G` that acts on `α` and a set `s`, the set of the points of `s` that are in no `g • s` with `g ≠ 1`.
- `MeasureTheory.fundamentalFrontier`: the set of the points of `s` that are in some `g • s` with `g ≠ 1`.

The proposition is `MeasureTheory.IsFundamentalDomain.measure_fundamentalFrontier`, `MeasureTheory.IsFundamentalDomain.fundamentalInterior` and `MeasureTheory.pairwise_disjoint_fundamentalInterior`.

Concrete lattices come from bases. For a basis `b` of `E`, the set `ZSpan.fundamentalDomain b` is the half open parallelepiped of the basis, and `ZSpan.isAddFundamentalDomain` proves that it is a fundamental domain of the span of `b` over $\mathbb{Z}$. In $\mathbb{R}^n$, `ZSpan.volume_fundamentalDomain` computes its volume as the absolute value of a determinant. The real number `ZLattice.covolume L μ` is the measure of any fundamental domain of a discrete lattice, by `ZLattice.covolume_eq_measure_fundamentalDomain`.

Common errors of a learner:

- Using a multiplicative name for a lattice. A lattice acts by addition, so the predicate is `MeasureTheory.IsAddFundamentalDomain`.
- Forgetting the factor $2^n$. The theorem compares $\mu(s)$ with $2^n \mu(F)$, not with $\mu(F)$. The lemma of Blichfeldt compares with $\mu(F)$.
- Expecting the theorem to give a point on the boundary of an open set. For equality in the bound, the compact form needs a compact set and a discrete lattice.

### Exercises

1. (A) Let $s = [-a, a] \times [-b, b]$ in $\mathbb{R}^2$ with $a b \ge 1$. Use the compact form to show that $s$ contains a nonzero integer point, and check the result by hand.
2. (A) Show that the strip $(-R, R) \times (0, 1)$ of the counterexample contains two points whose difference is a nonzero integer vector, as the lemma of Blichfeldt says for $R > \frac{1}{2}$.
3. (B) Let $\alpha$ be a real number and $N \ge 1$ an integer. Apply the theorem of Minkowski to the lattice $\{(q, q \alpha - p) : p, q \in \mathbb{Z}\}$ and the box $(-N - 1, N + 1) \times (-\frac{1}{N}, \frac{1}{N})$ to find integers $p, q$ with $1 \le q \le N$ and $|q \alpha - p| < \frac{1}{N}$. Hint: the lattice has covolume $1$.
4. (B) Let $t \subseteq \mathbb{R}$ be measurable with $\lambda(t) > k$ for an integer $k \ge 1$. Show that there is $x \in \mathbb{R}$ such that $x + \mathbb{Z}$ meets $t$ in at least $k + 1$ points. Hint: the function $\sum_{n} \mathbf{1}_{t}(x + n)$ on $[0, 1)$.
5. (B) Let $L \subseteq \mathbb{R}^n$ be a discrete lattice with a fundamental domain of measure $d > 0$. Show that there is $\ell \in L \setminus \{0\}$ with $|\ell_i| \le d^{1/n}$ for each coordinate $i$. Hint: the compact form and a cube.
6. (C) Prove that each prime $p$ is a sum of four squares. Hint: find integers $u, v$ such that $p$ divides $u^2 + v^2 + 1$, use the lattice of the $(a, b, c, d) \in \mathbb{Z}^4$ such that $p$ divides $c - u a - v b$ and $d - u b + v a$, of covolume $p^2$, and the open ball of radius $\sqrt{2p}$, of volume $2 \pi^2 p^2$.
7. (A) Show that the closed square $[0, 1]^2$ is a fundamental domain of $\mathbb{Z}^2$ in $\mathbb{R}^2$, and find its fundamental interior and frontier.

### Notes and history

The lemma is named after Blichfeldt, and the theorem after Minkowski, who founded the geometry of numbers with results of this kind. The proof through the half set is the standard proof of the textbooks. The application to sums of two squares and four squares is classical, and algebraic number theory uses the same method to prove that the class group of a number field is finite.

### Reference

<?reference?>
