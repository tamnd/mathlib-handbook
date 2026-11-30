---
title: The extension theorem of Kolmogorov
kind: theory
modules:
  - Mathlib.MeasureTheory.Constructions.Cylinders
  - Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
  - Mathlib.MeasureTheory.Constructions.KolmogorovExtension
explains:
  E3: [MeasureTheory.projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular, MeasureTheory.isProjectiveLimit_projectiveLimit]
  E2: [MeasureTheory.measurableCylinders, MeasureTheory.generateFrom_squareCylinders, MeasureTheory.mem_measurableCylinders_of_mem_closedCompactCylinders]
  E1: auto
lower:
  MeasureTheory.measurableCylinders: "the family of sets on which the content of a projective family is defined, a tool of the proof of the theorem of Kolmogorov"
  MeasureTheory.generateFrom_squareCylinders: "a comparison of generators of the product sigma-algebra with a two line proof"
  MeasureTheory.mem_measurableCylinders_of_mem_closedCompactCylinders: "a measurability step of the proof of the theorem of Kolmogorov"
families: []
requires: [V13, V18.C01, V18.C02, V18.C03, V18.C04]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The extension theorem of Kolmogorov

### Overview

A sequence of random variables is a point of an infinite product $\prod_{i \in \iota} \alpha_i$. Usually only the finite-dimensional laws are known: for each finite set $J$ of indices, a measure $P_J$ on $\prod_{j \in J} \alpha_j$. The theorem of Kolmogorov says that one measure on the infinite product has exactly these laws, if the family is consistent and each $\alpha_i$ is a Polish space. Section 3 describes the Mathlib API for this theorem. This section proves it.

The proof has three steps. First, the measurable cylinders form a ring of sets that generates the product σ-algebra, and a consistent family defines a finitely additive content on this ring. Second, the content is σ-additive. Here topology enters: each $P_J$ is inner regular for compact sets, and the cylinders with a compact base form a compact system. Third, the extension theorem of Chapter 2, Section 7 turns the content into a measure.

### Definitions

Fix an index type $\iota$ and measurable spaces $\alpha_i$ for $i \in \iota$. For a finite set $J \subseteq \iota$, let $\alpha_J = \prod_{j \in J} \alpha_j$ with the product σ-algebra, and let $\pi_J : \prod_i \alpha_i \to \alpha_J$ be the restriction $x \mapsto (x_j)_{j \in J}$. For finite sets $J \subseteq I$, let $\pi_{IJ} : \alpha_I \to \alpha_J$ be the restriction from $I$ to $J$. Then $\pi_J = \pi_{IJ} \circ \pi_I$.

**Definition (Measurable cylinder).** A cylinder is a set $\pi_J^{-1}(S)$ with $J$ finite and $S \subseteq \alpha_J$. The set $J$ is a base and $S$ is a base set. The cylinder is measurable if $S$ is measurable. Let $\mathcal{C}$ be the family of the measurable cylinders.

A cylinder only restricts the coordinates in $J$. Since $\pi_J^{-1}(S) = \pi_I^{-1}(\pi_{IJ}^{-1}(S))$ for $J \subseteq I$, a cylinder has many bases, and two cylinders always have the common base $I = J \cup K$. On a common base, unions, intersections and differences of cylinders are cylinders over the unions, intersections and differences of the base sets. So $\mathcal{C}$ is a ring of sets, and it contains the whole product.

**Definition (Square cylinder).** A square cylinder is a set $\{x : x_j \in A_j \text{ for } j \in J\}$ with $J$ finite and each $A_j \subseteq \alpha_j$. It is the cylinder over $J$ with the base set $\prod_{j \in J} A_j$.

**Definition (Projective family and projective limit).** A family of finite measures $P_J$ on $\alpha_J$, one for each finite $J$, is projective if $P_J$ is the image of $P_I$ under $\pi_{IJ}$ whenever $J \subseteq I$. A measure $\mu$ on $\prod_i \alpha_i$ is a projective limit of the family if the image of $\mu$ under $\pi_J$ is $P_J$ for each finite $J$.

**Definition (The content of a projective family).** Let $P$ be projective. For a measurable cylinder $A = \pi_J^{-1}(S)$, put $m(A) = P_J(S)$.

The value does not depend on the base. Let $\pi_J^{-1}(S) = \pi_K^{-1}(T)$ and $I = J \cup K$. If the product is empty, both sides are $0$. Otherwise $\pi_I$ is onto, so $\pi_{IJ}^{-1}(S) = \pi_{IK}^{-1}(T)$, and
$$P_J(S) = P_I(\pi_{IJ}^{-1}(S)) = P_I(\pi_{IK}^{-1}(T)) = P_K(T).$$
Two disjoint cylinders have disjoint base sets on a common base, so $m$ is finitely additive: it is a content on the ring $\mathcal{C}$ in the sense of Chapter 2, Section 6. Its values are finite.

A family of sets is a compact system if each sequence of its members with empty intersection has a finite part with empty intersection (Chapter 2, Section 6). A finite measure $P$ on a topological space is inner regular for closed compact sets if for each measurable $A$ and each $\varepsilon > 0$ there is a closed compact $K \subseteq A$ with $P(A \setminus K) < \varepsilon$.

::: mathlib
`MeasureTheory.measurableCylinders` · `Mathlib.MeasureTheory.Constructions.Cylinders`

The family $\mathcal{C}$ is `measurableCylinders α`, the set of the sets `cylinder s S` with `MeasurableSet S`. Square cylinders are `squareCylinders C` for a family `C i` of allowed sides. The content is `projectiveFamilyContent hP`, an `AddContent` on `measurableCylinders α`, and the ring property is `isSetRing_measurableCylinders`.

<?decl MeasureTheory.measurableCylinders?>
:::

### Theorems and proofs

**Proposition 1 (Square cylinders generate).** The square cylinders with measurable sides generate the product σ-algebra.

*Proof.* The product σ-algebra is generated by the sets $\{x : x_j \in A\}$ with $A \subseteq \alpha_j$ measurable. Each such set is a square cylinder with $J = \{j\}$. Conversely, a square cylinder is the finite intersection of the sets $\{x : x_j \in A_j\}$ for $j \in J$, so it is measurable. $\square$

Section 3 proves the same for the measurable cylinders.

**Proposition 2 (Closed compact cylinders are measurable).** Let each $\alpha_i$ be a second countable space in which open sets are measurable. Then a cylinder with a closed base set is a measurable cylinder.

*Proof.* Let the cylinder be $\pi_J^{-1}(S)$ with $S \subseteq \alpha_J$ closed. Choose a countable basis of each $\alpha_j$ for $j \in J$. The open boxes $\prod_{j \in J} U_j$ with $U_j$ in these bases form a countable basis of $\alpha_J$, and each box is in the product σ-algebra. Each open subset of $\alpha_J$ is a union of boxes of this basis, so a countable union, and it is measurable. So the complement of $S$ is measurable, and $S$ is measurable. $\square$

::: mathlib
`MeasureTheory.generateFrom_squareCylinders` · `Mathlib.MeasureTheory.Constructions.Cylinders`

Proposition 1 is `generateFrom_squareCylinders`. It states the equality `generateFrom (squareCylinders fun i ↦ {s | MeasurableSet s}) = MeasurableSpace.pi`. Proposition 2 is `mem_measurableCylinders_of_mem_closedCompactCylinders`, for the members of `closedCompactCylinders X`, with `SecondCountableTopology` and `OpensMeasurableSpace` on each factor.

<?decl MeasureTheory.generateFrom_squareCylinders?>
<?decl MeasureTheory.mem_measurableCylinders_of_mem_closedCompactCylinders?>
:::

**Lemma 3 (Compact systems give σ-additivity).** Let $m$ be a content with finite values on a ring $\mathcal{R}$, and let $\mathcal{K} \subseteq \mathcal{R}$ be a compact system. Assume that for each $A \in \mathcal{R}$ and $\varepsilon > 0$ there is $K \in \mathcal{K}$ with $K \subseteq A$ and $m(A \setminus K) \le \varepsilon$. Then $m(\bigcup_n A_n) = \sum_n m(A_n)$ for each disjoint sequence $(A_n)$ in $\mathcal{R}$ whose union is in $\mathcal{R}$.

*Proof.* First let $B_1 \supseteq B_2 \supseteq \dots$ be in $\mathcal{R}$ with empty intersection. The claim is $m(B_n) \to 0$. Let $\varepsilon > 0$ and choose $K_n \in \mathcal{K}$ with $K_n \subseteq B_n$ and $m(B_n \setminus K_n) \le \varepsilon 2^{-n}$. The intersection of the $K_n$ is inside the intersection of the $B_n$, so it is empty. Since $\mathcal{K}$ is a compact system, $K_1 \cap \dots \cap K_N = \emptyset$ for some $N$. A point of $B_N$ is in each $B_n$ with $n \le N$, and it is not in some $K_n$ with $n \le N$. So $B_N \subseteq \bigcup_{n \le N} (B_n \setminus K_n)$, and
$$m(B_N) \le \sum_{n \le N} \varepsilon 2^{-n} \le \varepsilon.$$
Since $m$ is monotone, $m(B_n) \le \varepsilon$ for $n \ge N$.

Now let $(A_n)$ be disjoint with union $A \in \mathcal{R}$. The sets $B_n = A \setminus (A_1 \cup \dots \cup A_n)$ are in $\mathcal{R}$, decrease, and have empty intersection. Finite additivity gives $m(A) = \sum_{k \le n} m(A_k) + m(B_n)$. The last term tends to $0$, and here the finite values of $m$ are used. So $m(A) = \sum_n m(A_n)$. $\square$

**Lemma 4 (Ulam).** A finite Borel measure $P$ on a Polish space $X$ is inner regular for closed compact sets.

*Proof.* Fix a complete metric $d$ on $X$ and a dense sequence $(x_k)$. Let $\varepsilon > 0$.

Step 1: closed sets from inside. Let $\mathcal{D}$ be the family of the Borel sets $A$ such that for each $\delta > 0$ there are a closed $F$ and an open $U$ with $F \subseteq A \subseteq U$ and $P(U \setminus F) < \delta$. A closed set $F$ is in $\mathcal{D}$: the open sets $U_n = \{x : d(x, F) < 1/n\}$ decrease to $F$, and $P(U_n) \to P(F)$ because $P$ is finite. The family $\mathcal{D}$ is closed under complements, because the complements exchange the roles of $F$ and $U$. Let $A_n \in \mathcal{D}$ with $F_n \subseteq A_n \subseteq U_n$ and $P(U_n \setminus F_n) < \delta 2^{-n-1}$. With $U = \bigcup_n U_n$ and $N$ so large that $P(\bigcup_n F_n \setminus \bigcup_{n \le N} F_n) < \delta / 2$, the closed set $F = \bigcup_{n \le N} F_n$ gives $P(U \setminus F) < \delta$. So $\mathcal{D}$ is a σ-algebra that contains the open sets, and it contains all Borel sets.

Step 2: a large compact set. For each $n$, the closed balls $\bar B(x_k, 1/n)$ cover $X$. Choose $N_n$ with $P(X \setminus \bigcup_{k \le N_n} \bar B(x_k, 1/n)) < \varepsilon 2^{-n}$. The set $L = \bigcap_n \bigcup_{k \le N_n} \bar B(x_k, 1/n)$ is closed and totally bounded. Since $d$ is complete, $L$ is compact (Volume 13), and $P(X \setminus L) < \varepsilon$.

Step 3. Let $A$ be Borel. Step 1 gives a closed $F \subseteq A$ with $P(A \setminus F) < \varepsilon$. Then $K = F \cap L$ is closed and compact, $K \subseteq A$, and $P(A \setminus K) < 2\varepsilon$. $\square$

**Theorem 5 (σ-additivity of the content).** Let each $\alpha_i$ be a second countable space in which open sets are measurable. Let $P$ be a projective family of finite measures, and let each $P_J$ be inner regular for closed compact sets. Let $A_1, A_2, \dots$ be disjoint measurable cylinders whose union $A$ is a measurable cylinder. Then
$$m(A) = \sum_n m(A_n).$$

*Proof.* Apply Lemma 3 to the ring $\mathcal{C}$, the content $m$ and the family $\mathcal{K}$ of the cylinders with a closed compact base set. The values of $m$ are finite. The family $\mathcal{K}$ is a compact system by the second proposition of Section 3, and $\mathcal{K} \subseteq \mathcal{C}$ by Proposition 2. It remains to check the approximation from inside. Let $A = \pi_J^{-1}(S)$ with $S$ measurable, and let $\varepsilon > 0$. By inner regularity there is a closed compact $K \subseteq S$ with $P_J(S \setminus K) \le \varepsilon$. Then $\pi_J^{-1}(K) \in \mathcal{K}$, it lies inside $A$, and
$$m(A \setminus \pi_J^{-1}(K)) = m(\pi_J^{-1}(S \setminus K)) = P_J(S \setminus K) \le \varepsilon.$$
Lemma 3 gives the claim. $\square$

::: mathlib
`MeasureTheory.projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular` · `Mathlib.MeasureTheory.Constructions.KolmogorovExtension`

Theorem 5 is `projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular`. The inner regularity is the hypothesis `(P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet` for each `J`, and disjointness is `Pairwise (Function.onFun Disjoint f)`. The proof applies Lemma 3, which is `addContent_iUnion_eq_sum_of_innerRegular`, after `innerRegular_projectiveFamilyContent`.

<?decl MeasureTheory.projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular?>
:::

**Theorem 6 (Kolmogorov).** Let each $\alpha_i$ be a Polish space with its Borel σ-algebra, and let $P$ be a projective family of finite measures. Then $P$ has a projective limit $\mu$ on $\prod_i \alpha_i$, and this limit is unique.

*Proof.* Step 1: regularity. For finite $J$, the space $\alpha_J$ is a finite product of Polish spaces, so it is Polish (Volume 13). By the proof of Proposition 2, its Borel σ-algebra is the product σ-algebra. So Lemma 4 applies to $P_J$, and $P_J$ is inner regular for closed compact sets.

Step 2: σ-subadditivity. By Theorem 5, $m$ is σ-additive on $\mathcal{C}$. Let $A \in \mathcal{C}$ and $A \subseteq \bigcup_n A_n$ with $A_n \in \mathcal{C}$. The sets $B_n = (A \cap A_n) \setminus (A_1 \cup \dots \cup A_{n-1})$ are disjoint members of $\mathcal{C}$ with union $A$. So $m(A) = \sum_n m(B_n) \le \sum_n m(A_n)$, since $B_n \subseteq A_n$ and $m$ is monotone.

Step 3: extension. The ring $\mathcal{C}$ is a semiring. By Corollary 5 of Chapter 2, Section 7, there is a measure $\mu$ on $\sigma(\mathcal{C})$ with $\mu = m$ on $\mathcal{C}$. By Section 3, $\sigma(\mathcal{C})$ is the product σ-algebra.

Step 4: the marginals. Let $J$ be finite and $S \subseteq \alpha_J$ measurable. Then
$$\mu(\pi_J^{-1}(S)) = m(\pi_J^{-1}(S)) = P_J(S),$$
so the image of $\mu$ under $\pi_J$ is $P_J$.

Step 5: uniqueness. Let $\mu'$ be another projective limit. Then $\mu'(\pi_J^{-1}(S)) = P_J(S) = m(\pi_J^{-1}(S))$, so $\mu'$ also agrees with $m$ on $\mathcal{C}$. The whole product is in $\mathcal{C}$ and has finite content. By Corollary 6 of Chapter 2, Section 7, $\mu' = \mu$. $\square$

Each hypothesis has a role. Projectivity makes $m$ well defined. The topology gives σ-additivity in Theorem 5. Finiteness of the $P_J$ is used in Lemma 3 and Lemma 4.

::: mathlib
`MeasureTheory.isProjectiveLimit_projectiveLimit` · `Mathlib.MeasureTheory.Constructions.KolmogorovExtension`

The limit is the definition `projectiveLimit P hP`, which is `AddContent.measure` applied to the content. Theorem 6 is `isProjectiveLimit_projectiveLimit hP`. A Polish space with its Borel sets is given by the four classes `TopologicalSpace`, `SecondCountableTopology`, `TopologicalSpace.IsCompletelyPseudoMetrizableSpace` and `BorelSpace`, and each `P J` needs `IsFiniteMeasure`. Lemma 4 is `innerRegular_isCompact_isClosed_measurableSet_of_finite`, and uniqueness is `IsProjectiveLimit.unique`.

<?decl MeasureTheory.isProjectiveLimit_projectiveLimit?>
:::

### Examples

**Example (Cylinders in $\mathbb{R}^{\mathbb{N}}$).** The set $\{x : x_0 + x_1 \le 1\}$ is the measurable cylinder over $\{0, 1\}$ with the closed base set $\{(a, b) : a + b \le 1\}$. It is not a square cylinder over $\{0, 1\}$, because its base set is not a rectangle. The set $E = \{x : |x_n| \le 1 \text{ for all } n\}$ is the countable intersection of the square cylinders $\{x : |x_n| \le 1\}$, so it is in the product σ-algebra. It is not a cylinder. Suppose that $E = \pi_J^{-1}(S)$. Then $0 \in E$, so $\pi_J(0) \in S$. Choose $k \notin J$ and let $y$ be $0$ except $y_k = 2$. Then $\pi_J(y) = \pi_J(0) \in S$, so $y \in E$, which is false. So the ring $\mathcal{C}$ is strictly smaller than the σ-algebra that it generates, and Step 3 of Theorem 6 is necessary.

**Example (Fair coin tossing).** Let $\alpha_i = \{0, 1\}$ with the discrete topology for $i \in \mathbb{N}$. It is a Polish space. For finite $J$, let $P_J$ give the mass $2^{-|J|}$ to each point of $\{0, 1\}^J$. The family is projective: for $J \subseteq I$, the preimage of a point of $\{0, 1\}^J$ under $\pi_{IJ}$ has $2^{|I| - |J|}$ points of mass $2^{-|I|}$, so its mass is $2^{-|J|}$. Theorem 6 gives a probability measure $\mu$ on $\{0, 1\}^{\mathbb{N}}$. The event that the first $n$ tosses give $0$ is the cylinder over $\{0, \dots, n - 1\}$ with one point as base set, so it has the measure $2^{-n}$. The event $Z$ that all tosses give $0$ lies inside each of these cylinders, so $\mu(Z) \le 2^{-n}$ for all $n$, and $\mu(Z) = 0$. The same argument shows that each single sequence has measure $0$.

**Example (Projectivity is needed).** Let $\alpha_i = \{0, 1\}$, let $P_{\{0\}}$ be the Dirac mass at $0$, and let $P_J$ be the Dirac mass at the point $(1, \dots, 1)$ for every other finite $J$. A limit $\mu$ must give $\{x : x_0 = 0\}$ the measure $1$ by $J = \{0\}$, and the measure $0$ by $J = \{0, 1\}$. So no limit exists. The family fails the projective condition for $\{0\} \subseteq \{0, 1\}$.

### The library around it

On a Polish space no regularity hypothesis is needed, because Lemma 4 always holds. So `projectiveFamilyContent_iUnion_eq_tsum` states Theorem 5 with only the class hypotheses of Theorem 6, and `isSigmaSubadditive_projectiveFamilyContent` is Step 2. The instances `isFiniteMeasure_projectiveLimit` and `isProbabilityMeasure_projectiveLimit` give the type of the limit. The lemma `IsProjectiveLimit.measure_cylinder` is Step 4 in the form $\mu(\pi_J^{-1}(S)) = P_J(S)$.

Lemma 3 has two parts in Mathlib. The first part, continuity at the empty set, is `tendsto_zero_of_innerRegular_addContent`. The second part, which passes from continuity at the empty set to σ-additivity, is `addContent_iUnion_eq_sum_of_tendsto_zero`. Section 6 of Chapter 2 describes both.

For a product of probability measures, the measure `MeasureTheory.Measure.infinitePi` needs no topology. Its proof uses the theorem of Ionescu-Tulcea instead of compactness. The projective limit of Theorem 6 is the tool for a family that is not a product, such as the finite-dimensional laws of a Gaussian process.

### Exercises

1. (A) Show that the complement of a measurable cylinder is a measurable cylinder with the same base, and that $m$ of the complement is $P_\emptyset(\alpha_\emptyset) - m(A)$.
2. (A) Show that all measures of a projective family have the same total mass.
3. (B) Show that the measurable cylinders form a π-system, and deduce the uniqueness part of Theorem 6 from the uniqueness theorem of Chapter 2, Section 3.
4. (B) In the fair coin tossing example, compute the measure of the event that the tosses $0$ and $5$ agree, and show that the event that infinitely many tosses give $1$ has measure $1$.
5. (B) Let $\alpha_i = \mathbb{R}$ and let $P_J$ be the product of the standard Gaussian measures on $\mathbb{R}^J$. Show that the family is projective with Theorem 2 of Section 1 and Theorem 3 of Section 1.
6. (C) Let $\mathcal{K}$ be a compact system. Show that the family of finite unions of members of $\mathcal{K}$ is also a compact system. Hint: for a sequence with empty intersection, apply the property of $\mathcal{K}$ to the choices of one member in each union, and use the lemma of König on finitely branching trees.

### Notes and history

The theorem is the extension theorem of Kolmogorov, also called the consistency theorem of Kolmogorov or of Daniell and Kolmogorov. Lemma 4 is the theorem of Ulam on the tightness of a finite measure on a Polish space. Without a topological hypothesis, a projective family can fail to have a limit, and the textbook counterexamples use non-measurable sets. The Mathlib files on cylinders, closed compact cylinders and the extension theorem have Rémy Degenne and Peter Pfaffelhuber as authors.

### Reference

<?reference?>
