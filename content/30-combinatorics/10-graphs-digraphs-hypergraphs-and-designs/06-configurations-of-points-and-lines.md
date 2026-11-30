---
title: Configurations of points and lines
kind: theory
modules:
  - Mathlib.Combinatorics.Configuration
explains:
  E3: [Configuration.HasLines.card_le]
  E2: [Configuration.Nondegenerate, Configuration.HasPoints, Configuration.HasLines, Configuration.lineCount, Configuration.pointCount, Configuration.HasPoints.card_le, Configuration.HasLines.hasPoints, Configuration.HasPoints.hasLines]
  E1: auto
lower:
  Configuration.Nondegenerate: "the hypothesis of the main theorem, a class of three axioms that the section states and uses in each proof"
  Configuration.HasPoints: "the dual of Configuration.HasLines; each fact about it comes from Configuration.Dual"
  Configuration.HasLines: "the hypothesis of the main theorem, a class with the one extra operation mkLine"
  Configuration.lineCount: "a counting function defined as Nat.card of a subtype; its API is the comparison Configuration.HasLines.pointCount_le_lineCount"
  Configuration.pointCount: "a counting function defined as Nat.card of a subtype; it is the dual of Configuration.lineCount"
  Configuration.HasPoints.card_le: "the dual of Configuration.HasLines.card_le, with a proof of one line through Configuration.Dual"
  Configuration.HasLines.hasPoints: "a construction of the class HasPoints from the equality case of the main theorem; its proof is a step of counting"
  Configuration.HasPoints.hasLines: "the dual of Configuration.HasLines.hasPoints, with a proof through Configuration.Dual"
families: []
requires: [V30.C04, V30.C08, V03.C04, V03.C06]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## Configurations of points and lines

### Overview

A configuration is a set of points, a set of lines, and a relation that says which points are on which lines. There is no geometry. The axioms only say how the points and the lines meet. The projective planes of Section 3, such as the plane of Fano, are examples, and so are the affine planes.

The main theorem of this section is an inequality between two numbers. If any two points of a finite nondegenerate configuration are on a line, then there are at least as many lines as points. A dual theorem holds for configurations in which any two lines meet. In the case of equality, each of the two properties implies the other. So any two of the three conditions "any two points are on a line", "any two lines meet" and $|P| = |L|$ imply the third.

The proof is a model of a counting argument. It counts the incident pairs in two ways, as in Chapter 8. It uses the theorem of Hall from Chapter 4 to match each line with a point outside it. Then an inequality between the two counts gives the result.

Section 3 of this chapter gives the library of the module, with the projective planes and the plane over a field. This section gives the full proofs.

### Definitions

Let $P$ and $L$ be types, the points and the lines, with a relation $p \in l$ between them. In Mathlib, this is an instance of `Membership P L`. A line is a term of the type $L$ and not a set of points.

**Definition (Nondegenerate configuration).** The configuration is *nondegenerate* if

1. each line misses some point,
2. each point misses some line, and
3. if $p_1, p_2 \in l_1$ and $p_1, p_2 \in l_2$, then $p_1 = p_2$ or $l_1 = l_2$.

Condition 3 says that two distinct points are on at most one common line. It also says that two distinct lines meet in at most one point. This is the class `Configuration.Nondegenerate`. Conditions 1 and 2 exclude the configurations in which one line contains all points, or one point is on all lines.

**Definition (Configurations with points and lines).** A nondegenerate configuration *has lines* if for any two distinct points $p_1, p_2$, there is a line $p_1 p_2$ that contains both. It *has points* if any two distinct lines meet in a point.

These are the classes `Configuration.HasLines` and `Configuration.HasPoints`. They contain the data of the line `Configuration.HasLines.mkLine` and of the point `Configuration.HasPoints.mkPoint`. By condition 3, the line $p_1 p_2$ is unique, and so is the point of two lines.

**Definition (Counts).** For a point $p$, let $r(p)$ be the number of lines through $p$. For a line $l$, let $k(l)$ be the number of points on $l$.

These are `Configuration.lineCount L p` and `Configuration.pointCount P l`. The explicit argument names the type that is counted: `lineCount` counts lines and `pointCount` counts points. Both are `Nat.card` of a subtype, so they are $0$ for an infinite set.

**Definition (Dual configuration).** The *dual* of the configuration has the lines as points and the points as lines, with the same relation. This is `Configuration.Dual`. The dual of a nondegenerate configuration is nondegenerate, and the dual of a configuration that has lines is a configuration that has points.

The instances `Configuration.Dual.hasLines` and `Configuration.Dual.hasPoints` make this precise. So each theorem about the class `HasLines` gives a theorem about the class `HasPoints` with $P$ and $L$ exchanged.

### Theorems and proofs

In this part, $P$ and $L$ are finite. The proofs use three lemmas. The first two are in Section 3 with their proofs, and the third is an application of the theorem of Hall.

**Lemma (Double counting).** $\sum_{p \in P} r(p) = \sum_{l \in L} k(l)$.

*Proof.* Both sides count the pairs $(p, l)$ with $p \in l$. $\square$

**Lemma (Counts at a point outside a line).** Let the configuration have lines, and let $p \notin l$. Then $k(l) \le r(p)$.

*Proof.* For each point $q \in l$, $q \ne p$, so the line $pq$ exists. If $pq = pq'$ for $q \ne q'$ on $l$, then $l$ and $pq$ have the two common points $q$ and $q'$, so $l = pq$ by condition 3, and $p \in l$. This is false. So $q \mapsto pq$ is an injection from the points of $l$ to the lines through $p$. $\square$

**Lemma (A matching).** Let the configuration be nondegenerate with $|L| \le |P|$. Then there is an injective map $f : L \to P$ with $f(l) \notin l$ for each line $l$.

*Proof.* For a line $l$, let $T(l)$ be the set of points outside $l$. By the theorem of Hall, it is enough to show $|T(S)| \ge |S|$ for each set $S$ of lines, where $T(S)$ is the union of the sets $T(l)$ for $l \in S$. If $S = \emptyset$, this is clear. If $S = \{l\}$, then $T(l)$ is nonempty by condition 1. Let $|S| \ge 2$. A point outside $T(S)$ is on each line of $S$. Two distinct lines of $S$ have at most one common point, so at most one point is outside $T(S)$. If $S = L$, then each point misses a line of $S$ by condition 2, so $T(S) = P$ and $|T(S)| = |P| \ge |L|$. If $S \ne L$, then $|S| \le |L| - 1 \le |P| - 1 \le |T(S)|$. $\square$

This is `Configuration.Nondegenerate.exists_injective_of_card_le`. It uses `Finset.all_card_le_biUnion_card_iff_exists_injective`, the theorem of Hall in the form of Chapter 4.

**Theorem (Points and lines).** Let a finite nondegenerate configuration have lines. Then $|P| \le |L|$.

*Proof.* Assume that $|L| < |P|$. The matching lemma gives an injective $f : L \to P$ with $f(l) \notin l$. By the double counting lemma and the lemma on counts,
$$\sum_{p \in P} r(p) = \sum_{l \in L} k(l) \le \sum_{l \in L} r(f(l)).$$
Since $f$ is injective, the right side is the sum of $r(p)$ over the image $f(L)$. Since $|f(L)| = |L| < |P|$, there is a point $p_0 \notin f(L)$. By condition 2, there is a line $m$ with $p_0 \notin m$. By condition 1, $m$ has a point $q \ne p_0$, so the line $p_0 q$ exists and $r(p_0) \ge 1$. So
$$\sum_{l \in L} r(f(l)) = \sum_{p \in f(L)} r(p) \le \sum_{p \in P} r(p) - r(p_0) < \sum_{p \in P} r(p).$$
This contradicts the first inequality. So $|P| \le |L|$. $\square$

::: mathlib
`Configuration.HasLines.card_le` · `Mathlib.Combinatorics.Configuration`

The statement is `Fintype.card P ≤ Fintype.card L` under the classes `[HasLines P L] [Fintype P] [Fintype L]`. The class `HasLines` contains nondegeneracy, so the conditions 1 to 3 are not separate hypotheses. The proof in Mathlib is the proof above, by contradiction.

<?decl Configuration.HasLines.card_le?>
:::

**Corollary (The dual inequality).** Let a finite nondegenerate configuration have points. Then $|L| \le |P|$.

*Proof.* The dual configuration has lines, and its points are the lines $L$. Apply the theorem to it. $\square$

This is `Configuration.HasPoints.card_le`. Its proof in Mathlib is the theorem for `Dual L` and `Dual P`.

**Lemma (The case of equality).** Let a finite nondegenerate configuration have lines, with $|P| = |L|$. Then $r(p) = k(l)$ whenever $p \notin l$.

*Proof.* The matching lemma gives an injective $f : L \to P$ with $f(l) \notin l$, and $f$ is a bijection because $|L| = |P|$. In the proof of the theorem, the inequality $\sum_l k(l) \le \sum_l r(f(l))$ is now an equality, because the right side is $\sum_p r(p)$. Each term satisfies $k(l) \le r(f(l))$, so $k(l) = r(f(l))$ for each $l$. Now count over all pairs $(p, l)$. The sum of $r(p)$ over all pairs is $|L| \sum_p r(p)$, and the sum of $k(l)$ is $|P| \sum_l k(l)$. These are equal. Over the pairs with $p \in l$, the sums are $\sum_p r(p)^2$ and $\sum_l k(l)^2 = \sum_l r(f(l))^2 = \sum_p r(p)^2$. These are equal too. So the sum of $r(p)$ over the pairs with $p \notin l$ is equal to the sum of $k(l)$ over the same pairs. Each term satisfies $k(l) \le r(p)$, so each term is an equality. $\square$

This is `Configuration.HasLines.lineCount_eq_pointCount`. The bijection with $k(l) = r(f(l))$ is `Configuration.HasLines.exists_bijective_of_card_eq`.

**Theorem (Two of three).** Let a finite nondegenerate configuration have lines, with $|P| = |L|$. Then it has points. Dually, if it has points and $|P| = |L|$, then it has lines.

*Proof.* Let $l_1 \ne l_2$ be lines. Since $L$ has two elements, so does $P$, and each point $p$ has a second point $q$ and the line $pq$. So $r(p) \ge 1$ for each $p$, and $k(l) = r(f(l)) \ge 1$ for each $l$, with the bijection $f$ of the proof of the lemma. Choose $p \in l_1$. If $p \in l_2$, the proof is complete. Otherwise $p \notin l_2$. The map $q \mapsto pq$ from the points of $l_2$ to the lines through $p$ is injective, by the lemma on counts. By the lemma on equality, both sets have $r(p) = k(l_2)$ elements, so the map is a bijection. The line $l_1$ is a line through $p$, so $l_1 = pq$ for some $q \in l_2$. Then $q \in l_1$ and $q \in l_2$. The second statement is the first for the dual configuration. $\square$

These are `Configuration.HasLines.hasPoints` and `Configuration.HasPoints.hasLines`. They are definitions of an instance of a class, and not theorems, because the classes contain the data `mkPoint` and `mkLine`. The point of two lines is chosen with the axiom of choice.

In a projective plane, the theorem and its dual give $|P| = |L|$. This is `Configuration.ProjectivePlane.card_points_eq_card_lines`.

### Examples

**Example (The plane of Fano).** Let $P = \{1, \ldots, 7\}$, and let the seven lines be the sets $\{1, 2, 3\}$, $\{1, 4, 5\}$, $\{1, 6, 7\}$, $\{2, 4, 6\}$, $\{2, 5, 7\}$, $\{3, 4, 7\}$ and $\{3, 5, 6\}$. Each pair of points is in exactly one line: there are $21$ pairs, and each line contains $3$ of them. Each line misses $4$ points, and each point misses $4$ lines. So the configuration is nondegenerate and has lines. Since $|P| = |L| = 7$, the theorem of two of three says that it has points, and indeed two lines always meet in one point. Here $r(p) = k(l) = 3$ for all $p$ and $l$.

**Example (The affine plane of order $2$).** Let $P = \{1, 2, 3, 4\}$, and let the lines be the six pairs of points. Each line misses two points, each point misses the three lines that do not contain it, and two points are on exactly one line. So the configuration is nondegenerate and has lines. The theorem gives $|P| \le |L|$, and here $4 < 6$. The configuration does not have points, since the lines $\{1, 2\}$ and $\{3, 4\}$ do not meet. The lemma on counts is strict: for $1 \notin \{2, 3\}$, $k(\{2, 3\}) = 2 < 3 = r(1)$.

**Example (A near pencil).** Let $P = \{0, 1, 2, 3\}$, and let the lines be $\{1, 2, 3\}$, $\{0, 1\}$, $\{0, 2\}$ and $\{0, 3\}$. This configuration is nondegenerate and has lines, and $|P| = |L| = 4$. So it has points: the long line meets $\{0, i\}$ in $i$, and two short lines meet in $0$. It is not a projective plane, because $r(0) = 3$ and $r(1) = 2$. The lemma on equality holds: $r(0) = 3 = k(\{1, 2, 3\})$, and $r(1) = 2 = k(\{0, 2\})$.

**Counterexample (A line through all points).** Let $P = \{1, 2, 3\}$ and let $L$ have one line $l$ with all three points on it. Any two points are on the line $l$, and condition 3 holds. But $|P| = 3 > 1 = |L|$. Condition 1 fails, since $l$ misses no point. So the theorem needs nondegeneracy.

### The library around it

The module `Mathlib.Combinatorics.Configuration` contains the definitions, the counting theorems and the projective planes. Section 3 of this chapter describes the projective planes and the plane over a field.

- `Configuration.Nondegenerate`: the class with the fields `exists_point`, `exists_line` and `eq_or_eq`, the conditions 1 to 3.
- `Configuration.HasLines`: the class that extends `Nondegenerate P L` with a line `mkLine h` through two distinct points; `Configuration.HasLines.existsUnique_line` gives the uniqueness.
- `Configuration.HasPoints`: the class that extends `Nondegenerate P L` with a point `mkPoint h` on two distinct lines; `Configuration.HasPoints.existsUnique_point` gives the uniqueness.
- `Configuration.lineCount`: `lineCount L p` is `Nat.card` of the lines through `p`.
- `Configuration.pointCount`: `pointCount P l` is `Nat.card` of the points on `l`.
- `Configuration.HasPoints.card_le`: under `[HasPoints P L]` and finiteness, `Fintype.card L ≤ Fintype.card P`.
- `Configuration.HasLines.hasPoints`: from `[HasLines P L]` and `Fintype.card P = Fintype.card L`, an instance of `HasPoints P L`.
- `Configuration.HasPoints.hasLines`: from `[HasPoints P L]` and `Fintype.card P = Fintype.card L`, an instance of `HasLines P L`.

The lemmas of the proofs are `Configuration.sum_lineCount_eq_sum_pointCount`, `Configuration.HasLines.pointCount_le_lineCount` with its dual `Configuration.HasPoints.lineCount_le_pointCount`, and `Configuration.HasPoints.lineCount_eq_pointCount` for the equality case under `HasPoints`. Since `Configuration.HasLines.hasPoints` is a definition and not an instance, a proof must call it with the proof of $|P| = |L|$, for example in a `letI`.

### Exercises

1. (A) Let $n \ge 2$. Let $P = \{0, 1, \ldots, n\}$, and let the lines be $\{1, \ldots, n\}$ and the pairs $\{0, i\}$ for $1 \le i \le n$. Show that this configuration is nondegenerate, has lines and has points.
2. (A) Show that condition 3 says both that two distinct points are on at most one line and that two distinct lines meet in at most one point.
3. (A) Check the double counting lemma for the plane of Fano and for the affine plane of order $2$.
4. (B) Let a finite nondegenerate configuration have lines and points. Show that $r(p) = k(l)$ whenever $p \notin l$.
5. (B) Give a finite nondegenerate configuration that has points and does not have lines. Compare $|P|$ and $|L|$.
6. (C) Let a finite configuration have lines and points, and let each line have at least $3$ points. Show that $r(p) = r(q)$ for all points $p, q$. Hint: find a line that misses both $p$ and $q$, and use Exercise 4.
7. (C) Let $P$ be a finite set with at least two elements, and let $L$ be a family of subsets of $P$ such that each two points are in exactly one member of $L$, and no member of $L$ contains all points. Show that $|L| \ge |P|$. Hint: show that the configuration is nondegenerate. For condition 2, assume that a point $p$ is on all lines, take a point $q \ne p$ and a point $s$ outside the line $pq$, and look at the line $qs$.

### Notes and history

In the books on combinatorics, the inequality $|P| \le |L|$ of Exercise 7 is the theorem of de Bruijn and Erdős. Its proofs use the same counting with the lemma on counts. Several proofs use linear algebra instead: the incidence matrix of the configuration has rank $|P|$. The proof in this section and in Mathlib uses the theorem of Hall in place of linear algebra.

The theorem of two of three shows that, in a finite nondegenerate configuration with $|P| = |L|$, one of the two axioms on lines and points implies the other. The near pencils show that the two axioms together do not give a projective plane. A projective plane also needs three points and three lines in a general position, the field `exists_config` of the class `Configuration.ProjectivePlane`, and then all counts $r(p)$ and $k(l)$ are equal.

### Reference

<?reference?>
