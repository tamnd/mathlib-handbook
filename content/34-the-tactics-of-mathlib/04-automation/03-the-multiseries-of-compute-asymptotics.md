---
title: The multiseries behind compute_asymptotics
kind: api
modules:
  - Mathlib.Tactic.ComputeAsymptotics.Lemmas
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basis
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Majorized
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Basic
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Predicates
  - Mathlib.Tactic.ComputeAsymptotics.Multiseries.Trimming
explains:
  E2: [Tactic.ComputeAsymptotics.Majorized.mul, Tactic.ComputeAsymptotics.Majorized.tendsto_zero_of_neg, Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.neg_leadingExp_tendsto_zero, Tactic.ComputeAsymptotics.UnitMonomial.isLittleO_of_lt, Tactic.ComputeAsymptotics.WellFormedBasis.tail_isLittleO_head, Tactic.ComputeAsymptotics.Seq.dist_cons_cons, Tactic.ComputeAsymptotics.Seq.exists_fixed_point_of_contractible, Tactic.ComputeAsymptotics.tendsto_nhdsGT_of_tendsto_atTop]
  E1: auto
lower:
  Tactic.ComputeAsymptotics.tendsto_nhdsGT_of_tendsto_atTop: "a change of variable that reduces a one-sided limit at a point to the limits at infinity that the multiseries compute"
families: []
requires: [V00]
reads_with: []
lean: []
mathlib: e54979a532247ae4eb9d5578a8fd40a1bc332101
status: drafted
drafted_by: writer@claude-opus-5-5
reviewed_by: []
---

## The multiseries behind compute_asymptotics

### Overview

A limit such as $\lim_{x \to \infty} x \left(\left(1 + \tfrac{1}{x}\right)^x - e\right)$ needs an expansion of the function, not only rules for sums and products. Computer algebra systems compute such limits with *multiseries*: formal sums of monomials $b_1^{e_1} \cdots b_n^{e_n}$, where $b_1, \dots, b_n$ are functions that tend to $+\infty$ at very different speeds, such as $e^x$, $x$ and $\log x$. The modules of this section build this theory in Lean, in the namespace `Tactic.ComputeAsymptotics`. The docstrings name the tactic `compute_asymptotics` that uses them, for goals of the form `Filter.Tendsto f Filter.atTop l`. This commit of Mathlib holds the theory, but not the tactic itself.

The section describes the five parts of the theory: the bases of functions, the predicate `Tactic.ComputeAsymptotics.Majorized` that bounds the growth of a function, the monomials, the multiseries with the predicate that says that a multiseries approximates a function, and a principle of corecursion for infinite sequences. It also describes the lemmas that reduce other limits to limits at $+\infty$. The reader needs the language of filters and of the relations $f = o(g)$ and $f = O(g)$ from the volumes on topology and analysis. The tactics of the earlier sections of this chapter, such as `fun_prop` and `continuity`, prove that a function has a property. This theory computes the behaviour of a function at infinity.

### The library around it

#### Bases

The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basis` defines a basis as a list of real functions: `Tactic.ComputeAsymptotics.Basis` is `List (ℝ → ℝ)`. The predicate `Tactic.ComputeAsymptotics.WellFormedBasis` says that each member tends to $+\infty$, and that for two members $f$ before $g$ in the list, $\log g = o(\log f)$ at $+\infty$. So the list $[e^x, x, \log x]$ is well formed: $\log \log x = o(\log x)$ and $\log x = o(x)$. The lemma `Tactic.ComputeAsymptotics.WellFormedBasis.tail_isLittleO_head` states the second condition for the head: if $f$ is in the tail of a well-formed basis with head $h$, then $\log \circ f = o(\log \circ h)$. Its proof is the first half of the definition, read at the head. The other lemmas build well-formed bases: `Tactic.ComputeAsymptotics.WellFormedBasis.nil`, `Tactic.ComputeAsymptotics.WellFormedBasis.single`, `Tactic.ComputeAsymptotics.WellFormedBasis.cons`, `Tactic.ComputeAsymptotics.WellFormedBasis.tail`, `Tactic.ComputeAsymptotics.WellFormedBasis.insert` and `Tactic.ComputeAsymptotics.WellFormedBasis.push_log_last`, which adds $\log b$ after the last member $b$. The lemma `Tactic.ComputeAsymptotics.WellFormedBasis.eventually_pos` says that each member is eventually positive, so its real powers behave well. The type `Tactic.ComputeAsymptotics.BasisExtension` records how a basis grows during a computation, with `Tactic.ComputeAsymptotics.BasisExtension.getBasis` for the result.

#### The predicate Majorized

The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Majorized` defines the bound that the theory uses everywhere:

$$\mathrm{Majorized}(f, b, e) \iff \text{for all } e' > e, \quad f = o(b^{e'}) \text{ at } +\infty.$$

So $f$ grows at most like $b^e$, up to factors that are smaller than each power $b^{\varepsilon}$. For example, $x^2 \log x$ is majorized by $x$ with exponent $2$. The lemmas follow the operations: `Tactic.ComputeAsymptotics.Majorized.zero`, `Tactic.ComputeAsymptotics.Majorized.const` (a constant has exponent $0$), `Tactic.ComputeAsymptotics.Majorized.self` ($b^e$ has exponent $e$), `Tactic.ComputeAsymptotics.Majorized.of_le` (a larger exponent is also a bound), `Tactic.ComputeAsymptotics.Majorized.add`, `Tactic.ComputeAsymptotics.Majorized.smul`, `Tactic.ComputeAsymptotics.Majorized.mul_bounded` and `Tactic.ComputeAsymptotics.Majorized.of_eventuallyEq`.

**Lemma** (`Tactic.ComputeAsymptotics.Majorized.mul`). If $f$ is majorized by $b$ with exponent $e_f$, $g$ is majorized by $b$ with exponent $e_g$, and $b$ is eventually positive, then $f g$ is majorized by $b$ with exponent $e_f + e_g$.

*Proof.* Let $e' > e_f + e_g$, and write $e' = a + c$ with $a > e_f$ and $c > e_g$. Then $f = o(b^a)$ and $g = o(b^c)$, so $f g = o(b^a b^c)$. Where $b > 0$, the rule of real powers gives $b^a b^c = b^{a + c} = b^{e'}$. $\square$

**Lemma** (`Tactic.ComputeAsymptotics.Majorized.tendsto_zero_of_neg`). If $f$ is majorized by $b$ with an exponent $e < 0$, then $f(x) \to 0$ as $x \to +\infty$.

*Proof.* Take $e' = 0 > e$. Then $f = o(b^0) = o(1)$, and a function that is $o(1)$ tends to $0$. $\square$

#### Monomials

The modules `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Predicates` and `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Basic` define the monomials. A unit monomial `Tactic.ComputeAsymptotics.UnitMonomial` is a list of real exponents $[e_1, \dots, e_n]$. With a basis $[b_1, \dots, b_n]$, the function `Tactic.ComputeAsymptotics.UnitMonomial.toFun` gives $x \mapsto b_1(x)^{e_1} \cdots b_n(x)^{e_n}$, and `Tactic.ComputeAsymptotics.UnitMonomial.toLogFun` gives its logarithm $e_1 \log b_1 + \dots + e_n \log b_n$. A monomial `Tactic.ComputeAsymptotics.Monomial` is a unit monomial with a real coefficient, with the fields `Tactic.ComputeAsymptotics.Monomial.coef` and `Tactic.ComputeAsymptotics.Monomial.unit`. The operations `Tactic.ComputeAsymptotics.Monomial.mul`, `Tactic.ComputeAsymptotics.Monomial.inv`, `Tactic.ComputeAsymptotics.Monomial.neg` and `Tactic.ComputeAsymptotics.Monomial.smul` add, negate or keep the exponents, and the lemmas with the suffix `_toFun` say that they match the operations on functions.

The behaviour of a unit monomial depends on its first exponent that is not zero. The predicates are `Tactic.ComputeAsymptotics.UnitMonomial.FirstNonzeroIsPos`, `Tactic.ComputeAsymptotics.UnitMonomial.FirstNonzeroIsNeg` and `Tactic.ComputeAsymptotics.UnitMonomial.AllZero`, and `Tactic.ComputeAsymptotics.UnitMonomial.sign` chooses one of them. For a well-formed basis of the right length, the three cases give the three limits: the monomial tends to $+\infty$ (`Tactic.ComputeAsymptotics.UnitMonomial.toFun_tendsto_top_of_firstNonzeroIsPos`), to $0$ (`Tactic.ComputeAsymptotics.UnitMonomial.toFun_tendsto_zero_of_firstNonzeroIsNeg`), or it is the constant $1$ (`Tactic.ComputeAsymptotics.UnitMonomial.toFun_tendsto_one_of_allZero`).

**Theorem** (`Tactic.ComputeAsymptotics.UnitMonomial.isLittleO_of_lt`). Let the basis be well formed, and let $m_1 < m_2$ in the lexicographic order of lists, both of the length of the basis. Then $m_1(x) = o(m_2(x))$ at $+\infty$.

*Proof sketch.* The quotient $m_1 / m_2$ is the unit monomial with the exponents $m_1 - m_2$. Its first exponent that is not zero is negative, because the lists agree up to an index $i$ and $m_1$ is smaller at $i$. By the second case above, this quotient tends to $0$. The reason is the condition on the basis: the factor $b_i^{e}$ with $e < 0$ has logarithm $e \log b_i$, and each later factor has a logarithm that is $o(\log b_i)$, so the sum of the logarithms tends to $-\infty$. $\square$

This theorem is the reason for the order of the basis. The lexicographic order of the exponents is the order of growth of the monomials.

#### Multiseries and approximation

The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs` defines the multiseries. A multiseries in the basis $[b_1, \dots, b_n]$ is a series in the variable $b_1$, whose coefficients are multiseries in the basis $[b_2, \dots, b_n]$. In Lean, `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries` with the head $b_1$ and the tail basis is a possibly infinite sequence `Stream'.Seq` of pairs (exponent, coefficient). The type `Tactic.ComputeAsymptotics.MultiseriesExpansion` adds the function that the series is meant to describe: for the empty basis it is a real number, and otherwise it is a pair of a multiseries and a function $\mathbb{R} \to \mathbb{R}$, read by `Tactic.ComputeAsymptotics.MultiseriesExpansion.toFun`. The API follows the API of sequences: `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.nil`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.cons`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.head`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.tail` and `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.destruct`, with the simp lemmas for each pair.

The predicate `Tactic.ComputeAsymptotics.MultiseriesExpansion.Sorted` says that at each level the exponents strictly decrease. The function `Tactic.ComputeAsymptotics.MultiseriesExpansion.leadingExp` gives the first exponent, or $\bot$ for the empty series. The main predicate is `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates`. It is *coinductive*, because a multiseries can be infinite, and it has three rules:

| Lean name | Rule |
| --- | --- |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.const` | a constant approximates its value |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.nil` | the empty series approximates $f$ if $f$ is eventually $0$ |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.cons` | $(e, c) :: t$ approximates $f$ if $c$ approximates a function $f_c$, $f$ is majorized by $b_1$ with exponent $e$, and $t$ approximates $f - b_1^e f_c$ |

So an approximating series gives an expansion $f = b_1^{e_1} f_{c_1} + b_1^{e_2} f_{c_2} + \dots$, where each remainder is bounded by the next power. The principle `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.coind` proves the predicate for an infinite series: it is sufficient to give a relation that holds for the start and that is kept by one step of the rules.

**Lemma** (`Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.neg_leadingExp_tendsto_zero`). If a multiseries approximates its function $f$ and its leading exponent is negative, then $f(x) \to 0$ as $x \to +\infty$.

*Proof.* If the series is empty, the rule `nil` gives $f = 0$ eventually. Otherwise the rule `cons` gives that $f$ is majorized by $b_1$ with the leading exponent $e < 0$, and the lemma `Tactic.ComputeAsymptotics.Majorized.tendsto_zero_of_neg` gives the limit. $\square$

The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic` builds the first series: `Tactic.ComputeAsymptotics.MultiseriesExpansion.const`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.zero`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.one`, `Tactic.ComputeAsymptotics.MultiseriesExpansion.monomial` (the $n$-th member of the basis) and `Tactic.ComputeAsymptotics.MultiseriesExpansion.monomialRpow` (a real power of it). For each one, three lemmas follow a fixed pattern: the suffix `_toFun` gives its function, `_sorted` says that it is sorted, and `_approximates` says that it approximates its function, as in `Tactic.ComputeAsymptotics.MultiseriesExpansion.monomial_approximates`. The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Trimming` defines `Tactic.ComputeAsymptotics.MultiseriesExpansion.IsZero` (the series of the zero function) and `Tactic.ComputeAsymptotics.MultiseriesExpansion.Trimmed`: the leading coefficient is itself trimmed and not zero. For a trimmed series the leading monomial gives the limit, and `Tactic.ComputeAsymptotics.MultiseriesExpansion.IsZero.approximates_zero` says that a zero series only approximates functions that are eventually $0$.

#### Corecursion

A product of two infinite series is defined by an equation of the form $s = h :: F(s')$, where the tail uses an operation $F$ on sequences. The usual corecursor `Stream'.Seq.corec` does not accept this form. The module `Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion` justifies it with the fixed point theorem of Banach. It puts a metric on sequences: the distance of two different sequences is $2^{-n}$, where $n$ is the first index where they differ.

**Lemma** (`Tactic.ComputeAsymptotics.Seq.dist_cons_cons`). For a value $x$ and sequences $s, t$: $d(x :: s, x :: t) = \tfrac{1}{2} d(s, t)$.

*Proof.* The two sequences with the head $x$ first differ one index later than $s$ and $t$. $\square$

An operation $F$ is *friendly* (`Tactic.ComputeAsymptotics.Seq.FriendlyOperation`) if the first $n$ terms of $F(s)$ depend only on the first $n$ terms of $s$. By `Tactic.ComputeAsymptotics.Seq.friendlyOperation_iff_dist_le_dist`, this is the same as $d(F s, F t) \leq d(s, t)$. So the map $s \mapsto h :: F(s)$ has Lipschitz constant $\tfrac{1}{2}$. The space of sequences is complete, and `Tactic.ComputeAsymptotics.Seq.exists_fixed_point_of_contractible` says that a map with Lipschitz constant $2^{-1}$ on functions into this space has a fixed point. That fixed point is the definition `Tactic.ComputeAsymptotics.Seq.gcorec`, and `Tactic.ComputeAsymptotics.Seq.gcorec_nil` and `Tactic.ComputeAsymptotics.Seq.gcorec_some` are its equations. Section 8 of this chapter treats trimming and this corecursor in full.

#### Reduction to limits at infinity

The module `Mathlib.Tactic.ComputeAsymptotics.Lemmas` reduces other goals to a limit at $+\infty$.

**Lemma** (`Tactic.ComputeAsymptotics.tendsto_nhdsGT_of_tendsto_atTop`). If $f(c + 1/x)$ tends to $l$ as $x \to +\infty$, then $f(y)$ tends to $l$ as $y \to c$ from the right.

*Proof.* The substitution $x = 1/(y - c)$ maps the right neighbourhoods of $c$ to the neighbourhoods of $+\infty$, and $f(y) = f(c + 1/x)$. The composition of the two limits gives the claim. $\square$

The lemmas `Tactic.ComputeAsymptotics.tendsto_nhdsLT_of_tendsto_atTop` and `Tactic.ComputeAsymptotics.tendsto_nhdsNE_of_tendsto_atTop` do the left side and both sides. The lemmas `Tactic.ComputeAsymptotics.isBigO_of_div_tendsto_atTop` and `Tactic.ComputeAsymptotics.isBigO_of_div_tendsto_atBot` give $f = O(g)$ from a limit $g / f \to \pm\infty$. Section 8 of this chapter proves these four lemmas.

#### Common errors

1. A basis in the wrong order is not well formed. In `Tactic.ComputeAsymptotics.WellFormedBasis` the fastest function comes first, so $[x, e^x]$ fails and $[e^x, x]$ holds.
2. The predicate `Tactic.ComputeAsymptotics.Majorized` gives only an upper bound. The series $(e, c) :: t$ does not say that $f$ grows like $b_1^e$, because the coefficient $c$ can be the zero series. A statement about the exact growth needs a trimmed series.
3. A proof of `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates` for an infinite series by induction fails, because there is no base case. Use the coinduction principle `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates.coind`.

### Exercises

1. (A) Show that $[e^x, x, \log x]$ satisfies `Tactic.ComputeAsymptotics.WellFormedBasis`, and that $[x, x^2]$ does not.
2. (A) Prove from the definition that $x^2 \log x$ is majorized by $x$ with exponent $2$ and not with exponent $1$.
3. (B) Prove `Tactic.ComputeAsymptotics.Majorized.add`: if $f$ and $g$ are majorized by $b$ with exponents $e_f, e_g \leq e$, then $f + g$ is majorized by $b$ with exponent $e$.
4. (B) In the basis $[x]$, write a multiseries that approximates $x/(x - 1)$, and check the rule `cons` for its first two terms.
5. (B) Show that the map $s \mapsto 0 :: s$ on sequences of real numbers has Lipschitz constant $\tfrac{1}{2}$, and find its fixed point.
6. (C) Prove `Tactic.ComputeAsymptotics.UnitMonomial.isLittleO_of_lt` for a basis of length $2$, from `Tactic.ComputeAsymptotics.WellFormedBasis.tail_isLittleO_head`.

### Reference

<?reference?>
